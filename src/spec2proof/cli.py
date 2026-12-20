"""Command-line interface.

Commands:
  prove "<english spec>" [-o OUTDIR] [--json] [--no-lean]
  list
  expr --name f --args x --expr "x*x+1" --property "f(x) >= 1" [-o OUTDIR]
  check-python --spec max2 --file buggy.py [--function fn]
  demo
  llm "<english spec>"          (optional; needs an API key in the environment)
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from pathlib import Path

from .catalog import TEMPLATES, get as get_template
from .generic import prove_expr
from .parser import UnknownSpecError, parse_spec
from .pipeline import prove_parsed, prove_spec, summarise
from .z3_verify import verify_python_callable


def _cmd_prove(args) -> int:
    try:
        result = prove_spec(" ".join(args.spec), out_dir=args.out,
                            run_lean=not args.no_lean, lean_timeout=args.lean_timeout)
    except UnknownSpecError as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    if args.json:
        print(json.dumps(result.to_dict(), indent=2, default=str))
    else:
        print(summarise(result))
        if args.out:
            print(f"Artifacts:   {args.out}/")
    return 0 if result.proven else 1


def _cmd_list(args) -> int:
    for t in TEMPLATES:
        print(f"{t.id:12s} {t.summary}")
    return 0


def _cmd_expr(args) -> int:
    arg_names = [a.strip() for a in args.args.split(",") if a.strip()]
    try:
        report = prove_expr(args.name, arg_names, args.expr, args.property,
                            run_lean=not args.no_lean, lean_timeout=args.lean_timeout)
    except ValueError as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    if args.out:
        out = Path(args.out)
        out.mkdir(parents=True, exist_ok=True)
        (out / f"{args.name}.py").write_text(report["artifacts"]["python"], encoding="utf-8")
        (out / f"{args.name}.lean").write_text(report["artifacts"]["lean"], encoding="utf-8")
    if args.json:
        print(json.dumps({k: v for k, v in report.items() if k != "python_fn"},
                         indent=2, default=str))
    else:
        print(f"{args.name}({', '.join(arg_names)}) = {args.expr}")
        for c in report["checks"]:
            print(f"[{c['name']}] {c['status']}: {c['detail']}"
                  + (f" counterexample={c['counterexample']}" if c["counterexample"] else ""))
        print(f"Verdict:     {'PROVEN (Z3)' if report['proven_by_z3'] else 'NOT PROVEN'}")
    return 0 if report["proven_by_z3"] else 1


def _cmd_check_python(args) -> int:
    """Verify a user-supplied Python function against a catalog spec (bounded)."""
    try:
        template = get_template(args.spec)
    except KeyError:
        print(f"error: unknown spec {args.spec!r}; known: {', '.join(t.id for t in TEMPLATES)}",
              file=sys.stderr)
        return 2
    # SECURITY: importing a Python file executes its top-level code. This is
    # the same trust as running the file directly -- only check files you
    # trust, and we say so out loud rather than doing it silently.
    print(f"warning: executing {args.file} as Python code (trusted input only)",
          file=sys.stderr)
    spec = importlib.util.spec_from_file_location("candidate", args.file)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    fn = getattr(mod, args.function or template.name, None)
    if fn is None:
        print(f"error: no function {args.function or template.name!r} in {args.file}",
              file=sys.stderr)
        return 2
    check = verify_python_callable(template, fn)
    print(f"[{check.name}] {check.status}: {check.detail}")
    if check.counterexample:
        print(f"counterexample: {check.counterexample}")
    return 0 if check.status == "passed" else 1


_DEMO_SPECS = [
    "maximum of two integers",
    "clamp x between 0 and 255",
    "absolute value of an integer",
    "sign of x returns -1 if negative, 0 if zero, 1 if positive",
    "x is even",
    "median of three numbers a, b and c",
    "sum of all elements in a list of integers",
    "factorial of n for n >= 0",
]


def _cmd_demo(args) -> int:
    ok = True
    for text in _DEMO_SPECS:
        print("=" * 72)
        result = prove_spec(text, out_dir=args.out, run_lean=not args.no_lean,
                            lean_timeout=args.lean_timeout)
        print(summarise(result))
        ok = ok and result.proven
    print("=" * 72)
    # Refutation demo: a buggy max2 is caught with a concrete counterexample.
    buggy = lambda a, b: a if a <= b else b  # noqa: E731 - demo mutant (returns min)
    check = verify_python_callable(get_template("max2"), buggy)
    print(f"[demo] buggy max2 -> [{check.name}] {check.status}: {check.detail}")
    print(f"[demo] counterexample: {check.counterexample}")
    return 0 if ok and check.status == "counterexample" else 1


def _cmd_llm(args) -> int:
    from .llm import LLMConfig, LLMTranslator

    try:
        config = LLMConfig.from_env()
    except ValueError as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    if config is None:
        print("error: no LLM API key configured. Set SPEC2PROOF_LLM_API_KEY "
              "(or OPENAI_API_KEY), optionally SPEC2PROOF_LLM_MODEL / "
              "SPEC2PROOF_LLM_BASE_URL. The deterministic parser needs no key: "
              "try `spec2proof prove \"<spec>\"` instead.", file=sys.stderr)
        return 2
    try:
        out = LLMTranslator(config).translate_with_repair(" ".join(args.spec))
    except RuntimeError as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    print(f"Translated in {out['attempts']} attempt(s): "
          f"{out['name']}({', '.join(out['args'])}) = {out['expr']}")
    print(f"Properties: {out['properties']}")
    print(f"Z3: {out['check'].status} -- {out['check'].detail}")
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="spec2proof",
        description="Plain-English specs -> verified Python + Lean 4 + Z3")
    sub = p.add_subparsers(dest="command")

    pp = sub.add_parser("prove", help="prove an English specification")
    pp.add_argument("spec", nargs="+", help="plain-English specification")
    pp.add_argument("-o", "--out", default=None, help="write .py/.lean artifacts here")
    pp.add_argument("--json", action="store_true")
    pp.add_argument("--no-lean", action="store_true", help="skip Lean compilation attempt")
    pp.add_argument("--lean-timeout", type=int, default=120)
    pp.set_defaults(func=_cmd_prove)

    sub.add_parser("list", help="list known templates").set_defaults(func=_cmd_list)

    pe = sub.add_parser("expr", help="verify a custom arithmetic expression against properties")
    pe.add_argument("--name", required=True)
    pe.add_argument("--args", required=True, help="comma-separated argument names, e.g. x,y")
    pe.add_argument("--expr", required=True, help='e.g. "x*x+1"')
    pe.add_argument("--property", action="append", required=True,
                    help='repeatable, e.g. "f(x) >= 1"')
    pe.add_argument("-o", "--out", default=None)
    pe.add_argument("--json", action="store_true")
    pe.add_argument("--no-lean", action="store_true")
    pe.add_argument("--lean-timeout", type=int, default=120)
    pe.set_defaults(func=_cmd_expr)

    pc = sub.add_parser("check-python", help="bounded-check a Python file against a known spec")
    pc.add_argument("--spec", required=True)
    pc.add_argument("--file", required=True)
    pc.add_argument("--function", default=None)
    pc.set_defaults(func=_cmd_check_python)

    pd = sub.add_parser("demo", help="run the example suite")
    pd.add_argument("-o", "--out", default=None)
    pd.add_argument("--no-lean", action="store_true")
    pd.add_argument("--lean-timeout", type=int, default=120)
    pd.set_defaults(func=_cmd_demo)

    pl = sub.add_parser("llm", help="translate an unseen spec with an LLM (optional, needs API key)")
    pl.add_argument("spec", nargs="+")
    pl.set_defaults(func=_cmd_llm)
    return p


def main(argv=None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if not getattr(args, "func", None):
        parser.print_help()
        return 2
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
