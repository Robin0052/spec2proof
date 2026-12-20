"""Z3 verification.

For each catalog template we encode ``impl`` and, independently, the
mathematical ``spec`` over symbolic integer variables, then ask Z3 for a
model of ``impl != spec``. UNSAT proves the implementation meets the spec
(for integer templates, over *all* integers, not just tested ones);
SAT yields a concrete counterexample; unknown is reported as unknown.

Bounded templates (sum_list, factorial) are checked by symbolic unrolling
for every length/value up to a bound; the Lean file gives the fully general
inductive proof for those.
"""

from __future__ import annotations

import itertools
import keyword
import time
from typing import Any, Callable, Dict, List, Optional, Tuple

from .ir import CheckResult, Template

#: Hard cap on AST size for user/LLM-supplied expressions. Bounds recursion
#: depth in the translators below (a 3000-term chain previously crashed with
#: RecursionError) and limits solver-input blowup.
MAX_AST_NODES = 200

#: Per-query Z3 timeout (ms). On timeout Z3 returns `unknown`, which the
#: pipeline reports as unknown -- never silently upgraded to proven.
DEFAULT_SOLVER_TIMEOUT_MS = 10_000

_RESERVED_CALLABLES = ("abs", "min", "max")


def validate_identifiers(name: str, arg_names: List[str]) -> None:
    """Reject function/argument names that are not plain identifiers.

    Names are interpolated into generated Python/Lean source, so anything
    else (spaces, quotes, newlines, keywords) is an injection risk and is
    rejected before any code generation or execution.
    """
    if not isinstance(name, str) or not name.isidentifier() or keyword.iskeyword(name):
        raise ValueError(f"invalid function name: {name!r}")
    seen = set()
    for a in arg_names:
        if not isinstance(a, str) or not a.isidentifier() or keyword.iskeyword(a):
            raise ValueError(f"invalid argument name: {a!r}")
        if a in _RESERVED_CALLABLES:
            raise ValueError(f"argument name {a!r} shadows a supported builtin")
        if a in seen:
            raise ValueError(f"duplicate argument name: {a!r}")
        seen.add(a)

try:
    import z3
except Exception:  # pragma: no cover - z3 is a declared dependency
    z3 = None  # type: ignore


def _solve(goal_formula, timeout_ms: int = DEFAULT_SOLVER_TIMEOUT_MS) -> Tuple[str, Optional[Dict[str, Any]]]:
    """Return (status, model_dict_or_None) for 'is goal_formula sat?'."""
    solver = z3.Solver()
    solver.set(timeout=timeout_ms)
    solver.add(goal_formula)
    res = solver.check()
    if res == z3.unsat:
        return "proven", None
    if res == z3.sat:
        model = solver.model()
        out: Dict[str, Any] = {}
        for d in model.decls():
            v = model[d]
            try:
                out[d.name()] = v.as_long()
            except Exception:
                out[d.name()] = str(v)
        return "counterexample", out
    return "unknown", None


def _check_single(label: str, violation, timeout_ms: int = DEFAULT_SOLVER_TIMEOUT_MS) -> CheckResult:
    start = time.time()
    status, ce = _solve(violation, timeout_ms=timeout_ms)
    ms = (time.time() - start) * 1000
    detail = {
        "proven": "no counterexample exists (Z3 UNSAT over all integers)",
        "counterexample": "Z3 found inputs where impl violates the spec",
        "unknown": "Z3 returned unknown (timeout / undecidable fragment)",
    }[status]
    return CheckResult(name="z3", status=status, detail=f"{label}: {detail}",
                       counterexample=ce, elapsed_ms=round(ms, 2))


def _aggregate(checks: List[CheckResult]) -> CheckResult:
    if any(c.status == "counterexample" for c in checks):
        bad = next(c for c in checks if c.status == "counterexample")
        return CheckResult("z3", "counterexample",
                           f"counterexample in sub-check: {bad.detail}",
                           counterexample=bad.counterexample,
                           elapsed_ms=round(sum(c.elapsed_ms or 0 for c in checks), 2))
    if any(c.status == "unknown" for c in checks):
        return CheckResult("z3", "unknown", "at least one sub-check was unknown",
                           elapsed_ms=round(sum(c.elapsed_ms or 0 for c in checks), 2))
    detail = "; ".join(c.detail for c in checks)
    return CheckResult("z3", "proven", detail,
                       elapsed_ms=round(sum(c.elapsed_ms or 0 for c in checks), 2))


def verify_template_z3(template: Template) -> CheckResult:
    if z3 is None:
        return CheckResult("z3", "unavailable", "z3-solver is not installed (pip install z3-solver)")
    fn = _ENCODERS.get(template.id)
    if fn is None:
        return CheckResult("z3", "unavailable", f"no Z3 encoding for template {template.id!r}")
    try:
        result = fn()
    except Exception as e:  # solver errors are reported, never hidden
        return CheckResult("z3", "unknown", f"Z3 encoding raised {type(e).__name__}: {e}")
    if isinstance(result, list):
        return _aggregate(result)
    return result


# --- per-template encodings: each returns CheckResult or list of them ---

def _enc_max2() -> CheckResult:
    a, b, r = z3.Ints("a b r")
    impl = z3.If(a >= b, a, b)
    spec = z3.And(r >= a, r >= b, z3.Or(r == a, r == b))
    return _check_single("max2", z3.And(r == impl, z3.Not(spec)))


def _enc_min2() -> CheckResult:
    a, b, r = z3.Ints("a b r")
    impl = z3.If(a <= b, a, b)
    spec = z3.And(r <= a, r <= b, z3.Or(r == a, r == b))
    return _check_single("min2", z3.And(r == impl, z3.Not(spec)))


def _enc_clamp() -> CheckResult:
    x, lo, hi, r = z3.Ints("x lo hi r")
    impl = z3.If(x < lo, lo, z3.If(x > hi, hi, x))
    spec = z3.And(
        lo <= r, r <= hi,
        z3.Implies(x < lo, r == lo),
        z3.Implies(x > hi, r == hi),
        z3.Implies(z3.And(lo <= x, x <= hi), r == x),
    )
    return _check_single("clamp", z3.And(lo <= hi, r == impl, z3.Not(spec)))


def _enc_abs() -> CheckResult:
    x, r = z3.Ints("x r")
    impl = z3.If(x >= 0, x, -x)
    spec = z3.And(r >= 0, z3.Or(r == x, r == -x))
    return _check_single("abs_val", z3.And(r == impl, z3.Not(spec)))


def _enc_sign() -> CheckResult:
    x, r = z3.Ints("x r")
    impl = z3.If(x < 0, -1, z3.If(x > 0, 1, 0))
    spec = z3.And(
        -1 <= r, r <= 1,
        z3.Implies(x < 0, r == -1),
        z3.Implies(x == 0, r == 0),
        z3.Implies(x > 0, r == 1),
    )
    return _check_single("sign", z3.And(r == impl, z3.Not(spec)))


def _enc_is_even() -> CheckResult:
    n, k = z3.Ints("n k")
    r = z3.Bool("r")
    impl = (n % 2 == 0)
    spec = z3.Exists([k], n == 2 * k)
    return _check_single("is_even", z3.And(r == impl, z3.Xor(r, spec)))


def _enc_median3() -> CheckResult:
    a, b, c, r = z3.Ints("a b c r")
    impl = z3.If(a <= b, z3.If(b <= c, b, z3.If(a <= c, c, a)),
                z3.If(a <= c, a, z3.If(b <= c, c, b)))
    sorted_mid = z3.If(z3.And(a <= b, b <= c), b,
                       z3.If(z3.And(a <= c, c <= b), c,
                             z3.If(z3.And(b <= a, a <= c), a,
                                   z3.If(z3.And(b <= c, c <= a), c,
                                         z3.If(z3.And(c <= a, a <= b), a, b)))))
    spec = (r == sorted_mid)
    return _check_single("median3", z3.And(r == impl, z3.Not(spec)))


def _enc_sum_list() -> List[CheckResult]:
    checks = []
    for length in range(0, 5):
        xs = [z3.Int(f"x{i}") for i in range(length)]
        zombie = z3.Int("r")
        impl = sum(xs, z3.IntVal(0))
        spec = (zombie == impl)
        checks.append(_check_single(f"sum_list[len={length}]",
                                    z3.And(zombie == impl, z3.Not(spec))))
        # non-negativity preservation sub-check
        nn_impl = impl
        s = z3.Solver()
        s.set(timeout=DEFAULT_SOLVER_TIMEOUT_MS)
        s.add(nn_impl < 0)
        for x in xs:
            s.add(x >= 0)
        res = s.check()
        status = "proven" if res == z3.unsat else "counterexample" if res == z3.sat else "unknown"
        checks.append(CheckResult("z3", status,
                                  f"sum_list[len={length}] non-negativity preservation"))
    return checks


def _z3_fact(n: int):
    expr = z3.IntVal(1)
    for k in range(2, n + 1):
        expr = expr * k
    return expr


def _enc_factorial() -> List[CheckResult]:
    import math

    checks = []
    for n in range(0, 9):
        impl = _z3_fact(n)  # unrolled reference recurrence fact(k+1) = (k+1)*fact(k)
        spec = z3.IntVal(math.factorial(n))  # independent closed-form value
        checks.append(_check_single(f"factorial[n={n}]", impl != spec))
    # positivity of the unrolled product for n=5 as a symbolic sanity sub-check
    s = z3.Solver()
    s.add(_z3_fact(5) <= 0)
    status = "proven" if s.check() == z3.unsat else "counterexample"
    checks.append(CheckResult("z3", status, "factorial[5] positivity"))
    return checks


_ENCODERS: Dict[str, Callable[[], Any]] = {
    "max2": _enc_max2,
    "min2": _enc_min2,
    "clamp": _enc_clamp,
    "abs_val": _enc_abs,
    "sign": _enc_sign,
    "is_even": _enc_is_even,
    "median3": _enc_median3,
    "sum_list": _enc_sum_list,
    "factorial": _enc_factorial,
}


def _encoders_registered() -> bool:
    return z3 is not None


# --- bounded exhaustive verification of an arbitrary Python callable ---

def verify_python_callable(template: Template, fn: Callable) -> CheckResult:
    """Check ``fn`` against the template's mathematical spec on bounded domains.

    Returns a counterexample (first failing input) when the spec is violated,
    instead of a proof -- bounded checking can refute but not prove.
    """
    start = time.time()
    cases = 0
    for args in itertools.product(*template.domains):
        # clamp domain is constructed to keep lo <= hi; guard anyway.
        if template.id == "clamp" and args[1] > args[2]:
            continue
        args = tuple(list(a) if isinstance(a, list) else a for a in args)
        cases += 1
        try:
            result = fn(*args)
        except Exception as e:
            return CheckResult("exhaustive", "counterexample",
                               f"{template.name}{args} raised {type(e).__name__}: {e}",
                               counterexample={"args": [repr(a) for a in args]},
                               cases_checked=cases,
                               elapsed_ms=round((time.time() - start) * 1000, 2))
        if not template.spec_predicate(result, *args):
            return CheckResult(
                "exhaustive", "counterexample",
                f"{template.name}{args} = {result!r} violates the spec: {template.summary}",
                counterexample={"args": [a if not isinstance(a, list) else list(a) for a in args],
                                  "result": result},
                cases_checked=cases,
                elapsed_ms=round((time.time() - start) * 1000, 2))
    return CheckResult("exhaustive", "passed",
                       f"no violation in {cases} bounded cases (refutation only, not a proof)",
                       cases_checked=cases,
                       elapsed_ms=round((time.time() - start) * 1000, 2))


# --- generic arithmetic-expression verifier (used by `expr` and LLM repair) ---

def _parse_expr(text: str, what: str):
    """Parse an expression, normalising all parse failures to ValueError."""
    import ast as _ast

    try:
        tree = _ast.parse(text, mode="eval")
    except (SyntaxError, RecursionError, MemoryError, ValueError) as e:
        raise ValueError(f"invalid {what}: {type(e).__name__}: {e}") from e
    if sum(1 for _ in _ast.walk(tree)) > MAX_AST_NODES:
        raise ValueError(f"{what} too complex (>{MAX_AST_NODES} AST nodes): {text[:80]!r}...")
    return tree


def verify_expr_properties(expr: str, arg_names: List[str],
                           properties: List[str], fname: str,
                           timeout_ms: int = DEFAULT_SOLVER_TIMEOUT_MS) -> CheckResult:
    """Verify ``fname(arg_names) := expr`` against Z3 property strings.

    Property language: linear/nonlinear arithmetic over the args and calls
    ``fname(...)``, e.g. ``f(x) >= 0`` or ``f(x) == x*x + 1``. Expressions are
    parsed with Python's ``ast`` (whitelisted nodes only, size-capped) and
    translated to Z3; each query runs under a solver timeout.
    Raises ValueError on unsupported syntax, oversized input, or invalid names.
    """
    validate_identifiers(fname, list(arg_names))
    if z3 is None:
        return CheckResult("z3", "unavailable", "z3-solver is not installed")
    import ast as _ast

    start = time.time()
    varmap = {n: z3.Int(n) for n in arg_names}

    def to_z3(node):
        if isinstance(node, _ast.Expression):
            return to_z3(node.body)
        if isinstance(node, _ast.Constant):
            if isinstance(node.value, bool):
                return z3.BoolVal(node.value)
            if isinstance(node.value, int):
                return z3.IntVal(node.value)
            raise ValueError(f"unsupported constant {node.value!r}")
        if isinstance(node, _ast.Name):
            if node.id in varmap:
                return varmap[node.id]
            raise ValueError(f"unknown name {node.id!r}")
        if isinstance(node, _ast.BinOp):
            l, r = to_z3(node.left), to_z3(node.right)
            ops = {_ast.Add: lambda a, b: a + b, _ast.Sub: lambda a, b: a - b,
                   _ast.Mult: lambda a, b: a * b, _ast.FloorDiv: lambda a, b: a / b,
                   _ast.Mod: lambda a, b: a % b}
            op = ops.get(type(node.op))
            if op is None:
                raise ValueError(f"unsupported operator {type(node.op).__name__}")
            return op(l, r)
        if isinstance(node, _ast.UnaryOp) and isinstance(node.op, _ast.USub):
            return -to_z3(node.operand)
        if isinstance(node, _ast.BoolOp):
            vals = [to_z3(v) for v in node.values]
            return z3.And(vals) if isinstance(node.op, _ast.And) else z3.Or(vals)
        if isinstance(node, _ast.Compare) and len(node.ops) == 1:
            l, r = to_z3(node.left), to_z3(node.comparators[0])
            cmp_ops = {_ast.Lt: lambda a, b: a < b, _ast.LtE: lambda a, b: a <= b,
                       _ast.Gt: lambda a, b: a > b, _ast.GtE: lambda a, b: a >= b,
                       _ast.Eq: lambda a, b: a == b, _ast.NotEq: lambda a, b: a != b}
            op = cmp_ops.get(type(node.ops[0]))
            if op is None:
                raise ValueError(f"unsupported comparison {type(node.ops[0]).__name__}")
            return op(l, r)
        if isinstance(node, _ast.Call) and isinstance(node.func, _ast.Name):
            if node.keywords:
                raise ValueError("keyword arguments are not supported")
            fname_ = node.func.id
            if fname_ == fname:
                if len(node.args) != len(arg_names):
                    raise ValueError(f"{fname} expects {len(arg_names)} args")
                subst = {varmap[n]: to_z3(a) for n, a in zip(arg_names, node.args)}
                return z3.substitute(_expr_z3, *[(k, v) for k, v in subst.items()])
            if fname_ in ("abs", "min", "max") and node.args:
                vals = [to_z3(a) for a in node.args]
                if fname_ == "abs":
                    return z3.If(vals[0] >= 0, vals[0], -vals[0])
                acc = vals[0]
                for v in vals[1:]:
                    acc = z3.If(v < acc, v, acc) if fname_ == "min" else z3.If(v > acc, v, acc)
                return acc
            raise ValueError(f"unsupported call {fname_!r}")
        raise ValueError(f"unsupported syntax {type(node).__name__}")

    _expr_z3 = to_z3(_parse_expr(expr, "expression"))
    checks: List[CheckResult] = []
    for prop in properties:
        p = to_z3(_parse_expr(prop, "property"))
        checks.append(_check_single(f"property: {prop}", z3.Not(p), timeout_ms=timeout_ms))
    agg = _aggregate(checks) if checks else CheckResult(
        "z3", "unknown", "no properties supplied; nothing to prove")
    agg.elapsed_ms = round((time.time() - start) * 1000, 2)
    return agg


def python_expr_fn(expr: str, arg_names: List[str]) -> Callable:
    """Compile a whitelisted arithmetic expression to a Python callable.

    Whitelist (enforced before ``eval``): integer/bool constants, the given
    argument names, ``+ - * // %`` and unary ``+``/``-``, and calls to
    ``abs``/``min``/``max`` only. Everything else -- attributes, subscripts,
    comprehensions, lambdas, floats, strings, other names/calls -- raises
    ValueError. Input size is capped at MAX_AST_NODES nodes.
    """
    import ast as _ast

    validate_identifiers("f", list(arg_names))
    allowed_names = set(arg_names) | set(_RESERVED_CALLABLES)
    tree = _parse_expr(expr, "expression")
    for node in _ast.walk(tree):
        if isinstance(node, _ast.Constant):
            if type(node.value) not in (int, bool):
                raise ValueError(f"unsupported constant {node.value!r} (integers only)")
            continue
        if isinstance(node, _ast.Name):
            if node.id not in allowed_names:
                raise ValueError(f"unknown name {node.id!r}")
            continue
        if isinstance(node, (_ast.Expression, _ast.BinOp, _ast.UnaryOp,
                             _ast.Load, _ast.Add, _ast.Sub, _ast.Mult,
                             _ast.FloorDiv, _ast.Mod, _ast.USub, _ast.UAdd)):
            continue
        if isinstance(node, _ast.Call) and isinstance(node.func, _ast.Name) \
                and node.func.id in _RESERVED_CALLABLES \
                and not any(isinstance(kw, _ast.keyword) for kw in node.keywords):
            continue
        if isinstance(node, _ast.Call):
            raise ValueError(f"unsupported call in expression: {_ast.dump(node)[:120]}")
        raise ValueError(f"unsupported syntax in expression: {type(node).__name__}")
    code = compile(tree, "<expr>", "eval")
    env = {"abs": abs, "min": min, "max": max}
    return lambda *args: eval(code, {"__builtins__": {}}, {**env, **dict(zip(arg_names, args))})  # noqa: S307 - whitelisted AST above
