"""End-to-end pipeline: English spec -> Python code + Lean 4 proof -> Z3/Lean checks."""

from __future__ import annotations

import importlib.util
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional

from .catalog import get as get_template
from .generators import generate_lean, generate_python
from .ir import CheckResult, ParseResult, VerificationResult
from .parser import parse_spec
from .z3_verify import verify_python_callable, verify_template_z3


def _load_module_from_source(source: str, mod_name: str):
    path = Path(tempfile.mkdtemp(prefix="spec2proof_")) / f"{mod_name}.py"
    path.write_text(source, encoding="utf-8")
    spec = importlib.util.spec_from_file_location(mod_name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = module
    spec.loader.exec_module(module)
    return module


def check_lean(lean_source: str, timeout: int = 120) -> CheckResult:
    """Compile a Lean file if a `lean` executable is on PATH; never fake success."""
    lean = shutil.which("lean")
    if lean is None:
        # common Windows install location not yet on PATH for this process
        cand = Path(os.path.expanduser("~/.elan/bin/lean.exe"))
        if cand.exists():
            lean = str(cand)
    if lean is None:
        return CheckResult(
            "lean4", "unavailable",
            "lean executable not found on PATH; Lean proof was generated but NOT "
            "compiled. Install Lean 4 via elan (https://lean-lang.org) and re-run.")
    start = time.time()
    with tempfile.TemporaryDirectory(prefix="spec2proof_lean_") as td:
        f = Path(td) / "Main.lean"
        f.write_text(lean_source, encoding="utf-8")
        try:
            proc = subprocess.run([lean, str(f)], capture_output=True, text=True,
                                  timeout=timeout)
        except subprocess.TimeoutExpired:
            return CheckResult("lean4", "failed",
                               f"lean timed out after {timeout}s",
                               elapsed_ms=round((time.time() - start) * 1000, 2))
    ms = round((time.time() - start) * 1000, 2)
    if proc.returncode == 0:
        axioms = proc.stdout.strip().splitlines()[-1] if proc.stdout.strip() else ""
        return CheckResult("lean4", "compiled",
                           f"lean accepted the file. {axioms}".strip(), elapsed_ms=ms)
    tail = (proc.stderr or proc.stdout).strip().splitlines()[-8:]
    return CheckResult("lean4", "failed",
                       "lean rejected the file:\n" + "\n".join(tail), elapsed_ms=ms)


def prove_spec(spec_text: str, out_dir: Optional[str] = None,
               run_lean: bool = True, lean_timeout: int = 120) -> VerificationResult:
    parsed: ParseResult = parse_spec(spec_text)
    return prove_parsed(parsed, out_dir=out_dir, run_lean=run_lean,
                        lean_timeout=lean_timeout)


def prove_parsed(parsed: ParseResult, out_dir: Optional[str] = None,
                 run_lean: bool = True, lean_timeout: int = 120) -> VerificationResult:
    template = get_template(parsed.template_id)
    py_code = generate_python(template, parsed.spec_text, parsed.params)
    lean_code = generate_lean(template, parsed.spec_text, parsed.params)

    result = VerificationResult(
        spec_text=parsed.spec_text,
        template_id=template.id,
        template_name=template.name,
        confidence=parsed.confidence,
        params=dict(parsed.params),
        artifacts={"python": py_code, "lean": lean_code},
    )

    # Z3 symbolic verification of the reference implementation.
    result.checks.append(verify_template_z3(template))

    # Bounded exhaustive check of the *generated* Python module.
    try:
        mod = _load_module_from_source(py_code, f"spec2proof_gen_{template.id}")
        fn = getattr(mod, template.name)
        result.checks.append(verify_python_callable(template, fn))
    except Exception as e:
        result.checks.append(CheckResult(
            "exhaustive", "failed", f"generated Python failed to load/run: {type(e).__name__}: {e}"))

    # Lean compilation when a toolchain is present.
    if run_lean:
        result.checks.append(check_lean(lean_code, timeout=lean_timeout))

    if out_dir:
        out = Path(out_dir)
        out.mkdir(parents=True, exist_ok=True)
        (out / f"{template.name}.py").write_text(py_code, encoding="utf-8")
        (out / f"{template.name}.lean").write_text(lean_code, encoding="utf-8")
        result.artifacts["_files"] = str(out)
    return result


def summarise(result: VerificationResult) -> str:
    lines = [
        f"Spec:        {result.spec_text}",
        f"Template:    {result.template_name} ({result.template_id}, confidence {result.confidence})",
    ]
    if result.params:
        lines.append(f"Parameters:  {result.params}")
    for c in result.checks:
        extra = ""
        if c.counterexample:
            extra = f" counterexample={c.counterexample}"
        if c.cases_checked is not None:
            extra += f" cases={c.cases_checked}"
        lines.append(f"[{c.name}] {c.status}: {c.detail}{extra}")
    verdict = ("PROVEN (Z3)" if result.proven else
               "NOT PROVEN -- see checks above")
    lean = next((c for c in result.checks if c.name == "lean4"), None)
    if lean is not None:
        verdict += f"; Lean: {lean.status}"
    lines.append(f"Verdict:     {verdict}")
    return "\n".join(lines)
