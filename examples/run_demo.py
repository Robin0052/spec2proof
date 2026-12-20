"""Library-level demo: English spec -> proven code, plus a refutation.

Run from the repo root:  python examples/run_demo.py
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from spec2proof import prove_spec  # noqa: E402
from spec2proof.catalog import get  # noqa: E402
from spec2proof.z3_verify import verify_python_callable  # noqa: E402

SPECS = [
    "maximum of two integers",
    "clamp x between 0 and 255",
    "absolute value of an integer",
    "median of three numbers a, b and c",
    "sum of all elements in a list of integers",
]

for spec in SPECS:
    result = prove_spec(spec, run_lean=False)
    status = {c.name: c.status for c in result.checks}
    print(f"{spec!r:55s} -> {result.template_name:10s} proven_by_z3={result.proven} checks={status}")

# A buggy implementation is refuted with a concrete counterexample.
buggy_max2 = lambda a, b: a if a <= b else b  # noqa: E731 - returns the minimum
check = verify_python_callable(get("max2"), buggy_max2)
print(f"\nbuggy max2 (returns min): status={check.status}")
print(f"  {check.detail}")
print(f"  counterexample: {check.counterexample}")
assert check.status == "counterexample"
