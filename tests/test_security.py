"""Security guardrail tests: every attack here was reproduced against the
pre-fix code (see README 'Security' section for the findings)."""

import io
import tempfile
import unittest
from contextlib import redirect_stderr
from pathlib import Path

from spec2proof.catalog import get
from spec2proof.cli import main as cli_main
from spec2proof.generators import generate_lean, generate_python
from spec2proof.generic import prove_expr
from spec2proof.llm import LLMConfig
from spec2proof.pipeline import prove_spec
from spec2proof.z3_verify import python_expr_fn, verify_expr_properties


class TestSpecTextInjection(unittest.TestCase):
    """User spec text must never break out of comments/docstrings in generated code."""

    def test_python_docstring_breakout_payload_not_executed(self):
        with tempfile.TemporaryDirectory() as td:
            marker = Path(td) / "PWNED.txt"
            payload = ('maximum of two integers """\n'
                       f'open(r"{marker.as_posix()}", "w").write("pwned")\n'
                       'XYZ="""')
            result = prove_spec(payload, run_lean=False)
            self.assertEqual(result.template_id, "max2")
            self.assertFalse(marker.exists(), "spec text injected into generated Python!")
            # and the generated module is still valid, working code
            ns = {}
            exec(result.artifacts["python"], ns)
            self.assertEqual(ns["max2"](3, 7), 7)

    def test_lean_newline_injection_stays_in_comments(self):
        payload = ("maximum of two integers\n"
                   "theorem injected_sorry : True := by sorry\n"
                   "#eval IO.println \"pwned\"")
        lean = generate_lean(get("max2"), payload)
        uncommented = "\n".join(
            line for line in lean.splitlines() if not line.lstrip().startswith("--"))
        self.assertNotIn("injected_sorry", uncommented)
        self.assertNotIn("#eval", uncommented)
        self.assertIn("-- theorem injected_sorry", lean)  # present, but commented

    def test_python_newline_injection_stays_in_comments(self):
        payload = "maximum of two integers\nimport os; os.system('echo pwned')\n\"\"\""
        code = generate_python(get("max2"), payload)
        # payload lines may only appear inside comment lines or the docstring;
        # the load-bearing check is execution semantics:
        ns = {}
        exec(code, ns)
        self.assertEqual(ns["max2"](-1, 5), 5)


class TestExprWhitelist(unittest.TestCase):
    ATTACKS = [
        "__import__('os')", "x.__class__", "[i for i in x]", "x[0]",
        "(lambda: 1)()", "open('f')", "x**2", "1.5 + x", "'str'", "x if x else 0",
        "{1: 2}", "__builtins__", "abs(x).__class__",
        "().__class__.__bases__[0].__subclasses__()", "eval('1')", "x; 1",
        "min(x, key=abs)", "unknown_name + 1",
    ]

    def test_python_expr_fn_rejects_attacks(self):
        for a in self.ATTACKS:
            with self.subTest(expr=a):
                with self.assertRaises(ValueError):
                    python_expr_fn(a, ["x"])

    def test_z3_verifier_rejects_attacks(self):
        for a in self.ATTACKS:
            with self.subTest(expr=a):
                with self.assertRaises(ValueError):
                    verify_expr_properties(a, ["x"], ["f(x) >= 0"], "f")

    def test_legit_exprs_still_work(self):
        self.assertEqual(python_expr_fn("x*x+1", ["x"])(3), 10)
        self.assertEqual(python_expr_fn("abs(x) + min(x, 5)", ["x"])(-2), 0)
        check = verify_expr_properties("x*x+1", ["x"], ["f(x) >= 1"], "f")
        self.assertEqual(check.status, "proven")


class TestNameValidation(unittest.TestCase):
    def test_bad_function_name_rejected_before_generation(self):
        with tempfile.TemporaryDirectory() as td:
            marker = Path(td) / "PWNED.txt"
            bad = 'f"""\nopen("%s", "w").write("pwned")\nX="""' % marker.as_posix()
            with self.assertRaises(ValueError):
                prove_expr(bad, ["x"], "x+1", [], run_lean=False)
            self.assertFalse(marker.exists())

    def test_bad_arg_name_rejected(self):
        with self.assertRaises(ValueError):
            prove_expr("f", ["x; import os"], "x+1", ["f(x) >= 0"], run_lean=False)

    def test_keyword_and_duplicate_names_rejected(self):
        with self.assertRaises(ValueError):
            prove_expr("class", ["x"], "x+1", ["class(x) >= 0"], run_lean=False)
        with self.assertRaises(ValueError):
            python_expr_fn("x+x", ["x", "x"])


class TestResourceLimits(unittest.TestCase):
    def test_deeply_nested_expr_is_valueerror_not_crash(self):
        deep = "(" * 3000 + "x" + ")" * 3000
        with self.assertRaises(ValueError):
            verify_expr_properties(deep, ["x"], ["f(x) >= 0"], "f")
        with self.assertRaises(ValueError):
            python_expr_fn(deep, ["x"])

    def test_long_chain_is_size_capped(self):
        long_expr = "+".join(["1"] * 3000)
        with self.assertRaises(ValueError):
            verify_expr_properties(long_expr, ["x"], ["f(x) >= 0"], "f")
        with self.assertRaises(ValueError):
            python_expr_fn(long_expr, ["x"])

    def test_solver_timeout_bounds_runtime(self):
        import time
        t0 = time.time()
        check = verify_expr_properties(
            "x*x*x*x + y*y*y*y", ["x", "y"], ["f(x, y) == 7"], "f",
            timeout_ms=300)
        elapsed = time.time() - t0
        self.assertIn(check.status, ("proven", "unknown", "counterexample"))
        self.assertLess(elapsed, 20, "solver was not bounded by its timeout")


class TestLLMEndpointGuardrail(unittest.TestCase):
    def test_plaintext_http_to_remote_host_rejected(self):
        with self.assertRaises(ValueError):
            LLMConfig(api_key="k", base_url="http://evil.example/v1")

    def test_https_and_loopback_http_allowed(self):
        LLMConfig(api_key="k", base_url="https://api.example.com/v1")
        LLMConfig(api_key="k", base_url="http://localhost:11434/v1")
        LLMConfig(api_key="k", base_url="http://127.0.0.1:11434/v1")

    def test_other_schemes_rejected(self):
        with self.assertRaises(ValueError):
            LLMConfig(api_key="k", base_url="ftp://example.com/v1")


class TestCheckPythonExecutesFileWithWarning(unittest.TestCase):
    """check-python imports the target file (executes top-level code, like
    running it). Guardrail: it must announce that, loudly, on stderr."""

    def test_warning_printed_and_semantics_documented_by_behavior(self):
        with tempfile.TemporaryDirectory() as td:
            marker = Path(td) / "ran.txt"
            target = Path(td) / "candidate.py"
            target.write_text(
                f"open(r'{marker.as_posix()}', 'w').write('ran')\n"
                "def max2(a, b):\n    return a\n",
                encoding="utf-8")
            err = io.StringIO()
            with redirect_stderr(err):
                rc = cli_main(["check-python", "--spec", "max2",
                               "--file", str(target), "--function", "max2"])
            self.assertIn("warning", err.getvalue().lower())
            self.assertTrue(marker.exists())  # import executed it: trusted-input only
            self.assertEqual(rc, 1)  # max2 returning `a` violates the spec


if __name__ == "__main__":
    unittest.main()
