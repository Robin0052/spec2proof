import unittest

from spec2proof.catalog import TEMPLATES, get
from spec2proof.generators import generate_lean, generate_python
from spec2proof.pipeline import prove_spec
from spec2proof.z3_verify import (
    verify_expr_properties,
    verify_python_callable,
    verify_template_z3,
)


class TestZ3Templates(unittest.TestCase):
    def test_all_templates_proven_by_z3(self):
        for t in TEMPLATES:
            with self.subTest(template=t.id):
                check = verify_template_z3(t)
                self.assertEqual(check.status, "proven", msg=f"{t.id}: {check.detail} {check.counterexample}")

    def test_buggy_max2_refuted_with_counterexample(self):
        buggy = lambda a, b: a if a <= b else b  # returns min
        check = verify_python_callable(get("max2"), buggy)
        self.assertEqual(check.status, "counterexample")
        self.assertIsNotNone(check.counterexample)

    def test_buggy_clamp_refuted(self):
        def buggy(x, lo, hi):
            return x  # ignores bounds
        check = verify_python_callable(get("clamp"), buggy)
        self.assertEqual(check.status, "counterexample")

    def test_correct_impl_passes_exhaustive(self):
        for t in TEMPLATES:
            with self.subTest(template=t.id):
                ns = {}
                exec(t.python_impl, ns)
                check = verify_python_callable(t, ns[t.name])
                self.assertEqual(check.status, "passed", msg=f"{t.id}: {check.detail}")
                self.assertGreater(check.cases_checked, 0)


class TestGeneration(unittest.TestCase):
    def test_generated_python_executes_and_examples_hold(self):
        for t in TEMPLATES:
            with self.subTest(template=t.id):
                code = generate_python(t, t.summary)
                ns = {"__name__": "gen"}
                exec(code, ns)
                fn = ns[t.name]
                for args, expected in t.examples:
                    arg_tuple = args if isinstance(args, tuple) else (args,)
                    self.assertEqual(fn(*arg_tuple), expected)

    def test_lean_has_no_sorry_and_has_theorems(self):
        for t in TEMPLATES:
            with self.subTest(template=t.id):
                lean = generate_lean(t, t.summary)
                self.assertNotIn("sorry", lean)
                self.assertIn("theorem", lean)
                self.assertIn("#print axioms", lean)

    def test_pipeline_proven(self):
        for spec, tid in [("maximum of two integers", "max2"),
                          ("absolute value of an integer", "abs_val"),
                          ("clamp x between 0 and 255", "clamp")]:
            with self.subTest(spec=spec):
                result = prove_spec(spec, run_lean=False)
                self.assertEqual(result.template_id, tid)
                self.assertTrue(result.proven)


class TestGenericExpr(unittest.TestCase):
    def test_nonneg_square_plus_one_proven(self):
        check = verify_expr_properties("x*x+1", ["x"], ["f(x) >= 1"], "f")
        self.assertEqual(check.status, "proven")

    def test_false_property_refuted(self):
        check = verify_expr_properties("x*x+1", ["x"], ["f(x) < 1"], "f")
        self.assertEqual(check.status, "counterexample")
        self.assertIsNotNone(check.counterexample)

    def test_unsupported_syntax_rejected(self):
        with self.assertRaises(ValueError):
            verify_expr_properties("__import__('os')", ["x"], ["f(x) >= 0"], "f")


if __name__ == "__main__":
    unittest.main()
