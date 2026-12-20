import unittest

from spec2proof.parser import UnknownSpecError, parse_spec


class TestParser(unittest.TestCase):
    def test_maximum(self):
        r = parse_spec("maximum of two integers")
        self.assertEqual(r.template_id, "max2")

    def test_clamp_params(self):
        r = parse_spec("clamp x between 0 and 255")
        self.assertEqual(r.template_id, "clamp")
        self.assertEqual(r.params, {"lo": 0, "hi": 255})

    def test_clamp_interval_params(self):
        r = parse_spec("clamp x to the interval [0, 100]")
        self.assertEqual(r.template_id, "clamp")
        self.assertEqual((r.params["lo"], r.params["hi"]), (0, 100))

    def test_absolute_value(self):
        self.assertEqual(parse_spec("absolute value of an integer").template_id, "abs_val")

    def test_sign(self):
        self.assertEqual(
            parse_spec("sign of x: -1 if negative, 0 if zero, 1 if positive").template_id,
            "sign")

    def test_is_even(self):
        self.assertEqual(parse_spec("check whether n is even").template_id, "is_even")

    def test_median(self):
        self.assertEqual(parse_spec("median of three numbers a, b and c").template_id, "median3")

    def test_sum_list(self):
        self.assertEqual(
            parse_spec("sum of all elements in a list of integers").template_id, "sum_list")

    def test_factorial(self):
        self.assertEqual(parse_spec("factorial of n").template_id, "factorial")

    def test_exact_id(self):
        self.assertEqual(parse_spec("max2").template_id, "max2")
        self.assertEqual(parse_spec("clamp").confidence, 1.0)

    def test_unknown_raises(self):
        with self.assertRaises(UnknownSpecError):
            parse_spec("implement a concurrent priority queue with work stealing")

    def test_empty_raises(self):
        with self.assertRaises(UnknownSpecError):
            parse_spec("   ")


if __name__ == "__main__":
    unittest.main()
