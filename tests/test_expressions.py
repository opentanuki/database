import unittest
from fractions import Fraction

from tools.catalogue import validator
from tools.expressions import UnsupportedValue, evaluate, parse


class Expressions(unittest.TestCase):
    def test_exact_arithmetic(self):
        cases = {
            "2*n-1": 9,
            "3*n/2": Fraction(15, 2),
            "0.1+0.2": Fraction(3, 10),
            "-2^2": -4,
            "2^3^2": 512,
            "2^-3": Fraction(1, 8),
            "4^(3/2)": 8,
            "sqrt(4/9)": Fraction(2, 3),
            "N*log2(N)": 10240,
            "log(1/27,3)": -3,
            "min(floor(-1/2),max(n,3))": -1,
            "ceil(7/2)": 4,
            "n + alpha": Fraction(16, 3),
            "logstar(1)": 0,
            "logstar(N)": 4,
            "N*(1+logstar(n))": 4096,
            "logstar(2^8000)": 5,
        }
        for source, expected in cases.items():
            with self.subTest(source=source):
                value = evaluate(source, {"n": 5, "N": 1024, "alpha": Fraction(1, 3)})
                self.assertIsInstance(value, Fraction)
                self.assertEqual(value, expected)

    def test_syntax_is_checked_without_evaluating_symbols(self):
        v = validator("common", "scalarValue")
        v.validate({"expression": "3*n/2", "latex": r"\frac32 n"})
        for source in ("", "2n", "a.b", "2**3", "n+", "m n", "(1", "1)",
                       "sin(1)", "sqrt(1,2)", "__import__('os')", "1;2", "n\n"):
            with self.subTest(source=source):
                with self.assertRaises(ValueError):
                    parse(source)
                self.assertFalse(v.is_valid({"expression": source}))
        self.assertFalse(v.is_valid({"latex": "n"}))
        self.assertFalse(v.is_valid(r"\frac32 n"))

    def test_undefined_and_unsupported_values(self):
        for source in ("1/0", "unknown+1", "0^0", "0^-1", "sqrt(-1)", "log(1,1)"):
            with self.subTest(source=source), self.assertRaises(ValueError):
                evaluate(source)
        for value in (0.1, True, "3"):
            with self.assertRaises(ValueError):
                evaluate("n", {"n": value})
        for source in ("sqrt(2)", "log2(3)", "3^(1/3)", "2^8192", "2^(2^100)",
                       "("*70 + "1" + ")"*70, "1+"*256 + "1"):
            with self.subTest(source=source), self.assertRaises(UnsupportedValue):
                evaluate(source)
