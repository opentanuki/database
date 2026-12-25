"""The circuit-text parser, operation counts, model rules, and exact evaluation."""

import re
import unittest
from fractions import Fraction
from pathlib import Path

from tools import circuits
from tools.catalogue import ROOT
from tools.lint import load

HEADER = "input a0 a1\ninput b0 b1\noutput c0 c1\n"
# complex multiplication with three products, in the style of Karatsuba
KARATSUBA = HEADER + """\
# (a0 + a1 i)(b0 + b1 i)
p = a0 * b0
q = a1 * b1
sa = a0 + a1
sb = b0 + b1
r = sa * sb
c0 = p - q
c1 = r - p - q
"""


def model(key, slug, **fields):
    return dict(id=key, version=1, slug=slug, **fields)


SEPARATED = model("MOD000003", "separated-dyadic-circuits")
DYADIC = model("MOD000004", "dyadic-straight-line-programs")
BILINEAR = model("MOD000001", "bilinear-algorithms")
OPERATIONS = model("MOD000009", "straight-line-programs", operations=["add", "subtract", "multiply", "scalar-multiply", "negate"])
SIGNS = model("MOD000011", "straight-line-programs-counted-signs", operations=OPERATIONS["operations"])
PRODUCTS = model("MEAS000003", "products")
ADDITIONS = model("MEAS000004", "additions")
TOTAL = model("MEAS000006", "total-operations")
RANK = model("MEAS000001", "tensor-rank")


def pentarnion_product():
    """The pentarnion product from its coordinate formula in the basis 1, I, J, K, L, with x_r numbered r and y_s
    numbered 5 + s, independently of the circuit files."""
    out = [{} for _ in range(5)]

    def add(k, r, s, c):
        m = (r, 5 + s)
        out[k][m] = out[k].get(m, 0) + Fraction(c)
        if not out[k][m]:
            del out[k][m]

    add(0, 0, 0, 1)
    for r in range(1, 5):
        add(0, r, r, -2)
        add(r, 0, r, 1)
        add(r, r, 0, 1)
    # u x v has the coordinates w23 - w24 - w34, -w13 - w14 - w34, w12 - w14 - w24, w12 - w13 + w23
    for k, pairs in {1: [(2, 3, 1), (2, 4, -1), (3, 4, -1)], 2: [(1, 3, -1), (1, 4, -1), (3, 4, -1)],
                     3: [(1, 2, 1), (1, 4, -1), (2, 4, -1)], 4: [(1, 2, 1), (1, 3, -1), (2, 3, 1)]}.items():
        for r, s, c in pairs:
            add(k, r, s, c)
            add(k, s, r, -c)
    return out


class Parser(unittest.TestCase):
    def test_parse(self):
        program = circuits.parse(KARATSUBA)
        self.assertEqual(program.inputs, [["a0", "a1"], ["b0", "b1"]])
        self.assertEqual(program.outputs, ["c0", "c1"])
        self.assertEqual(program.input_lines, [1, 2])
        self.assertEqual(program.output_line, 3)
        r = program.by_name()["r"]
        self.assertEqual((r.number, r.factors, r.text), (9, ("sa", "sb"), "r = sa * sb"))
        self.assertEqual(program.by_name()["c1"].terms, ((1, "r"), (-1, "p"), (-1, "q")))

    def test_coefficients(self):
        program = circuits.parse(HEADER + "x = -2*a0 + a1/2 - 3/4*b0\ny = -3/2*x * b1\nc0 = x\nc1 = -y\n")
        x, y, _, c1 = program.lines
        self.assertEqual(x.terms, ((-2, "a0"), (Fraction(1, 2), "a1"), (Fraction(-3, 4), "b0")))
        self.assertEqual((y.factors, y.coefficient), (("x", "b1"), Fraction(-3, 2)))
        self.assertTrue(program.lines[2].is_copy)
        self.assertEqual(c1.terms, ((-1, "y"),))
        self.assertEqual(circuits.parse(HEADER + "c0 = 1/2*a0 * b0\nc1 = a1  *  b1\n").lines[0].coefficient,
                         Fraction(1, 2))

    def test_errors_name_the_line(self):
        for text, line, message in [
            ("output c0\n", 1, "follows the input lines"),
            ("input a\ninput b\nc = a * b\n", 3, "before the first assignment"),
            (HEADER + "output c0\n", 4, "second output line"),
            (HEADER + "input z\n", 4, "come before the output line"),
            ("input a input\noutput a\n", 1, "reserved word"),
            ("input a a\noutput a\n", 1, "already an input"),
            (HEADER + "c0 = a0 + a1\nc0 = a1\n", 5, "already defined on line 4"),
            (HEADER + "c0 = x + a1\nx = a0\n", 4, "x is used before it is defined"),
            (HEADER + "c0 = a0 * b0\n", 3, "output c1 is never defined"),
            (HEADER + "c0 = 1*a0\n", 4, "leave out a coefficient of 1"),
            (HEADER + "c0 = 1/2*a0\n", 4, "as x/2"),
            (HEADER + "c0 = 2/4*a0\n", 4, "lowest terms"),
            (HEADER + "c0 = a0/1\n", 4, "division of a0 by 1"),
            (HEADER + "c0 = 0*a0\n", 4, "cannot be zero"),
            (HEADER + "c0 = 02*a0\n", 4, "leading zero"),
            (HEADER + "c0 = 3*a0/2\n", 4, "once, as p/q*a0"),
            (HEADER + "c0 = +a0\n", 4, "leading +"),
            (HEADER + "c0 = a0 - -a1\n", 4, "each sign once"),
            (HEADER + "c0 = a0 * b0 * b1\n", 4, "exactly two names"),
            (HEADER + "c0 = a1 + a0 * b0\n", 4, "stands alone"),
            (HEADER + "c0 = a0/2 * b0\n", 4, "before it, as c*x*y"),
            (HEADER + "c0 = a0 + a1 - a0\n", 4, "appears twice"),
            (HEADER + "c0 = a0 ^ 2\n", 4, "unexpected character '^'"),
            (HEADER + "c0 = a0 a1\n", 4, "expected + or -"),
            (HEADER + "c0 = 2 a0\n", 4, "expected * after a coefficient"),
            (HEADER + "c0 a0\n", 4, "expected an assignment"),
            (HEADER + " c0 = a0\n", 4, "first column"),
            (HEADER + "c0 = a0\r\n", 4, "Unix line endings"),
            ("# no program\n", None, "at least one input line"),
            ("input a\n", None, "needs an output line"),
        ]:
            with self.subTest(text=text):
                with self.assertRaisesRegex(circuits.CircuitError, re.escape(message)) as caught:
                    circuits.parse(text)
                self.assertEqual(caught.exception.line, line)
                if line:
                    self.assertTrue(str(caught.exception).startswith(f"line {line}: "))

    def test_comments_and_blank_lines(self):
        program = circuits.parse("# header\n\ninput a\n# middle\noutput a\n\n")
        self.assertEqual((program.lines, program.outputs), ([], ["a"]))


class Analysis(unittest.TestCase):
    def test_counts_and_depth(self):
        program = circuits.parse(KARATSUBA)
        a = circuits.analyze(program)
        self.assertEqual((a.products, a.additions, a.subtractions, a.scalar_multiplications, a.negations),
                         (3, 2, 3, 0, 0))
        # sa and sb take one step, r a second, and r - p - q two more
        self.assertEqual((a.depths["r"], a.depths["c1"], a.depth), (2, 4, 4))
        self.assertTrue(a.separated and a.bilinear)
        self.assertEqual(a.unused, [])

    def test_signs_are_absorbed(self):
        program = circuits.parse(HEADER + "x = -a0 + a1\ny = -a0 - a1\nz = -2*a0 - a1\nw = -a0\n"
                                          "c0 = x * y\nc1 = z * w\n")
        a = circuits.analyze(program)
        # -a0 + a1 is a subtraction, -a0 - a1 needs a negation, and -2*a0 absorbs its sign in the scaling
        self.assertEqual((a.additions, a.subtractions, a.negations, a.scalar_multiplications), (1, 2, 2, 1))
        self.assertFalse(a.separated)

    def test_dyadic_gates(self):
        program = circuits.parse(HEADER + "x = a0 + 2*a1\nt = x/2\nc0 = t * b0\nm = x * b1\nc1 = -m\n")
        a = circuits.analyze(program)
        # changing the sign of an output is free, and halving a wire is one gate
        self.assertEqual(circuits.dyadic_gates(program, a, "dyadic"), 2)
        program = circuits.parse(HEADER + "x = a0 + 3*a1\nc0 = x * b0\nc1 = a1 * b1\n")
        with self.assertRaisesRegex(circuits.CircuitError, "line 4: the weight 3"):
            circuits.dyadic_gates(program, circuits.analyze(program), "dyadic")
        program = circuits.parse(HEADER + "x = 5*a0\nc0 = x * b0\nc1 = a1 * b1\n")
        with self.assertRaisesRegex(circuits.CircuitError, "cannot scale by 5"):
            circuits.dyadic_gates(program, circuits.analyze(program), "dyadic")

    def test_shape(self):
        program = circuits.parse(KARATSUBA)
        circuits.check_shape(program, [2, 2, 2])
        circuits.check_shape(program, [None, 2, None])
        for sizes, message in (([2, 2], "2 input lines"), ([3, 2, 2], "line 1: input 1 has 2"),
                               ([2, 2, 4], "line 3: output has 2")):
            with self.assertRaisesRegex(circuits.CircuitError, message):
                circuits.check_shape(program, sizes)


class Costs(unittest.TestCase):
    def cost(self, text, model, measure, resolve=None):
        program = circuits.parse(text)
        return circuits.cost(program, circuits.analyze(program), model, measure, resolve)

    def test_models(self):
        self.assertEqual(self.cost(KARATSUBA, SEPARATED, PRODUCTS), 3)
        self.assertEqual(self.cost(KARATSUBA, SEPARATED, ADDITIONS), 5)
        self.assertEqual(self.cost(KARATSUBA, SEPARATED, TOTAL), 8)
        self.assertEqual(self.cost(KARATSUBA, BILINEAR, RANK), 3)
        self.assertEqual(self.cost(KARATSUBA, OPERATIONS, TOTAL), 8)
        scaled = HEADER + "x = 2*a0 - a1\nc0 = x * b0\nm = a1 * b1\nc1 = -m\n"
        self.assertEqual(self.cost(scaled, OPERATIONS, TOTAL), 4)
        self.assertEqual(self.cost(scaled, SIGNS, TOTAL), 5)
        self.assertEqual(self.cost(scaled, DYADIC, TOTAL), 3)

    def test_rules_reject_other_forms(self):
        mixed = HEADER + "s = a0 + b0\nc0 = s * s\nc1 = a1 * b1\n"
        with self.assertRaisesRegex(circuits.CircuitError, "separated circuit"):
            self.cost(mixed, SEPARATED, PRODUCTS)
        with self.assertRaisesRegex(circuits.CircuitError, "bilinear algorithm"):
            self.cost(mixed, BILINEAR, RANK)
        self.assertEqual(self.cost(mixed, DYADIC, PRODUCTS), 2)
        with self.assertRaisesRegex(circuits.CircuitError, "no rule evaluates MEAS000001 v1 under MOD000009"):
            self.cost(KARATSUBA, OPERATIONS, RANK)
        with self.assertRaisesRegex(circuits.CircuitError, "no rule evaluates MEAS000009"):
            self.cost(KARATSUBA, OPERATIONS, model("MEAS000009", "and-count"))
        # a rule applies only to the record it was written for
        with self.assertRaisesRegex(circuits.CircuitError, "no rule"):
            self.cost(KARATSUBA, dict(SEPARATED, slug="other"), PRODUCTS)
        limited = dict(OPERATIONS, operations=["add", "multiply"])
        with self.assertRaisesRegex(circuits.CircuitError, "line 10: the model does not permit subtract"):
            self.cost(KARATSUBA, limited, TOTAL)

    def test_weighted_and_vector_measures(self):
        weighted = model("MEAS000099", "weighted", aggregation_rule="weighted-sum",
                         costs={"add": 1, "subtract": 1, "multiply": 3, "scalar-multiply": 0.5})
        text = HEADER + "x = 2*a0 - a1\nc0 = x * b0\nc1 = a1 * b1\n"
        self.assertEqual(self.cost(text, OPERATIONS, weighted), Fraction(15, 2))
        # without scalar-multiply among its operations, a model counts a scaling as a product
        plain = dict(OPERATIONS, operations=["add", "subtract", "multiply"])
        self.assertEqual(self.cost(text, plain, weighted), 10)
        pair = model("MEAS000005", "pair", components={"p": {"measure": "products"}, "a": {"measure": "additions"}})
        resolve = {"products": PRODUCTS, "additions": ADDITIONS}.get
        self.assertEqual(self.cost(KARATSUBA, SEPARATED, pair, resolve), {"p": 3, "a": 5})


class Evaluation(unittest.TestCase):
    def test_complex_product(self):
        a0, a1, b0, b1 = range(4)
        expected = [{(a0, b0): 1, (a1, b1): -1}, {(a0, b1): 1, (a1, b0): 1}]
        self.assertEqual(circuits.evaluate(circuits.parse(KARATSUBA)), expected)
        wrong = circuits.parse(KARATSUBA.replace("c0 = p - q", "c0 = p + q"))
        self.assertEqual(circuits.differences(circuits.evaluate(wrong), expected, wrong.outputs), ["c0"])
        # modulo 2 the sign of q does not matter
        self.assertEqual(circuits.reduce(circuits.evaluate(wrong), 2), circuits.reduce(expected, 2))

    def test_limits(self):
        lines = ["input a b", "output z", "s = a + b"] + [f"s{i} = {'s' if i == 0 else f's{i - 1}'} * {'s' if i == 0 else f's{i - 1}'}" for i in range(12)]
        program = circuits.parse("\n".join(lines + ["z = s11"]) + "\n")
        with self.assertRaises(circuits.TooLarge):
            circuits.evaluate(program, limit=10000)

    def test_slp(self):
        square = load(ROOT / "maps/quaternion-squaring/square.yml")
        program = circuits.parse("input a b c d\noutput real i j k\naa = a * a\nbb = b * b\ncc = c * c\n"
                                 "dd = d * d\nreal = aa - bb - cc - dd\nt = 2*a\ni = t * b\nj = t * c\nk = t * d\n")
        self.assertEqual(circuits.evaluate(program), circuits.evaluate_slp(square))

    def test_pentarnion_circuits(self):
        """Every recorded pentarnion circuit computes the coordinate formula of the pentarnion product."""
        files = sorted(Path(ROOT / "circuits").glob("pentarnion-multiplication-*/*.txt"))
        self.assertEqual(len(files), 3)
        for file in files:
            with self.subTest(file=file.name):
                program = circuits.parse(file.read_text(encoding="utf-8"))
                self.assertEqual(circuits.evaluate(program), pentarnion_product())

    def test_denominators(self):
        program = circuits.parse(HEADER + "x = a0/6 + 3/4*a1\nc0 = x * b0\nc1 = 5/9*a1 * b1\n")
        self.assertEqual(circuits.denominators(program), {6, 4, 9})
        self.assertEqual(set().union(*map(circuits.prime_factors, circuits.denominators(program))), {2, 3})


if __name__ == "__main__":
    unittest.main()
