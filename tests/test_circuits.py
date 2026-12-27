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
DYADIC = model("MOD000004", "dyadic-straight-line-programs", division_free=True)
AFFINE = model("MOD000005", "affine-factor-dyadic-programs", division_free=True)
UNIT_AFFINE = model("MOD000006", "unit-sphere-affine-factor-dyadic-programs", division_free=True)
UNIT_QUADRATIC = model("MOD000007", "unit-sphere-quadratic-dyadic-programs", division_free=True)
DIVISIONS = model("MOD000008", "dyadic-straight-line-programs-with-divisions", division_free=False)
NONSCALAR = model("MOD000013", "nonscalar-programs-with-divisions", division_free=False,
                  operations=["add", "subtract", "multiply", "divide", "scalar-multiply", "negate"])
BILINEAR = model("MOD000001", "bilinear-algorithms")
OPERATIONS = model("MOD000009", "straight-line-programs", operations=["add", "subtract", "multiply", "scalar-multiply", "negate"])
SIGNS = model("MOD000011", "straight-line-programs-counted-signs", operations=OPERATIONS["operations"])
PRODUCTS = model("MEAS000003", "products")
ADDITIONS = model("MEAS000004", "additions")
TOTAL = model("MEAS000006", "total-operations")
# version 2 of total operations is defined under dyadic programs with divisions as well
TOTAL_V2 = dict(TOTAL, version=2)
WITH_DIVISIONS = model("MEAS000007", "total-operations-with-divisions")
NONSCALAR_OPERATIONS = model("MEAS000008", "nonscalar-operations")
# version 2 of nonscalar operations counts a reciprocal as one division
NONSCALAR_OPERATIONS_V2 = dict(NONSCALAR_OPERATIONS, version=2)
RANK = model("MEAS000001", "tensor-rank")

# the quaternion inverse q -> conj(q) / N(q), with a quotient for each coordinate
QUATERNION_INVERSE = """\
input a0 a1 a2 a3
output c0 c1 c2 c3
p0 = a0 * a0
p1 = a1 * a1
p2 = a2 * a2
p3 = a3 * a3
u = p0 + p1
v = p2 + p3
n = u + v
c0 = a0 / n
r1 = a1 / n
r2 = a2 / n
r3 = a3 / n
c1 = -r1
c2 = -r2
c3 = -r3
"""
# the same inverse with one reciprocal and four products
RECIPROCAL_INVERSE = QUATERNION_INVERSE.replace("c0 = a0 / n\nr1 = a1 / n\nr2 = a2 / n\nr3 = a3 / n\n", """\
i = 1 / n
c0 = a0 * i
r1 = a1 * i
r2 = a2 * i
r3 = a3 * i
""")
NORM = "a0^2 + a1^2 + a2^2 + a3^2"
# the diagonal of the rotation matrix of a quaternion, on every input and, using the constant 1, on the unit sphere
DIAGONAL = """\
input a0 a1 a2 a3
output r00 r11 r22
A = a0 * a0
B = a1 * a1
C = a2 * a2
D = a3 * a3
s = A + B
t = C + D
u = A - B
w = C - D
r00 = s - t
r11 = u + w
r22 = u - w
"""
UNIT_DIAGONAL = """\
input a0 a1 a2 a3
constant one = 1
output r00 r11 r22
A = a0 * a0
B = a1 * a1
C = a2 * a2
D = a3 * a3
c = 2*A - one
r00 = c + 2*B
r11 = c + 2*C
r22 = c + 2*D
"""
# complex multiplication with two fused multiply-adds
FUSED = HEADER + """\
m = -a1 * b1
c0 = fma(a0, b0, m)
r = a1 * b0
c1 = fma(a0, b1, r)
"""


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
        # new circuits are added over time, so the six original ones give only a lower bound
        self.assertGreaterEqual(len(files), 6)
        for file in files:
            with self.subTest(file=file.name):
                program = circuits.parse(file.read_text(encoding="utf-8"))
                self.assertEqual(circuits.evaluate(program), pentarnion_product())

    def test_denominators(self):
        program = circuits.parse(HEADER + "x = a0/6 + 3/4*a1\nc0 = x * b0\nc1 = 5/9*a1 * b1\n")
        self.assertEqual(circuits.denominators(program), {6, 4, 9})
        self.assertEqual(set().union(*map(circuits.prime_factors, circuits.denominators(program))), {2, 3})
        program = circuits.parse("input x\nconstant third = 1/3\noutput y\ny = x + third\n")
        self.assertEqual(circuits.denominators(program), {3})


class Extensions(unittest.TestCase):
    """Constants, quotients, reciprocals, and fused multiply-adds."""

    def test_constants(self):
        program = circuits.parse("input x y\nconstant one = 1\nconstant half = 1/2\noutput z one\n"
                                 "z = x - one/2 + 3*half\n")
        self.assertEqual(program.constants, {"one": 1, "half": Fraction(1, 2)})
        self.assertEqual(program.constant_lines, {"one": 2, "half": 3})
        self.assertEqual(program.lines[0].terms, ((1, "x"), (Fraction(-1, 2), "one"), (3, "half")))
        self.assertEqual(circuits.evaluate(program), [{(0,): 1, (): 1}, {(): 1}])

    def test_operations(self):
        program = circuits.parse("input x y\noutput q r f\nq = x / y\nr = 1 / x\nf = fma(x, y, q)\n")
        q, r, f = program.lines
        self.assertEqual((q.kind, q.args, q.operands()), ("quotient", ("x", "y"), ["x", "y"]))
        self.assertEqual((r.kind, r.args, r.divides), ("reciprocal", ("x",), True))
        self.assertEqual((f.kind, f.args, f.is_product, f.is_copy), ("fma", ("x", "y", "q"), False, False))
        self.assertTrue(circuits.divides(program))
        self.assertEqual(circuits.fused_lines(program), [f])

    def test_errors_name_the_line(self):
        for text, line, message in [
            ("constant c = 1\ninput x\noutput x\n", 1, "follow the input lines"),
            ("input x\noutput x\nconstant c = 1\n", 3, "before the output line"),
            ("input x\nconstant c = 1\ninput y\noutput x\n", 3, "input lines come before the constant lines"),
            ("input x\nconstant c = 0\noutput x\n", 2, "a constant cannot be zero"),
            ("input x\nconstant c = -1\noutput x\n", 2, "a constant is positive"),
            ("input x\nconstant c = 2/4\noutput x\n", 2, "lowest terms"),
            ("input x\nconstant c = 1/1\noutput x\n", 2, "lowest terms"),
            ("input x\nconstant c = 3 + 1\noutput x\n", 2, "a constant line reads"),
            ("input x\nconstant c\noutput x\n", 2, "a constant line reads"),
            ("input x\nconstant a = 2\nconstant b = 2\noutput x\n", 3, "the constant a on line 2 already has the value 2"),
            ("input x\nconstant x = 2\noutput x\n", 2, "x is already defined on line 1"),
            ("input x\nconstant fma = 2\noutput x\n", 2, "reserved word"),
            ("input constant\noutput constant\n", 1, "reserved word"),
            ("input x\nconstant two = 2\noutput z\nz = two * x\n", 4, "write the product as the term 2*x"),
            ("input x\nconstant two = 2\noutput z\nz = -x * two\n", 4, "write the product as the term -2*x"),
            ("input x\nconstant two = 2\noutput z\nz = x / two\n", 4, "write the quotient as the term x/2"),
            ("input x\nconstant two = 2\noutput z\nz = two / x\n", 4, "write the reciprocal 1 / x and scale it"),
            ("input x\nconstant one = 1\noutput z\nz = one / x\n", 4, "write the reciprocal 1 / x"),
            ("input x\nconstant two = 2\noutput z\nz = 1 / two\n", 4, "declare its value on a constant line"),
            ("input x\nconstant two = 2\noutput z\nz = 3*two\n", 4, "constants alone"),
            ("input x\nconstant two = 2\nconstant one = 1\noutput z\nz = two * one\n", 5, "constants alone"),
            ("input x\nconstant half = 1/2\noutput z\nz = fma(half, x, x)\n", 4, "multiplies two values that depend"),
            ("input x y\noutput z\nz = 2 / y\n", 3, "a reciprocal is written 1 / y"),
            ("input x y\noutput z\nz = 1 / y + x\n", 3, "a reciprocal stands alone"),
            ("input x y\noutput z\nz = -x / y\n", 3, "a quotient stands alone"),
            ("input x y\noutput z\nz = x / y + x\n", 3, "a quotient stands alone on its line, as x / y"),
            ("input x y\noutput z\nz = x * y / x\n", 3, "a quotient stands alone"),
            ("input x y\noutput z\nz = x / w\n", 3, "w is used before it is defined"),
            ("input x y\noutput z\nz = fma(x, y)\n", 3, "fma(x, y, w) with three names"),
            ("input x y\noutput z\nz = fma(x, 2, y)\n", 3, "fma(x, y, w) with three names"),
            ("input x y\noutput z\nz = fma(x, y, -y)\n", 3, "fma(x, y, w) with three names"),
            ("input x y\noutput z\nz = fma(x, y, y) + x\n", 3, "fma(x, y, w) with three names"),
            ("input x y\noutput z\nz = fma(x, y, w)\n", 3, "w is used before it is defined"),
            ("input x y\noutput z\nz = (x + y)\n", 3, "parentheses and commas appear only in fma(x, y, w)"),
            ("input x y\noutput z\nz = x, y\n", 3, "parentheses and commas"),
            ("input x y\noutput z\nfma = x + y\nz = fma\n", 3, "reserved word"),
            ("input x y\noutput z\nz = x + fma\n", 3, "fma is a reserved word"),
        ]:
            with self.subTest(text=text):
                with self.assertRaisesRegex(circuits.CircuitError, re.escape(message)) as caught:
                    circuits.parse(text)
                self.assertEqual(caught.exception.line, line)

    def test_analysis(self):
        a = circuits.analyze(circuits.parse(QUATERNION_INVERSE))
        self.assertEqual((a.products, a.additions, a.quotients, a.reciprocals, a.divisions, a.negations),
                         (4, 3, 4, 0, 4, 3))
        self.assertEqual((a.depths["n"], a.depths["c0"], a.depth), (3, 4, 5))
        self.assertIsNone(a.degrees["c0"])
        self.assertFalse(a.separated or a.bilinear)
        a = circuits.analyze(circuits.parse(RECIPROCAL_INVERSE))
        self.assertEqual((a.products, a.quotients, a.reciprocals), (8, 0, 1))
        # a fused multiply-add is one product and one addition in one step
        a = circuits.analyze(circuits.parse(FUSED))
        self.assertEqual((a.products, a.additions, a.fused, a.depths["c0"], a.degrees["c0"]), (4, 2, 2, 2, 2))
        a = circuits.analyze(circuits.parse(UNIT_DIAGONAL))
        self.assertEqual((a.depths["one"], a.degrees["one"], a.degrees["c"], a.uses["one"]), (0, 0, 2, 1))

    def test_fused_tag(self):
        program = circuits.parse(FUSED)
        circuits.check_fused_tag(program, True)
        with self.assertRaisesRegex(circuits.CircuitError, "line 5: fused_multiply_add is false, and this line"):
            circuits.check_fused_tag(program, False)
        program = circuits.parse(KARATSUBA)
        circuits.check_fused_tag(program, False)
        with self.assertRaisesRegex(circuits.CircuitError, "fused_multiply_add is true, and the program has no fma"):
            circuits.check_fused_tag(program, True)


class RationalEvaluation(unittest.TestCase):
    def test_inverse(self):
        n = {(0, 0): 1, (1, 1): 1, (2, 2): 1, (3, 3): 1}
        expected = [({(0,): 1}, n), ({(1,): -1}, n), ({(2,): -1}, n), ({(3,): -1}, n)]
        self.assertEqual(circuits.evaluate_rational(circuits.parse(QUATERNION_INVERSE)), expected)
        self.assertEqual(circuits.evaluate_rational(circuits.parse(RECIPROCAL_INVERSE)), expected)
        with self.assertRaisesRegex(circuits.CircuitError, "the program divides"):
            circuits.evaluate(circuits.parse(QUATERNION_INVERSE))

    def test_cancellation(self):
        # (x / (x y)) y = 1 and 1 / (1 / (x + y)) = x + y are polynomials again
        program = circuits.parse("input x y\noutput z w\nn = x * y\nm = x / n\nz = m * y\ns = x + y\ni = 1 / s\n"
                                 "w = 1 / i\n")
        self.assertEqual(circuits.evaluate_rational(program),
                         [({(): 1}, circuits.ONE), ({(0,): 1, (1,): 1}, circuits.ONE)])
        # x / (x + y) + y / (x + y) = 1 over a common denominator
        program = circuits.parse("input x y\noutput z\ns = x + y\np = x / s\nq = y / s\nz = p + q\n")
        self.assertEqual(circuits.evaluate_rational(program), [({(): 1}, circuits.ONE)])

    def test_division_by_zero(self):
        program = circuits.parse("input x y\noutput z\nc = x\nd = x - c\nz = y / d\n")
        with self.assertRaisesRegex(circuits.CircuitError, "line 5: the divisor d is zero as a rational function"):
            circuits.rational_values(program)

    def test_disagreements(self):
        left = circuits.evaluate_rational(circuits.parse(QUATERNION_INVERSE))
        right = circuits.evaluate_rational(circuits.parse(RECIPROCAL_INVERSE))
        self.assertEqual(circuits.disagreements(left, right), [])
        wrong = circuits.parse(QUATERNION_INVERSE.replace("c2 = -r2", "c2 = r2"))
        self.assertEqual(circuits.disagreements(left, circuits.evaluate_rational(wrong), labels=wrong.outputs), ["c2"])
        # modulo 2 the sign does not matter
        self.assertEqual(circuits.disagreements(left, circuits.evaluate_rational(wrong), modulus=2), [])

    def test_input_domain(self):
        unit = circuits.parse(UNIT_DIAGONAL)
        general = circuits.evaluate_rational(circuits.parse(DIAGONAL))
        sphere = circuits.record_polynomials(unit, [f"{NORM} = 1"], "equation")
        self.assertEqual(sphere, [circuits.unit_sphere(unit)])
        self.assertTrue(circuits.is_unit_sphere(unit, sphere))
        self.assertTrue(circuits.is_unit_sphere(unit, circuits.record_polynomials(unit, [f"2 = 2*({NORM})"], "equation")))
        self.assertFalse(circuits.is_unit_sphere(unit, circuits.record_polynomials(unit, [f"{NORM} = 2"], "equation")))
        outputs = circuits.evaluate_rational(unit)
        self.assertEqual(circuits.disagreements(outputs, general, domain=sphere, labels=unit.outputs), [])
        self.assertEqual(circuits.disagreements(outputs, general, labels=unit.outputs), ["r00", "r11", "r22"])
        self.assertEqual(circuits.disagreements(outputs, general, modulus=7, domain=sphere), [])

    def test_groebner(self):
        # the ideal of x y = 1 and x = y contains x^2 - 1, which neither generator divides
        program = circuits.parse("input x y\noutput x\n")
        domain = circuits.record_polynomials(program, ["x*y = 1", "x = y"], "equation")
        basis = circuits.groebner(domain)
        self.assertEqual(circuits._reduce_by({(0, 0): 1, (): -1}, basis, circuits._Budget(1000)), {})
        self.assertNotEqual(circuits._reduce_by({(0,): 1, (): -1}, basis, circuits._Budget(1000)), {})
        square = [({(0, 0): Fraction(1)}, circuits.ONE)]
        self.assertEqual(circuits.disagreements(square, [(dict(circuits.ONE), circuits.ONE)], domain=domain), [])

    def test_record_polynomials(self):
        program = circuits.parse("input a0 a1\noutput a0\n")
        self.assertEqual(circuits.polynomial("(a0 - a1)^2/2 + 3", ["a0", "a1"]),
                         {(0, 0): Fraction(1, 2), (0, 1): -1, (1, 1): Fraction(1, 2), (): 3})
        for texts, kind, message in [
            (["a0 + b0"], "polynomial", "polynomial 1: b0 is not an input"),
            (["a0 % 2"], "polynomial", "unexpected character '%'"),
            (["a0^65"], "polynomial", "an exponent above 64"),
            (["a0^a1"], "polynomial", "expected an integer exponent"),
            (["a0/a1"], "polynomial", "a positive integer after /"),
            (["a0/0"], "polynomial", "a division by zero"),
            (["(a0 + 1"], "polynomial", "expected )"),
            (["a0 a1"], "polynomial", "unexpected 'a1'"),
            (["a0 - a0 + 2"], "polynomial", "polynomial 1 is constant"),
            (["a0 = a0"], "equation", "equation 1 is constant"),
            (["a0 = 1 = a1"], "equation", "exactly one ="),
            (["a0"] * 17, "polynomial", "more than 16 polynomials"),
        ]:
            with self.subTest(texts=texts[0]):
                with self.assertRaisesRegex(circuits.CircuitError, re.escape(message)):
                    circuits.record_polynomials(program, texts, kind)

    def test_nonvanishing_hypotheses(self):
        program = circuits.parse(QUATERNION_INVERSE)
        values = circuits.rational_values(program)
        norm = circuits.record_polynomials(program, [NORM], "polynomial")
        circuits.check_divisors(program, values, norm)
        reciprocal = circuits.parse(RECIPROCAL_INVERSE)
        circuits.check_divisors(reciprocal, circuits.rational_values(reciprocal), norm)
        with self.assertRaisesRegex(circuits.CircuitError, "line 10: the nonvanishing hypothesis does not make the "
                                                           "divisor n invertible"):
            circuits.check_divisors(program, values, circuits.record_polynomials(program, ["a0"], "polynomial"))
        extra = circuits.record_polynomials(program, [NORM, "a1"], "polynomial")
        with self.assertRaisesRegex(circuits.CircuitError, "nonvanishing polynomial 2 divides no divisor"):
            circuits.check_divisors(program, values, extra)
        # dividing by n^2 needs n twice, and dividing by x y needs both factors
        program = circuits.parse("input x y\noutput z\nn = x + y\nm = n * n\np = x * y\nq = m / p\nz = 1 / q\n")
        values = circuits.rational_values(program)
        circuits.check_divisors(program, values, circuits.record_polynomials(program, ["x", "y", "x + y"], "polynomial"))
        with self.assertRaisesRegex(circuits.CircuitError, "line 7: the nonvanishing hypothesis does not make the "
                                                           "divisor q"):
            circuits.check_divisors(program, values, circuits.record_polynomials(program, ["x", "y"], "polynomial"))
        # the constant factor of a divisor must also be invertible, so its primes are returned
        program = circuits.parse(QUATERNION_INVERSE.replace("n = u + v\n", "w = u + v\nn = 6*w\n"))
        self.assertEqual(circuits.check_divisors(program, circuits.rational_values(program), norm), {2, 3})
        self.assertEqual(circuits.check_divisors(reciprocal, circuits.rational_values(reciprocal), norm), set())
        # a divisor in the ideal of the domain vanishes wherever the circuit must be correct
        program = circuits.parse("input x y\noutput z\nd = x - y\nz = 1 / d\n")
        values = circuits.rational_values(program)
        hypothesis = circuits.record_polynomials(program, ["x - y"], "polynomial")
        circuits.check_divisors(program, values, hypothesis)
        with self.assertRaisesRegex(circuits.CircuitError, "line 4: the divisor d vanishes on the whole input domain"):
            circuits.check_divisors(program, values, hypothesis, circuits.record_polynomials(program, ["x = y"],
                                                                                             "equation"))


class ExtendedCosts(unittest.TestCase):
    def cost(self, text, model, measure, domain=(), resolve=None):
        program = circuits.parse(text)
        return circuits.cost(program, circuits.analyze(program), model, measure, resolve, domain)

    def sphere(self, text):
        return circuits.record_polynomials(circuits.parse(text), [f"{NORM} = 1"], "equation")

    def test_unit_sphere_models(self):
        sphere = self.sphere(UNIT_DIAGONAL)
        for rules in (UNIT_AFFINE, UNIT_QUADRATIC):
            with self.subTest(model=rules["id"]):
                self.assertEqual(self.cost(UNIT_DIAGONAL, rules, PRODUCTS, sphere), 4)
                self.assertEqual(self.cost(UNIT_DIAGONAL, rules, ADDITIONS, sphere), 4)
                self.assertEqual(self.cost(UNIT_DIAGONAL, rules, TOTAL, sphere), 8)
                pair = model("MEAS000005", "pair", components={"p": {"measure": "products"}, "a": {"measure": "additions"}})
                self.assertEqual(self.cost(UNIT_DIAGONAL, rules, pair, sphere,
                                           {"products": PRODUCTS, "additions": ADDITIONS}.get), {"p": 4, "a": 4})
                # a circuit correct on every input is correct on the sphere as well
                self.assertEqual(self.cost(DIAGONAL, rules, TOTAL), 11)
                with self.assertRaisesRegex(circuits.CircuitError, "line 2: .* supplies the constant 1 alone"):
                    self.cost(UNIT_DIAGONAL.replace("one = 1", "one = 2"), rules, TOTAL, sphere)
                other = circuits.record_polynomials(circuits.parse(UNIT_DIAGONAL), [f"{NORM} = 2"], "equation")
                with self.assertRaisesRegex(circuits.CircuitError, "squared norm 1, and the input domain is another"):
                    self.cost(UNIT_DIAGONAL, rules, TOTAL, other)
        # the other models supply no constants and require correctness on every input
        with self.assertRaisesRegex(circuits.CircuitError, "line 2: MOD000004 supplies no constants"):
            self.cost(UNIT_DIAGONAL, DYADIC, TOTAL, sphere)
        with self.assertRaisesRegex(circuits.CircuitError, "MOD000004 requires correctness on every input"):
            self.cost(DIAGONAL, DYADIC, TOTAL, self.sphere(DIAGONAL))
        # MOD000006 needs affine factors, and MOD000007 needs every wire, read as a polynomial, of degree at most two
        cubic = "input a0 a1 a2 a3\noutput r\nA = a0 * a0\nB = A * a1\nC = a1 * a1\nr = B - C\n"
        with self.assertRaisesRegex(circuits.CircuitError, "line 4: the factor A is not affine"):
            self.cost(cubic, UNIT_AFFINE, PRODUCTS)
        with self.assertRaisesRegex(circuits.CircuitError, "line 4: B has degree 3, above two"):
            self.cost(cubic, UNIT_QUADRATIC, PRODUCTS)
        # W is written as a product of degree three, but Z cancels to 0, so that W has no degree above two
        cancels = "input a0 a1 a2 a3\noutput r\nA = a0 * a0\nB = a0 * a0\nZ = A - B\nW = Z * a1\nr = W + A\n"
        self.assertEqual(self.cost(cancels, UNIT_QUADRATIC, PRODUCTS), 3)

    def test_divisions(self):
        self.assertEqual(self.cost(QUATERNION_INVERSE, DIVISIONS, WITH_DIVISIONS), 11)
        self.assertEqual(self.cost(QUATERNION_INVERSE, DIVISIONS, PRODUCTS), 4)
        self.assertEqual(self.cost(RECIPROCAL_INVERSE, DIVISIONS, WITH_DIVISIONS), 12)
        with self.assertRaisesRegex(circuits.CircuitError, "line 10: MOD000004 allows no division"):
            self.cost(QUATERNION_INVERSE, DYADIC, TOTAL)
        with self.assertRaisesRegex(circuits.CircuitError, "line 10: MOD000009 allows no division"):
            self.cost(QUATERNION_INVERSE, dict(OPERATIONS, division_free=True), TOTAL)
        with self.assertRaisesRegex(circuits.CircuitError, "no rule evaluates MEAS000006 v1 under MOD000008"):
            self.cost(QUATERNION_INVERSE, DIVISIONS, TOTAL)
        with self.assertRaisesRegex(circuits.CircuitError, "no rule evaluates MEAS000007 v1 under MOD000004"):
            self.cost(KARATSUBA, DYADIC, WITH_DIVISIONS)
        with self.assertRaisesRegex(circuits.CircuitError, "line 2: MOD000008 supplies no constants"):
            self.cost("input x\nconstant one = 1\noutput y\ny = x + one\n", DIVISIONS, WITH_DIVISIONS)
        with self.assertRaisesRegex(circuits.CircuitError, "the weight 3"):
            self.cost(QUATERNION_INVERSE.replace("n = u + v", "n = u + 3*v"), DIVISIONS, WITH_DIVISIONS)

    def test_total_operations_v2(self):
        # under dyadic programs with divisions, version 2 of total operations equals total operations with divisions
        for text, value in ((QUATERNION_INVERSE, 11), (RECIPROCAL_INVERSE, 12), (FUSED, 7), (KARATSUBA, 8)):
            with self.subTest(value=value):
                self.assertEqual(self.cost(text, DIVISIONS, TOTAL_V2), value)
                self.assertEqual(self.cost(text, DIVISIONS, WITH_DIVISIONS), value)
        # under the other models it agrees with version 1
        scaled = HEADER + "x = 2*a0 - a1\nc0 = x * b0\nm = a1 * b1\nc1 = -m\n"
        for text, rules in ((KARATSUBA, SEPARATED), (KARATSUBA, OPERATIONS), (scaled, OPERATIONS), (scaled, SIGNS),
                            (scaled, DYADIC), (FUSED, DYADIC)):
            with self.subTest(model=rules["id"]):
                self.assertEqual(self.cost(text, rules, TOTAL_V2), self.cost(text, rules, TOTAL))
        with self.assertRaisesRegex(circuits.CircuitError, "line 10: MOD000004 allows no division"):
            self.cost(QUATERNION_INVERSE, DYADIC, TOTAL_V2)
        with self.assertRaisesRegex(circuits.CircuitError, "no rule evaluates MEAS000006 v2 under MOD000013"):
            self.cost(QUATERNION_INVERSE, NONSCALAR, TOTAL_V2)

    def test_nonscalar(self):
        self.assertEqual(self.cost(QUATERNION_INVERSE, NONSCALAR, NONSCALAR_OPERATIONS), 8)
        self.assertEqual(self.cost(FUSED, NONSCALAR, NONSCALAR_OPERATIONS), 4)
        # constants and scalings are free
        self.assertEqual(self.cost("input x y\nconstant c = 3/2\noutput z\ns = 5*x + c\nz = s / y\n", NONSCALAR,
                                   NONSCALAR_OPERATIONS), 1)
        with self.assertRaisesRegex(circuits.CircuitError, "line 10: MEAS000008 v1 does not state whether a "
                                                           "reciprocal 1 / x counts"):
            self.cost(RECIPROCAL_INVERSE, NONSCALAR, NONSCALAR_OPERATIONS)
        # version 2 counts the reciprocal as one division, besides the eight products
        self.assertEqual(self.cost(RECIPROCAL_INVERSE, NONSCALAR, NONSCALAR_OPERATIONS_V2), 9)
        self.assertEqual(self.cost("input x\noutput z\nz = 1 / x\n", NONSCALAR, NONSCALAR_OPERATIONS_V2), 1)
        for text in (QUATERNION_INVERSE, FUSED):
            self.assertEqual(self.cost(text, NONSCALAR, NONSCALAR_OPERATIONS_V2),
                             self.cost(text, NONSCALAR, NONSCALAR_OPERATIONS))
        # the model itself permits a reciprocal, as a division of the constant 1
        program = circuits.parse(RECIPROCAL_INVERSE)
        circuits.conforms(program, circuits.analyze(program), NONSCALAR)

    def test_fused_multiply_add(self):
        # a fused multiply-add is a product followed by the gate that adds its third argument
        self.assertEqual(self.cost(FUSED, DYADIC, PRODUCTS), 4)
        self.assertEqual(self.cost(FUSED, DYADIC, ADDITIONS), 3)
        self.assertEqual(self.cost(FUSED, DIVISIONS, WITH_DIVISIONS), 7)
        self.assertEqual(self.cost(FUSED, OPERATIONS, TOTAL), 6)
        self.assertEqual(self.cost(FUSED, SIGNS, TOTAL), 7)
        weighted = model("MEAS000099", "weighted", aggregation_rule="weighted-sum",
                         costs={"add": 1, "multiply": 1, "negate": 1, "fma": 1})
        self.assertEqual(self.cost(FUSED, OPERATIONS, weighted), 7)
        # a model that lists fma counts it as one operation
        self.assertEqual(self.cost(FUSED, dict(OPERATIONS, operations=["multiply", "negate", "fma"]), weighted), 5)
        cubic = HEADER + "s = a0 * b0\nc0 = fma(s, b1, a1)\nc1 = a1 * b1\n"
        with self.assertRaisesRegex(circuits.CircuitError, "line 5: the factor s is not affine"):
            self.cost(cubic, AFFINE, PRODUCTS)
        with self.assertRaisesRegex(circuits.CircuitError, "line 5: the product of s and b1 has degree above two"):
            self.cost(cubic, UNIT_QUADRATIC, PRODUCTS)
        with self.assertRaisesRegex(circuits.CircuitError, "separated circuit"):
            self.cost(FUSED, SEPARATED, PRODUCTS)


if __name__ == "__main__":
    unittest.main()


# the type-II discrete cosine transform of length 4, whose constants cos(pi/8), cos(3 pi/8), and cos(pi/4) all lie
# in the field of cos(pi/8)
COSINES = """\
input x0 x1 x2 x3
constant c1 = root(8*c1^4 - 8*c1^2 + 1, 0.92387953251128676)
constant c3 = root(c3 - 4*c1^3 + 3*c1, 0.38268343236508977)
constant r = root(r - 2*c1^2 + 1, 0.70710678118654752)
output X0 X1 X2 X3
X0 = x0 + x1 + x2 + x3
a = c1 * x0
b = c3 * x1
c = c3 * x2
d = c1 * x3
X1 = a + b - c - d
e = x0 - x1 - x2 + x3
X2 = r * e
f = c3 * x0
g = c1 * x1
h = c1 * x2
i = c3 * x3
X3 = f - g + h - i
"""


class AlgebraicConstants(unittest.TestCase):
    """Constants that are real roots of polynomials with rational coefficients."""

    def test_parse(self):
        program = circuits.parse(COSINES)
        self.assertEqual(list(program.algebraic), ["c1", "c3", "r"])
        c1, c3, r = program.algebraic.values()
        self.assertEqual(program.constants["c1"], c1)
        self.assertEqual(str(c1), "root(8*c1^4 - 8*c1^2 + 1, 0.92387953251128676)")
        self.assertEqual(c1.coefficients, (1, 0, -8, 0, 8))
        self.assertEqual(c3.value, {(c1.index,) * 3: 4, (c1.index,): -3})
        self.assertEqual(program.constant_lines, {"c1": 2, "c3": 3, "r": 4})
        self.assertEqual(program.rational_constants(), {})
        self.assertEqual([line.kind for line in program.lines[:2]], ["combination", "scaling"])
        lower, upper = c1.bounds(Fraction(1, 10 ** 30))
        self.assertTrue(lower < Fraction("0.923879532511286756128183189397") < upper)
        lower, upper = r.bounds(Fraction(1, 10 ** 30))
        self.assertTrue(lower ** 2 * 2 < 1 + Fraction(1, 10 ** 29) and upper ** 2 * 2 > 1 - Fraction(1, 10 ** 29))
        # the same constant under another name has the same variable, and another root of the same polynomial not
        other = circuits.parse("input x\nconstant u = root(8*u^4 - 8*u^2 + 1, 0.9238795)\n"
                               "constant v = root(8*v^4 - 8*v^2 + 1, 0.3826834)\noutput x\n")
        self.assertEqual(other.algebraic["u"].index, c1.index)
        self.assertNotEqual(other.algebraic["v"].index, c1.index)

    def test_costs(self):
        program = circuits.parse(COSINES)
        analysis = circuits.analyze(program)
        self.assertEqual((analysis.products, analysis.scalar_multiplications), (0, 9))
        self.assertEqual((analysis.additions, analysis.subtractions, analysis.negations), (6, 6, 0))
        self.assertEqual(analysis.depth, 4)
        self.assertEqual(circuits.cost(program, analysis, OPERATIONS, TOTAL), 21)
        self.assertEqual(circuits.cost(program, analysis, NONSCALAR, NONSCALAR_OPERATIONS), 0)
        negated = circuits.parse("input x\nconstant r = root(2*r^2 - 1, 0.7071)\noutput y\ny = -r * x\n")
        analysis = circuits.analyze(negated)
        self.assertEqual((analysis.scalar_multiplications, analysis.negations), (1, 0))
        for rules in (DYADIC, UNIT_AFFINE):
            with self.subTest(model=rules["id"]):
                with self.assertRaisesRegex(circuits.CircuitError, "line 2: MOD00000[46] supplies"):
                    circuits.cost(negated, analysis, rules, TOTAL)

    def test_evaluation(self):
        program = circuits.parse(COSINES)
        c1, c3, r = (constant.index for constant in program.algebraic.values())
        outputs = circuits.evaluate(program)
        # the normal form writes cos(3 pi/8) as 4 c1^3 - 3 c1 and reduces powers of c1 below 4
        self.assertEqual(outputs[1], {(0, c1): 1, (1, c1, c1, c1): 4, (1, c1): -3, (2, c1, c1, c1): -4, (2, c1): 3,
                                      (3, c1): -1})
        self.assertEqual(circuits.constant_normal_form({(c1,) * 4: Fraction(8), (c3,): Fraction(1)}),
                         {(c1, c1): 8, (): -1, (c1, c1, c1): 4, (c1,): -3})
        # cos(pi/4) = 2 cos(pi/8)^2 - 1 and cos(3 pi/8) = 4 cos(pi/8)^3 - 3 cos(pi/8) reduce to the same outputs
        squares = COSINES.replace("X2 = r * e", "u = c1 * e\nw = c1 * u\nX2 = 2*w - e")
        cubes = COSINES.replace("f = c3 * x0", "f1 = c1 * x0\nf2 = c1 * f1\nf3 = c1 * f2\nf = 4*f3 - 3*f1")
        for text in (squares, cubes):
            other = circuits.parse(text)
            self.assertEqual(circuits.disagreements(circuits.evaluate_rational(other), circuits.evaluate_rational(program)),
                             [])
        wrong = circuits.parse(COSINES.replace("X2 = r * e", "u = c1 * e\nw = c1 * u\nX2 = 2*w + e"))
        self.assertEqual(circuits.disagreements(circuits.evaluate_rational(wrong), circuits.evaluate_rational(program),
                                                labels=wrong.outputs), ["X2"])
        # cos(3 pi/8) declared by itself is another constant, so the outputs differ
        alone = circuits.parse(COSINES.replace("c3 - 4*c1^3 + 3*c1", "8*c3^4 - 8*c3^2 + 1"))
        self.assertEqual(circuits.disagreements(circuits.evaluate_rational(alone), circuits.evaluate_rational(program)),
                         [1, 3])
        self.assertEqual(len(circuits.relations(program)), 3)

    def test_divisions(self):
        text = "input x\nconstant s = root(s^2 - 2, 1.4142)\noutput y\nu = s * x\nv = u - x\ny = 1 / v\n"
        values = circuits.rational_values(circuits.parse(text))
        self.assertTrue(values["y"][1])
        # (s^2 - 2) x is zero at the constant, though not as a polynomial in s
        zero = "input x\nconstant s = root(s^2 - 2, 1.4142)\noutput y\nu = s * x\nw = s * u\nv = w - 2*x\ny = 1 / v\n"
        with self.assertRaisesRegex(circuits.CircuitError, "line 7: the divisor v is zero"):
            circuits.rational_values(circuits.parse(zero))

    def test_errors_name_the_line(self):
        root = "input x\nconstant s = root({}, {})\noutput y\ny = {}\n"
        for (poly, approximation, body), message in [
            (("s^2 - 2", "1.4", "s * x"), None),
            (("s^2 - 2", "-1.4142", "x"), "a constant is positive"),
            (("s^2 - 2", "1.4e0", "x"), "the approximation is a decimal number"),
            (("s^2 - 2", "01.4", "x"), "the approximation is a decimal number"),
            (("s^2 - 2", "1.4142, 1", "x"), "the polynomial of s"),
            (("s - 2", "2.0", "x"), "degree 1 is rational"),
            (("s^2 - 4", "2.000", "x"), "near 2.000 is rational"),
            (("s^2 + 2", "1.4142", "x"), "0 real roots"),
            (("s^4 - 5*s^2 + 6", "2", "x"), "2 real roots"),
            (("s^2 - 2*t", "1.4142", "x"), "t is not an earlier algebraic constant"),
            (("2", "1.4142", "x"), "does not depend on s"),
            (("s^2 - 2", "1.4142", "x * s"), "write the constant first, as s \\* x"),
            (("s^2 - 2", "1.4142", "2*s * x"), "takes a sign alone"),
            (("s^2 - 2", "1.4142", "x / s"), "declare its reciprocal"),
            (("s^2 - 2", "1.4142", "s / x"), "the dividend s is a constant"),
            (("s^2 - 2", "1.4142", "fma(s, x, x)"), "multiplies two values that depend"),
        ]:
            with self.subTest(poly=poly, approximation=approximation, body=body):
                text = root.format(poly, approximation, body)
                if message is None:
                    circuits.parse(text)
                    continue
                with self.assertRaisesRegex(circuits.CircuitError, f"line [24]: .*{message}"):
                    circuits.parse(text)
        for text, line, message in [
            ("input x\nconstant s = root(s^2 - 2, 1.4142)\nconstant t = root(t^2 - 2*s, 1.68)\noutput x\n", 3,
             "reads a\\*t \\+ q"),
            ("input x\nconstant s = root(s^2 - 2, 1.4142)\nconstant t = root(t - s^2, 2.0)\noutput x\n", 3,
             "rational value"),
            ("input x\nconstant s = root(s^2 - 2, 1.4142)\nconstant t = root(t - s, 1.6)\noutput x\n", 3,
             "farther than one unit"),
            ("input x\nconstant s = root(s^2 - 2, 1.4142)\nconstant t = root(t^2 - 2, 1.414)\noutput x\n", 3,
             "the constant s on line 2 already has the value"),
            ("input x\nconstant s = root(s^2 - 2, 1.4142)\nconstant t = root(t + s, 1.4142)\noutput x\n", 3,
             "farther than one unit"),
            ("input x\nconstant s = root(s^2 - 2, 1.4142)\noutput y\ny = s * s\n", 4, "constants alone"),
            ("input x\nconstant s = root(s^2-2, 1.4142\noutput x\n", 2, "an algebraic constant reads"),
        ]:
            with self.subTest(text=text):
                with self.assertRaisesRegex(circuits.CircuitError, f"line {line}: .*{message}"):
                    circuits.parse(text)


# the Reed-Solomon syndromes S_0 and S_1 of a word of length 3 over the field with 8 elements, at the roots x and x^2
SYNDROMES = """\
input r0 r1 r2
field GF(2)[x]/(x^3 + x + 1)
constant a = gf(x)
constant b = gf(x^2)
constant c = gf(x^2 + x)
output s0 s1
u = a * r1
v = b * r2
s0 = r0 + u + v
w = b * r1
z = c * r2
s1 = r0 + w + z
"""


class FieldConstants(unittest.TestCase):
    """Circuits over a fixed finite field GF(p)[x]/(g) and their constants."""

    def test_parse(self):
        program = circuits.parse(SYNDROMES)
        self.assertEqual(str(program.field), "GF(2)[x]/(x^3 + x + 1)")
        self.assertEqual((program.field.characteristic, program.field.modulus, program.field.degree), (2, (1, 1, 0, 1), 3))
        self.assertEqual(list(program.elements), ["a", "b", "c"])
        self.assertEqual(program.elements["b"].coefficients, (0, 0, 1))
        self.assertEqual(str(program.constants["c"]), "gf(x^2 + x)")
        self.assertEqual(program.rational_constants(), {})
        self.assertEqual(program.lines[0].kind, "scaling")

    def test_evaluation(self):
        x = circuits.FIELD_VARIABLE
        outputs = circuits.evaluate(circuits.parse(SYNDROMES))
        # (x^2)^2 = x^4 = x^2 + x, so S_1 = r0 + x^2 r1 + (x^2 + x) r2
        self.assertEqual(outputs[1], {(0,): 1, (1, x, x): 1, (2, x, x): 1, (2, x): 1})
        # computing x^2 r1 as x (x r1) and x^4 r2 as x^2 (x^2 r2) gives the same reduced outputs
        other = SYNDROMES.replace("w = b * r1", "w = a * u").replace("z = c * r2", "z = b * v")
        self.assertEqual(circuits.evaluate(circuits.parse(other)), outputs)
        wrong = circuits.parse(SYNDROMES.replace("z = c * r2", "z = b * r2"))
        self.assertEqual(circuits.disagreements(circuits.evaluate_rational(wrong),
                                                circuits.evaluate_rational(circuits.parse(SYNDROMES)), 2, (),
                                                wrong.outputs), ["s1"])
        # an integer coefficient is reduced modulo the characteristic
        doubled = circuits.parse("input r\nfield GF(2)[x]/(x^2 + x + 1)\nconstant a = gf(x)\noutput y\nu = a * r\n"
                                 "y = 3*u\n")
        self.assertEqual(circuits.evaluate(doubled), [{(0, x): 1}])

    def test_costs(self):
        program = circuits.parse(SYNDROMES)
        analysis = circuits.analyze(program)
        self.assertEqual((analysis.products, analysis.scalar_multiplications, analysis.additions), (0, 4, 4))
        self.assertEqual(circuits.cost(program, analysis, OPERATIONS, TOTAL), 8)
        self.assertEqual(circuits.cost(program, analysis, NONSCALAR, NONSCALAR_OPERATIONS), 0)
        with self.assertRaisesRegex(circuits.CircuitError, "line 3: MOD000004 supplies no constants"):
            circuits.cost(program, analysis, DYADIC, TOTAL)

    def test_field_check(self):
        program = circuits.parse(SYNDROMES)
        eight = {"id": "D000008", "type": "finite-field", "characteristic": 2, "cardinality": 8,
                 "modulus": "x^3 + x + 1"}
        circuits.check_field(program, eight)
        for domain, message in [
            (None, "fixes no finite field"),
            ({"id": "D000001", "type": "field", "characteristic": 0}, "fixes no finite field"),
            (dict(eight, id="D000005", cardinality=4), "fixes D000005, which has 4"),
            (dict(eight, modulus="x^3 + x^2 + 1"), "presented by the modulus x\\^3 \\+ x\\^2 \\+ 1"),
        ]:
            with self.subTest(domain=domain):
                with self.assertRaisesRegex(circuits.CircuitError, message):
                    circuits.check_field(program, domain)
        # a circuit without a field line needs none
        circuits.check_field(circuits.parse(KARATSUBA), None)
        self.assertEqual(circuits.finite_field(3, "x^2 + 1").modulus, (1, 0, 1))

    def test_errors_name_the_line(self):
        head = "input r\nfield GF(2)[x]/(x^2 + x + 1)\n"
        for text, line, message in [
            ("input r\nconstant a = gf(x)\noutput r\n", 2, "declare the field on a field line"),
            ("input r\nfield GF(4)[x]/(x^2 + x + 1)\noutput r\n", 2, "4 is not a prime"),
            ("input r\nfield GF(2)[x]/(x^2 + 1)\noutput r\n", 2, "reducible modulo 2"),
            ("input r\nfield GF(2)[x]/(x + 1)\noutput r\n", 2, "degree at least 2"),
            ("input r\nfield GF(3)[x]/(2*x^2 + 1)\noutput r\n", 2, "monic"),
            ("input r\nfield GF(2)[x]/(x^2 + y)\noutput r\n", 2, "y is not the variable x"),
            ("input r\nfield GF(2) x^2\noutput r\n", 2, "a field line reads"),
            ("field GF(2)[x]/(x^2 + x + 1)\ninput r\noutput r\n", 1, "follows the input lines"),
            (head + "field GF(2)[x]/(x^2 + x + 1)\noutput r\n", 3, "a second field line"),
            (head + "constant a = gf(x^2)\noutput r\n", 3, "reduced, of degree below 2"),
            (head + "constant a = gf(2*x)\noutput r\n", 3, "coefficients from 1 to 1"),
            (head + "constant a = gf(1)\noutput r\n", 3, "lies in the prime field"),
            (head + "constant a = gf(x/2)\noutput r\n", 3, "not an integer"),
            (head + "constant a = gf(x)\nconstant b = gf(x)\noutput r\n", 4, "already has the value"),
            (head + "constant a = gf(x)\noutput y\ny = r * a\n", 5, "write the constant first"),
            (head + "constant a = gf(x)\noutput y\ny = 2*a * r\n", 5, "takes a sign alone"),
            (head + "constant a = gf(x)\noutput y\ny = 1 / r\n", 5, "has no divisions"),
            (head + "constant a = gf(x)\nconstant b = gf(x + 1)\noutput y\ny = a * b\n", 6, "constants alone"),
        ]:
            with self.subTest(text=text):
                with self.assertRaisesRegex(circuits.CircuitError, f"line {line}: .*{message}"):
                    circuits.parse(text)



# the discrete Fourier transform of length 3 for the root ω := exp(-2πi/3) = ζ_3^2 = -1 - ζ_3
FOURIER = """\
input a0 a1 a2
field Q(zeta_3)
constant w = element(z)
constant v = element(-1 - z)
output o0 o1 o2
o0 = a0 + a1 + a2
m1 = v * a1
m2 = w * a2
o1 = a0 + m1 + m2
n1 = w * a1
n2 = v * a2
o2 = a0 + n1 + n2
"""


class CyclotomicConstants(unittest.TestCase):
    """Circuits with constants in a cyclotomic field Q(ζ_N), complex numbers such as roots of unity."""

    def test_evaluation_and_costs(self):
        program = circuits.parse(FOURIER)
        self.assertEqual((str(program.field), program.field.modulus), ("Q(zeta_3)", (1, 1, 1)))
        self.assertEqual(circuits.cyclotomic_polynomial(12), (1, 0, -1, 0, 1))
        z = circuits.ZETA_BASE + 3
        outputs = circuits.evaluate(program)
        self.assertEqual(outputs[1], {(0,): 1, (1,): -1, (1, z): -1, (2, z): 1})
        squares = circuits.parse(FOURIER.replace("m1 = v * a1", "t = w * a1\nm1 = w * t"))
        self.assertEqual(circuits.evaluate(squares), outputs)
        # the same map over Q(ζ_6), where ζ_3 = ζ_6 - 1, agrees in the common field
        six = FOURIER.replace("Q(zeta_3)", "Q(zeta_6)").replace("element(z)", "element(z - 1)").replace(
            "element(-1 - z)", "element(-z)")
        self.assertEqual(circuits.disagreements(circuits.evaluate_rational(circuits.parse(six)),
                                                circuits.evaluate_rational(program)), [])
        conjugate = circuits.parse(FOURIER.replace("m1 = v * a1", "m1 = w * a1").replace("m2 = w * a2", "m2 = v * a2"))
        self.assertEqual(circuits.disagreements(circuits.evaluate_rational(conjugate),
                                                circuits.evaluate_rational(program)), [1])
        analysis = circuits.analyze(program)
        self.assertEqual(circuits.cost(program, analysis, OPERATIONS, TOTAL), 10)
        circuits.check_field(program, None)
        with self.assertRaisesRegex(circuits.CircuitError, "fixes D000001"):
            circuits.check_field(program, {"id": "D000001", "slug": "real-numbers"})

    def test_errors_name_the_line(self):
        head = "input a\nfield Q(zeta_3)\n"
        for text, line, message in [
            ("input a\nfield Q(zeta_2)\noutput a\n", 2, "between 3 and 1000"),
            ("input a\nconstant w = element(z)\noutput a\n", 2, "declare a cyclotomic field"),
            (head + "constant w = element(z^2)\noutput a\n", 3, "of degree below 2"),
            (head + "constant w = element(3/2)\noutput a\n", 3, "rational"),
            (head + "constant w = gf(z)\noutput a\n", 3, "reads constant name = element"),
            (head + "constant r = root(r^2 - 2, 1.41)\noutput a\n", 3, "no algebraic constants"),
            (head + "constant w = element(z)\noutput y\ny = 1 / a\n", 5, "has no divisions"),
        ]:
            with self.subTest(text=text):
                with self.assertRaisesRegex(circuits.CircuitError, f"line {line}: .*{message}"):
                    circuits.parse(text)
