import unittest
from copy import deepcopy

from jsonschema import ValidationError

from tools.catalogue import ROOT, validate, validator
from tools.lint import load
from tools.programs import UnsupportedProgram, check_program, equivalent


def hamilton_square():
    """Independently expand the complete Hamilton product after substituting y = x."""
    pairs = [
        ("aa", "-bb", "-cc", "-dd"),
        ("ab", "ba", "cd", "-dc"),
        ("ac", "-bd", "ca", "db"),
        ("ad", "bc", "-cb", "da"),
    ]
    gates, outputs = [], []

    def gate(op, x, y):
        key = f"g{len(gates)}"
        gates.append(dict(id=key, op=op, args=[x, y]))
        return key

    for terms in pairs:
        value = gate("multiply", *terms[0])
        for term in terms[1:]:
            product = gate("multiply", *term.lstrip("-"))
            value = gate("subtract" if term.startswith("-") else "add", value, product)
        outputs.append(value)
    return dict(inputs=[list("abcd")], gates=gates, outputs=outputs)


class Polynomial(unittest.TestCase):
    def setUp(self):
        self.square = load(ROOT / "maps/quaternion-squaring/square.yml")
        self.mapping = load(ROOT / "maps/quaternion-squaring/map.yml")

    def test_quaternion_identity(self):
        reference = hamilton_square()
        self.assertTrue(equivalent(self.square, reference, equality="formal"))
        for prime in (2, 3, 5):
            self.assertTrue(equivalent(self.square, reference, equality="formal", prime=prime))
        self.square["gates"][4]["op"] = "add"
        self.assertFalse(equivalent(self.square, reference, equality="formal"))
        self.assertTrue(equivalent(self.square, reference, equality="formal", prime=2))

    def test_finite_field_functions(self):
        x = dict(inputs=[["x"]], gates=[], outputs=["x"])
        square = dict(inputs=[["u"]], gates=[dict(id="z", op="multiply", args=["u", "u"])], outputs=["z"])
        self.assertFalse(equivalent(x, square, equality="formal", prime=2))
        self.assertTrue(equivalent(x, square, equality="pointwise", prime=2))
        self.assertFalse(equivalent(x, square, equality="pointwise", prime=3))
        for p in (None, 1, 4, 9, 25):
            with self.assertRaises(ValueError):
                equivalent(x, square, equality="pointwise", prime=p)

    def test_constants_and_gates(self):
        x = dict(inputs=[["x"]], gates=[], outputs=["x"])
        code = dict(inputs=[["u"]], constants={"half": {"numerator": 1, "denominator": 2}, "zero": 0},
                    gates=[dict(id="twice", op="add", args=["u", "u"]),
                           dict(id="neg", op="negate", args=["twice"]),
                           dict(id="v", op="fma", args=["neg", "half", "zero"]),
                           dict(id="z", op="negate", args=["v"])], outputs=["z"])
        self.assertTrue(equivalent(x, code, equality="formal"))
        self.assertTrue(equivalent(x, code, equality="pointwise", prime=5))
        with self.assertRaises(ValueError):
            equivalent(x, code, equality="formal", prime=2)
        code["constants"]["half"] = {"expression": "c"}
        with self.assertRaises(UnsupportedProgram):
            equivalent(x, code, equality="formal")

    def test_rational_programs(self):
        def gate(label, op, *args):
            return dict(id=label, op=op, args=list(args))
        x = dict(inputs=[["x"]], gates=[], outputs=["x"])
        cancel = dict(inputs=[["u"]], gates=[gate("s", "multiply", "u", "u"), gate("q", "divide", "s", "u")],
                      outputs=["q"])
        self.assertTrue(equivalent(x, cancel, equality="formal"))
        self.assertTrue(equivalent(x, cancel, equality="formal", prime=3))
        # 1/x computed by a reciprocal and by a quotient
        reciprocal = dict(inputs=[["x"]], gates=[gate("r", "inverse", "x")], outputs=["r"])
        quotient = dict(inputs=[["x"]], constants={"one": 1}, gates=[gate("r", "divide", "one", "x")],
                        outputs=["r"])
        self.assertTrue(equivalent(reciprocal, quotient, equality="formal"))
        self.assertFalse(equivalent(reciprocal, x, equality="formal"))
        # x/y + y/x = (x^2 + y^2)/(xy)
        both = [["x", "y"]]
        sum_of_ratios = dict(inputs=both, gates=[gate("a", "divide", "x", "y"), gate("b", "divide", "y", "x"),
                                                 gate("c", "add", "a", "b")], outputs=["c"])
        combined = dict(inputs=both, gates=[gate("xx", "multiply", "x", "x"), gate("yy", "multiply", "y", "y"),
                                            gate("n", "add", "xx", "yy"), gate("d", "multiply", "x", "y"),
                                            gate("c", "divide", "n", "d")], outputs=["c"])
        self.assertTrue(equivalent(sum_of_ratios, combined, equality="formal"))
        swapped = dict(inputs=both, gates=[gate("a", "divide", "y", "x")], outputs=["a"])
        ratio = dict(inputs=both, gates=[gate("a", "divide", "x", "y")], outputs=["a"])
        self.assertFalse(equivalent(ratio, swapped, equality="formal"))
        zero = dict(inputs=[["x"]], gates=[gate("z", "subtract", "x", "x"), gate("q", "divide", "x", "z")],
                    outputs=["q"])
        with self.assertRaises(ValueError):
            equivalent(zero, x, equality="formal")
        with self.assertRaises(ValueError):
            equivalent(cancel, x, equality="pointwise", prime=5)

    def test_classification(self):
        m = self.mapping
        validate("map", m)
        self.assertFalse(validator("map").is_valid(dict(m, kind="rational")))
        rational = {key: value for key, value in m.items() if key != "polynomial"}
        self.assertTrue(validator("map").is_valid(dict(rational, kind="rational")))
        self.assertFalse(validator("map").is_valid(dict(m, kind="multilinear")))
        self.assertFalse(validator("map").is_valid(dict(m, polynomial={})))
        for patch in ({"degree": 1}, {"multidegree": [2, 0]}):
            with self.assertRaises(ValueError):
                validate("map", dict(m, polynomial=dict(m["polynomial"], **patch)))
        with self.assertRaises(ValidationError):
            validate("map", dict(m, definition={"type": "straight-line-program"}))

    def test_gate_order_names_and_outputs(self):
        validate("straight-line-program", self.square)
        for change in (dict(id="a"), dict(args=["aa", "b"]), dict(args=["dd", "a"])):
            code = deepcopy(self.square)
            code["gates"][0].update(change)
            with self.assertRaises(ValueError):
                validate("straight-line-program", code)
        with self.assertRaises(ValueError):
            validate("straight-line-program", dict(self.square, outputs=["unknown"]))
        with self.assertRaises(ValueError):
            validate("straight-line-program", dict(self.square, constants={"b": 1}))
        with self.assertRaises(ValueError):
            check_program(self.square, [4, 4, 4])
        for op, args in (("divide", ["a", "b"]), ("inverse", ["a"])):
            self.square["gates"][0].update(op=op, args=args)
            with self.assertRaisesRegex(ValueError, "Division-free"):
                check_program(self.square, division_free=True)
