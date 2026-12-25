"""Parse circuit files, count their operations under the catalogue's models, and evaluate them exactly.

A circuit file is a straight-line program in the circuit-text format of docs/catalogue.md. The module uses only
the standard library, so that other programs, such as the site generator, can load it from its path.
"""

import re
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import gcd

FORMAT = "circuit-text"
RESERVED = frozenset({"input", "output"})
TOKEN = re.compile(r"[ \t]*(?:(?P<name>[A-Za-z][A-Za-z0-9_]*)|(?P<number>[0-9]+)|(?P<op>[-+*/=]))")
# weights of a dyadic gate a u + b v, up to sign
DYADIC_WEIGHTS = frozenset({Fraction(1), Fraction(2), Fraction(1, 2)})
SIGNED_WEIGHTS = frozenset(w * s for w in DYADIC_WEIGHTS for s in (1, -1))
# a single-term line c*u is one dyadic gate a u + b u with a + b = c
DYADIC_SINGLES = frozenset(a + b for a in SIGNED_WEIGHTS for b in SIGNED_WEIGHTS) - {0}
# limits of the exact evaluation, beyond which a check is reported as not run
EVALUATION_LINES = 20000
EVALUATION_TERMS = 2_000_000


class CircuitError(ValueError):
    """A circuit file breaks the format, or a model's rules, at a numbered line."""

    def __init__(self, line, message):
        super().__init__(f"line {line}: {message}" if line else message)
        self.line = line


class TooLarge(ValueError):
    """The exact evaluation of a circuit exceeds the limits of this module."""


@dataclass(frozen=True)
class Line:
    """One assignment: a combination of terms (coefficient, name), or a product of two names with a coefficient."""
    number: int
    name: str
    text: str
    terms: tuple = ()
    factors: tuple = ()
    coefficient: Fraction = Fraction(1)

    @property
    def is_product(self):
        return bool(self.factors)

    @property
    def is_copy(self):
        return not self.factors and len(self.terms) == 1 and self.terms[0][0] == 1

    def operands(self):
        return list(self.factors) if self.factors else [name for _, name in self.terms]


@dataclass
class Program:
    """A parsed circuit file. Line numbers count every line of the file from 1."""
    inputs: list
    outputs: list
    lines: list
    input_lines: list
    output_line: int
    source: list

    def defining_line(self, name):
        return self.by_name().get(name)

    def by_name(self):
        return {line.name: line for line in self.lines}


def _coefficient_value(tokens, i, number):
    """Read an integer n or a fraction p/q starting at tokens[i], and return its value and the next index."""
    numerator = _integer(tokens[i][1], number)
    if i + 2 < len(tokens) and tokens[i + 1] == ("op", "/") and tokens[i + 2][0] == "number":
        denominator = _integer(tokens[i + 2][1], number)
        if denominator < 2 or gcd(numerator, denominator) != 1:
            raise CircuitError(number, f"write the fraction {numerator}/{denominator} in lowest terms with a denominator above 1")
        return Fraction(numerator, denominator), i + 3
    return Fraction(numerator), i + 1


def _integer(text, number):
    if len(text) > 1 and text[0] == "0":
        raise CircuitError(number, f"the number {text} has a leading zero")
    if len(text) > 40:
        raise CircuitError(number, f"the number {text} is too long")
    value = int(text)
    if value == 0:
        raise CircuitError(number, "a coefficient cannot be zero")
    return value


def _tokens(text, number):
    out, position = [], 0
    while position < len(text):
        match = TOKEN.match(text, position)
        if not match or match.end() == position:
            rest = text[position:].lstrip(" \t")
            if not rest:
                break
            raise CircuitError(number, f"unexpected character {rest[0]!r}")
        kind = match.lastgroup
        out.append((kind, match.group(kind)))
        position = match.end()
    return out


def _term(tokens, i, number):
    """A term [c *] name or name / q of a combination, where c is n or p/q other than 1."""
    explicit = None
    if i < len(tokens) and tokens[i][0] == "number":
        explicit, i = _coefficient_value(tokens, i, number)
        if explicit == 1:
            raise CircuitError(number, "leave out a coefficient of 1")
        if i >= len(tokens) or tokens[i] != ("op", "*"):
            raise CircuitError(number, "expected * after a coefficient")
        i += 1
    if i >= len(tokens) or tokens[i][0] != "name":
        raise CircuitError(number, "expected a name")
    name = tokens[i][1]
    i += 1
    value = explicit if explicit is not None else Fraction(1)
    if i + 1 < len(tokens) and tokens[i] == ("op", "/") and tokens[i + 1][0] == "number":
        if explicit is not None:
            raise CircuitError(number, f"write the coefficient of {name} once, as p/q*{name}")
        denominator = _integer(tokens[i + 1][1], number)
        if denominator < 2:
            raise CircuitError(number, f"leave out the division of {name} by 1")
        value, i = Fraction(1, denominator), i + 2
    return value, name, explicit is not None, i


def _expression(tokens, number):
    """The right side of an assignment, as (terms, factors, coefficient)."""
    i, sign = 0, 1
    if tokens and tokens[0] == ("op", "-"):
        sign, i = -1, 1
    elif tokens and tokens[0] == ("op", "+"):
        raise CircuitError(number, "leave out a leading +")
    value, name, explicit, i = _term(tokens, i, number)
    product = i < len(tokens) and tokens[i] == ("op", "*")
    if explicit and value.numerator == 1 and not product:
        raise CircuitError(number, f"write a coefficient 1/{value.denominator} as x/{value.denominator}")
    if product:
        # a product [-][c *] x * y, whose coefficient may also be 1/q
        if value.denominator != 1 and not explicit:
            raise CircuitError(number, "write the coefficient of a product before it, as c*x*y")
        if i + 1 >= len(tokens) or tokens[i + 1][0] != "name":
            raise CircuitError(number, "expected a name after *")
        if i + 2 != len(tokens):
            raise CircuitError(number, "a product multiplies exactly two names")
        return (), (name, tokens[i + 1][1]), sign * value
    terms = [(sign * value, name)]
    while i < len(tokens):
        op = tokens[i]
        if op not in (("op", "+"), ("op", "-")):
            raise CircuitError(number, f"expected + or - before {tokens[i][1]!r}")
        if i + 1 < len(tokens) and tokens[i + 1] in (("op", "+"), ("op", "-")):
            raise CircuitError(number, "write each sign once")
        value, name, explicit, i = _term(tokens, i + 1, number)
        if explicit and value.numerator == 1:
            raise CircuitError(number, f"write a coefficient 1/{value.denominator} as x/{value.denominator}")
        if i < len(tokens) and tokens[i] == ("op", "*"):
            raise CircuitError(number, "a product stands alone on its line")
        terms.append((value if op[1] == "+" else -value, name))
    names = [n for _, n in terms]
    for n in names:
        if names.count(n) > 1:
            raise CircuitError(number, f"{n} appears twice in one combination; combine its terms")
    return tuple(terms), (), Fraction(1)


def parse(text):
    """Parse a circuit file strictly and check its names, raising CircuitError with the line number."""
    if not isinstance(text, str):
        raise CircuitError(None, "a circuit file must be text")
    source = text.split("\n")
    if source and source[-1] == "":
        source.pop()
    inputs, input_lines, outputs, output_line, lines = [], [], None, None, []
    defined = {}
    for number, raw in enumerate(source, 1):
        if "\r" in raw:
            raise CircuitError(number, "use Unix line endings")
        line = raw.rstrip(" \t")
        stripped = line.strip(" \t")
        if not stripped or stripped.startswith("#"):
            continue
        if line != stripped:
            raise CircuitError(number, "a line must start in the first column")
        tokens = _tokens(line, number)
        head = tokens[0]
        if head in (("name", "input"), ("name", "output")):
            names = [value for kind, value in tokens[1:]]
            if not names or any(kind != "name" for kind, _ in tokens[1:]):
                raise CircuitError(number, f"an {head[1]} line lists names separated by spaces")
            if head[1] == "input":
                if outputs is not None or lines:
                    raise CircuitError(number, "input lines come before the output line and the assignments")
                for name in names:
                    if name in RESERVED:
                        raise CircuitError(number, f"{name} is a reserved word")
                    if name in defined:
                        raise CircuitError(number, f"{name} is already an input on line {defined[name]}")
                    defined[name] = number
                inputs.append(names)
                input_lines.append(number)
            else:
                if not inputs:
                    raise CircuitError(number, "the output line follows the input lines")
                if outputs is not None:
                    raise CircuitError(number, f"a second output line; the first is line {output_line}")
                if lines:
                    raise CircuitError(number, "the output line comes before the assignments")
                outputs, output_line = names, number
            continue
        if outputs is None:
            raise CircuitError(number, "expected the input lines and the output line before the first assignment")
        if len(tokens) < 3 or head[0] != "name" or tokens[1] != ("op", "="):
            raise CircuitError(number, "expected an assignment name = expression")
        name = head[1]
        if name in RESERVED:
            raise CircuitError(number, f"{name} is a reserved word")
        if name in defined:
            raise CircuitError(number, f"{name} is already defined on line {defined[name]}")
        terms, factors, coefficient = _expression(tokens[2:], number)
        entry = Line(number, name, line, terms, factors, coefficient)
        for operand in entry.operands():
            if operand not in defined:
                raise CircuitError(number, f"{operand} is used before it is defined")
        defined[name] = number
        lines.append(entry)
    if not inputs:
        raise CircuitError(None, "a circuit file needs at least one input line")
    if outputs is None:
        raise CircuitError(None, "a circuit file needs an output line")
    for name in outputs:
        if name not in defined:
            raise CircuitError(output_line, f"the output {name} is never defined")
    return Program(inputs, outputs, lines, input_lines, output_line, source)


@dataclass
class Analysis:
    """Operation counts, depths, and the stage of every name, all read from the program as written."""
    products: int
    additions: int
    subtractions: int
    scalar_multiplications: int
    negations: int
    copies: int
    depth: int
    depths: dict
    uses: Counter
    arguments: dict
    degrees: dict
    bilinear: bool
    separated: bool
    unused: list

    @property
    def additions_and_subtractions(self):
        return self.additions + self.subtractions


def _signs(line):
    """Additions, subtractions, and negations of a combination, with each sign absorbed where possible."""
    coefficients = [c for c, _ in line.terms]
    if all(c == -1 for c in coefficients):
        # -x - y is the negation of x + y
        return len(coefficients) - 1, 0, 1
    ops = ["subtract" if c < 0 else "add" for c in coefficients[1:]]
    if coefficients[0] == -1:
        # -x + y is the subtraction y - x, and in -x - 2*y the scaling absorbs a sign
        if "add" in ops:
            ops[ops.index("add")] = "subtract"
    return ops.count("add"), ops.count("subtract"), 0


def analyze(program):
    """Count the operations of a parsed program and classify every name.

    A combination of k terms costs k - 1 additions and subtractions and one scalar multiplication for each coefficient
    other than 1 and -1, and a product costs one product and, for a coefficient other than 1 and -1, one scalar
    multiplication. A sign is free where a subtraction or a scaling absorbs it, so a negation is counted only for a
    line whose coefficients all equal -1. A copy y = x costs nothing.
    """
    depths, arguments, degrees = {}, {}, {}
    for index, group in enumerate(program.inputs):
        for name in group:
            depths[name], arguments[name], degrees[name] = 0, frozenset({index}), 1
    uses = Counter()
    counts = Counter()
    stages = {name: arguments[name] for name in arguments}
    separated = len(program.inputs) == 2
    for line in program.lines:
        operands = line.operands()
        uses.update(operands)
        arguments[line.name] = frozenset().union(*(arguments[n] for n in operands))
        if line.is_product:
            x, y = line.factors
            counts["products"] += 1
            if abs(line.coefficient) != 1:
                counts["scalar_multiplications"] += 1
            elif line.coefficient == -1:
                counts["negations"] += 1
            depths[line.name] = max(depths[x], depths[y]) + 1
            degrees[line.name] = degrees[x] + degrees[y]
            pair = {stages.get(x), stages.get(y)}
            if pair == {frozenset({0}), frozenset({1})}:
                stages[line.name] = "product"
            else:
                separated = False
                stages[line.name] = None
            continue
        if line.is_copy:
            counts["copies"] += 1
        counts["scalar_multiplications"] += sum(abs(c) != 1 for c, _ in line.terms)
        if len(line.terms) > 1 or line.terms[0][0] == -1:
            add, subtract, negate = _signs(line)
            counts["additions"] += add
            counts["subtractions"] += subtract
            counts["negations"] += negate
        # a combination is evaluated from left to right, each later term entering one step after the previous sum
        first = line.terms[0][1]
        depth = depths[first] + (0 if line.is_copy or len(line.terms) > 1 else 1)
        for _, name in line.terms[1:]:
            depth = max(depth, depths[name]) + 1
        depths[line.name] = depth
        degrees[line.name] = max(degrees[n] for _, n in line.terms)
        kinds = {stages.get(n) for _, n in line.terms}
        stage = kinds.pop() if len(kinds) == 1 else None
        if stage is None:
            separated = False
        stages[line.name] = stage
    bilinear = separated and any(line.is_product for line in program.lines)
    separated = separated and all(stages.get(n) == "product" for n in program.outputs)
    unused = [line.name for line in program.lines if not uses[line.name] and line.name not in program.outputs]
    depth = max((depths[n] for n in program.outputs), default=0)
    return Analysis(counts["products"], counts["additions"], counts["subtractions"], counts["scalar_multiplications"],
                    counts["negations"], counts["copies"], depth, depths, uses, arguments, degrees, bilinear,
                    separated, unused)


def stage_of(program, analysis):
    """The band of every name in a bilinear program: inputs of each argument, encodings, products, and decoding."""
    bands = {}
    for index, group in enumerate(program.inputs):
        for name in group:
            bands[name] = ("input", index)
    for line in program.lines:
        if line.is_product:
            bands[line.name] = ("product", None)
        elif analysis.degrees[line.name] == 1 and len(analysis.arguments[line.name]) == 1:
            bands[line.name] = ("encoding", next(iter(analysis.arguments[line.name])))
        else:
            bands[line.name] = ("decoding", None)
    return bands


def check_shape(program, dimensions):
    """Compare the numbers of input and output coordinates with the map, skipping dimensions that are unknown."""
    sizes = [len(group) for group in program.inputs] + [len(program.outputs)]
    if len(sizes) != len(dimensions):
        raise CircuitError(program.input_lines[0], f"the file has {len(program.inputs)} input lines, "
                                                   f"and the map has {len(dimensions) - 1} inputs")
    for index, (expected, actual) in enumerate(zip(dimensions, sizes)):
        if expected is not None and expected != actual:
            last = index == len(sizes) - 1
            where = program.output_line if last else program.input_lines[index]
            what = "output" if last else f"input {index + 1}"
            raise CircuitError(where, f"{what} has {actual} coordinates, and the map's has {expected}")


def denominators(program):
    """Every denominator of a coefficient in the program."""
    out = set()
    for line in program.lines:
        for c in [line.coefficient, *(c for c, _ in line.terms)]:
            if c.denominator != 1:
                out.add(c.denominator)
    return out


def prime_factors(n):
    out, p = set(), 2
    while p * p <= n:
        while n % p == 0:
            out.add(p)
            n //= p
        p += 1
    if n > 1:
        out.add(n)
    return out


# Exact evaluation over the rationals. A polynomial maps a monomial, the sorted tuple of the indices of its input
# coordinates with repetition, to a nonzero Fraction.

def _scale(poly, c):
    return {m: c * v for m, v in poly.items()}


def evaluate(program, limit=EVALUATION_TERMS):
    """The output coordinates of a program as polynomials in its input coordinates, numbered in input order."""
    if len(program.lines) > EVALUATION_LINES:
        raise TooLarge(f"the program has more than {EVALUATION_LINES} lines")
    values, index, budget = {}, 0, [limit]
    for group in program.inputs:
        for name in group:
            values[name] = {(index,): Fraction(1)}
            index += 1

    def spend(n):
        budget[0] -= n
        if budget[0] < 0:
            raise TooLarge(f"the expansion exceeds {limit} term operations")

    for line in program.lines:
        if line.is_product:
            left, right = (values[n] for n in line.factors)
            spend(len(left) * len(right))
            out = {}
            for m1, a in left.items():
                for m2, b in right.items():
                    m = tuple(sorted(m1 + m2))
                    out[m] = out.get(m, 0) + a * b
            values[line.name] = {m: line.coefficient * v for m, v in out.items() if v}
        else:
            out = {}
            for c, name in line.terms:
                spend(len(values[name]))
                for m, v in values[name].items():
                    out[m] = out.get(m, 0) + c * v
            values[line.name] = {m: v for m, v in out.items() if v}
    return [values[name] for name in program.outputs]


def evaluate_slp(code, limit=EVALUATION_TERMS):
    """The outputs of a division-free straight-line program in the YAML gate format, as polynomials."""
    values, index, budget = {}, 0, [limit]
    for group in code["inputs"]:
        for name in group:
            values[name] = {(index,): Fraction(1)}
            index += 1
    for name, value in code.get("constants", {}).items():
        if isinstance(value, dict) and "expression" in value:
            raise TooLarge("a symbolic constant has no exact value")
        c = Fraction(value["numerator"], value["denominator"]) if isinstance(value, dict) else Fraction(value)
        values[name] = {(): c} if c else {}

    def combine(polys, signs):
        out = {}
        for poly, s in zip(polys, signs):
            budget[0] -= len(poly)
            for m, v in poly.items():
                out[m] = out.get(m, 0) + s * v
        return {m: v for m, v in out.items() if v}

    def product(left, right):
        budget[0] -= len(left) * len(right)
        out = {}
        for m1, a in left.items():
            for m2, b in right.items():
                m = tuple(sorted(m1 + m2))
                out[m] = out.get(m, 0) + a * b
        return {m: v for m, v in out.items() if v}

    for gate in code["gates"]:
        args = [values[name] for name in gate["args"]]
        op = gate["op"]
        if op in ("divide", "inverse"):
            raise TooLarge("the straight-line program divides")
        if op == "multiply":
            out = product(*args)
        elif op == "fma":
            out = combine([product(args[0], args[1]), args[2]], [1, 1])
        elif op == "negate":
            out = combine(args, [-1])
        else:
            out = combine(args, [1, -1 if op == "subtract" else 1])
        if budget[0] < 0:
            raise TooLarge(f"the expansion exceeds {limit} term operations")
        values[gate["id"]] = out
    return [values[name] for name in code["outputs"]]


def reduce(polys, modulus):
    """Reduce rational coefficients modulo a prime that divides none of their denominators."""
    if not modulus:
        return polys
    out = []
    for poly in polys:
        reduced = {}
        for m, v in poly.items():
            r = v.numerator * pow(v.denominator, -1, modulus) % modulus
            if r:
                reduced[m] = r
        out.append(reduced)
    return out


def differences(left, right, labels=None):
    """The output positions at which two lists of polynomials differ."""
    return [labels[i] if labels else i for i, (a, b) in enumerate(zip(left, right, strict=True)) if a != b]


# Costs under the catalogue's models and measures. Most models and measures state their counting rules in words, so
# the rules for circuit files are fixed here for each pinned version, whose meaning never changes. The slug guards
# against applying a rule to another record with the same identifier, such as a test fixture.

MODEL_RULES = {
    ("MOD000001", 1, "bilinear-algorithms"): "bilinear",
    ("MOD000003", 1, "separated-dyadic-circuits"): "dyadic-separated",
    ("MOD000004", 1, "dyadic-straight-line-programs"): "dyadic",
    ("MOD000005", 1, "affine-factor-dyadic-programs"): "dyadic-affine",
    ("MOD000009", 1, "straight-line-programs"): "operations",
    ("MOD000011", 1, "straight-line-programs-counted-signs"): "operations-with-signs",
    ("MOD000012", 1, "quadratic-algorithms"): "quadratic",
}
MEASURE_RULES = {
    ("MEAS000001", 1, "tensor-rank"): "products",
    ("MEAS000003", 1, "products"): "products",
    ("MEAS000004", 1, "additions"): "additions",
    ("MEAS000006", 1, "total-operations"): "total",
}


def rule(record, table):
    return table.get((record["id"], record["version"], record.get("slug")))


def dyadic_gates(program, analysis, form):
    """The number of linear gates a u + b v under a dyadic model, after checking the model's form."""
    if form == "dyadic-separated" and not analysis.separated:
        raise CircuitError(None, "a separated circuit multiplies a linear form of the first input by one of the second "
                                 "and combines only products after them")
    gates = 0
    for line in program.lines:
        if line.is_product:
            if form == "dyadic-affine":
                for name in line.factors:
                    if analysis.degrees[name] != 1:
                        raise CircuitError(line.number, f"the factor {name} is not affine in the inputs")
            c = line.coefficient
            if c == -1:
                gates += analysis.uses[line.name] > 0
            elif c != 1:
                if c not in DYADIC_SINGLES:
                    raise CircuitError(line.number, f"one dyadic gate cannot scale by {c}")
                gates += 1
            continue
        coefficients = [c for c, _ in line.terms]
        if len(coefficients) > 1:
            for c in coefficients:
                if abs(c) not in DYADIC_WEIGHTS:
                    raise CircuitError(line.number, f"the weight {c} is not one of 1, 2, and 1/2 up to sign")
            gates += len(coefficients) - 1
        elif coefficients[0] == -1:
            # changing the sign of an output is free
            gates += analysis.uses[line.name] > 0
        elif coefficients[0] != 1:
            if coefficients[0] not in DYADIC_SINGLES:
                raise CircuitError(line.number, f"one dyadic gate cannot scale by {coefficients[0]}")
            gates += 1
    return gates


def operations(program, analysis, permitted):
    """The operations of a program under a model that lists its operations, checking that the model permits them."""
    scalar = "scalar-multiply" in permitted
    counts = Counter()
    for line in program.lines:
        used = Counter()
        if line.is_product:
            used["multiply"] += 1
            if abs(line.coefficient) != 1:
                used["scalar-multiply" if scalar else "multiply"] += 1
            elif line.coefficient == -1:
                used["negate"] += 1
        else:
            used["scalar-multiply" if scalar else "multiply"] += sum(abs(c) != 1 for c, _ in line.terms)
            if len(line.terms) > 1 or line.terms[0][0] == -1:
                add, subtract, negate = _signs(line)
                used.update({"add": add, "subtract": subtract, "negate": negate})
        for op, n in used.items():
            if n and op not in permitted:
                raise CircuitError(line.number, f"the model does not permit {op}")
        counts.update(+used)
    return counts


def cost(program, analysis, model, measure, resolve=None):
    """The cost of a program under a model and a measure, both records, as a Fraction, or a dictionary of the
    components of a vector measure; resolve maps a measure reference to its record."""
    if "components" in measure:
        return {key: cost(program, analysis, model, resolve(item["measure"]), resolve)
                for key, item in measure["components"].items()}
    if measure.get("aggregation_rule") == "weighted-sum":
        if "operations" not in model:
            raise CircuitError(None, f"{model['id']} lists no operations to weigh")
        total = Fraction(0)
        for op, n in operations(program, analysis, model["operations"]).items():
            if op not in measure.get("costs", {}):
                raise CircuitError(None, f"{measure['id']} gives no weight for {op}")
            weight = measure["costs"][op]
            if isinstance(weight, dict):
                raise CircuitError(None, f"the weight of {op} in {measure['id']} is not a number")
            total += n * Fraction(str(weight))
        return total
    quantity, form = rule(measure, MEASURE_RULES), rule(model, MODEL_RULES)
    if quantity is None:
        raise CircuitError(None, f"no rule evaluates {measure['id']} v{measure['version']} on a circuit file")
    if form in ("bilinear", "quadratic") and quantity == "products":
        conforms(program, analysis, model)
        return Fraction(analysis.products)
    if form in ("dyadic", "dyadic-separated", "dyadic-affine"):
        gates = dyadic_gates(program, analysis, form)
        return Fraction({"products": analysis.products, "additions": gates,
                         "total": analysis.products + gates}[quantity])
    if form in ("operations", "operations-with-signs") and quantity == "total":
        operations(program, analysis, model.get("operations", []))
        total = analysis.products + analysis.additions_and_subtractions + analysis.scalar_multiplications
        return Fraction(total + (analysis.negations if form == "operations-with-signs" else 0))
    raise CircuitError(None, f"no rule evaluates {measure['id']} v{measure['version']} under "
                             f"{model['id']} v{model['version']} on a circuit file")


def conforms(program, analysis, model):
    """Check that a program has the form a model requires, independently of any measure."""
    form = rule(model, MODEL_RULES)
    if form in ("dyadic", "dyadic-separated", "dyadic-affine"):
        dyadic_gates(program, analysis, form)
    elif form == "bilinear":
        if not analysis.separated:
            raise CircuitError(None, "a bilinear algorithm multiplies a linear form of the first input by one of the "
                                     "second and combines only products")
    elif form == "quadratic":
        for line in program.lines:
            if line.is_product and any(analysis.degrees[n] != 1 for n in line.factors):
                raise CircuitError(line.number, "a quadratic algorithm multiplies two linear forms")
    elif "operations" in model:
        operations(program, analysis, model["operations"])
    else:
        raise CircuitError(None, f"no rule checks circuit files under {model['id']} v{model['version']}")
