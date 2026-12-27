"""Parse circuit files, count their operations under the catalogue's models, and evaluate them exactly.

A circuit file is a straight-line program in the circuit-text format of docs/catalogue.md. The module uses only
the standard library, so that other programs, such as the site generator, can load it from its path. An algebraic
constant, a real root of a polynomial with rational coefficients, enters the exact evaluation as a variable, and
every value is reduced modulo the polynomials that the constants satisfy.
"""

import re
from collections import Counter
from dataclasses import dataclass, field, replace
from fractions import Fraction
from math import gcd

FORMAT = "circuit-text"
RESERVED = frozenset({"input", "output", "constant", "fma"})
TOKEN = re.compile(r"[ \t]*(?:(?P<name>[A-Za-z][A-Za-z0-9_]*)|(?P<number>[0-9]+)|(?P<op>[-+*/=(),]))")
# weights of a dyadic gate a u + b v, up to sign
DYADIC_WEIGHTS = frozenset({Fraction(1), Fraction(2), Fraction(1, 2)})
SIGNED_WEIGHTS = frozenset(w * s for w in DYADIC_WEIGHTS for s in (1, -1))
# a single-term line c*u is one dyadic gate a u + b u with a + b = c
DYADIC_SINGLES = frozenset(a + b for a in SIGNED_WEIGHTS for b in SIGNED_WEIGHTS) - {0}
# limits of the exact evaluation, beyond which a check is reported as not run
EVALUATION_LINES = 20000
EVALUATION_TERMS = 2_000_000
# limits of the polynomials that a circuit record states for its input domain and its nonvanishing hypothesis
RECORD_POLYNOMIALS = 16
RECORD_EXPONENT = 64


class CircuitError(ValueError):
    """A circuit file breaks the format, or a model's rules, at a numbered line."""

    def __init__(self, line, message):
        super().__init__(f"line {line}: {message}" if line else message)
        self.line = line


class TooLarge(ValueError):
    """The exact evaluation of a circuit exceeds the limits of this module."""


@dataclass(frozen=True)
class Line:
    """One assignment: a combination of terms (coefficient, name), a product of two names with a coefficient, or an
    operation with arguments, which is a quotient x / y, a reciprocal 1 / x, or a fused multiply-add fma(x, y, w).
    A product whose first factor is an algebraic constant is a scaling, which multiplies a value by that constant."""
    number: int
    name: str
    text: str
    terms: tuple = ()
    factors: tuple = ()
    coefficient: Fraction = Fraction(1)
    operation: str = ""
    args: tuple = ()
    scaling: bool = False

    @property
    def kind(self):
        """One of combination, product, scaling, quotient, reciprocal, and fma."""
        if self.factors:
            return "scaling" if self.scaling else "product"
        return self.operation or "combination"

    @property
    def is_scaling(self):
        return self.scaling

    @property
    def is_product(self):
        return bool(self.factors)

    @property
    def is_copy(self):
        return not self.factors and len(self.terms) == 1 and self.terms[0][0] == 1

    @property
    def is_quotient(self):
        return self.operation == "quotient"

    @property
    def is_reciprocal(self):
        return self.operation == "reciprocal"

    @property
    def is_fma(self):
        return self.operation == "fma"

    @property
    def divides(self):
        return self.operation in ("quotient", "reciprocal")

    def operands(self):
        if self.factors:
            return list(self.factors)
        if self.operation:
            return list(self.args)
        return [name for _, name in self.terms]


@dataclass
class Program:
    """A parsed circuit file. Line numbers count every line of the file from 1. The constants map each name to a
    Fraction or, for an algebraic constant, to its Algebraic record, which algebraic also lists in order. A circuit
    over a finite field has the FiniteField of its field line in field, and elements lists its FieldElement
    constants."""
    inputs: list
    outputs: list
    lines: list
    input_lines: list
    output_line: int
    source: list
    constants: dict = field(default_factory=dict)
    constant_lines: dict = field(default_factory=dict)
    algebraic: dict = field(default_factory=dict)
    elements: dict = field(default_factory=dict)
    field: object = None

    def by_name(self):
        return {line.name: line for line in self.lines}

    def input_names(self):
        return [name for group in self.inputs for name in group]

    def rational_constants(self):
        return {name: c for name, c in self.constants.items() if not isinstance(c, (Algebraic, FieldElement))}


def _coefficient_value(tokens, i, number):
    """Read an integer n or a fraction p/q starting at tokens[i], and return its value and the next index."""
    numerator = _integer(tokens[i][1], number)
    if i + 2 < len(tokens) and tokens[i + 1] == ("op", "/") and tokens[i + 2][0] == "number":
        denominator = _integer(tokens[i + 2][1], number)
        if denominator < 2 or gcd(numerator, denominator) != 1:
            raise CircuitError(number, f"write the fraction {numerator}/{denominator} in lowest terms with a denominator above 1")
        return Fraction(numerator, denominator), i + 3
    return Fraction(numerator), i + 1


def _integer(text, number, what="a coefficient"):
    if len(text) > 1 and text[0] == "0":
        raise CircuitError(number, f"the number {text} has a leading zero")
    if len(text) > 40:
        raise CircuitError(number, f"the number {text} is too long")
    value = int(text)
    if value == 0:
        raise CircuitError(number, f"{what} cannot be zero")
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


def _operation(tokens, number):
    """The right side of a quotient x / y, a reciprocal 1 / x, or a fused multiply-add fma(x, y, w), as (operation,
    arguments), or None for a product or a combination."""
    kinds = [kind for kind, _ in tokens]
    if tokens and tokens[0] == ("name", "fma"):
        shape = ["name", "op", "name", "op", "name", "op", "name", "op"]
        punctuation = [tokens[k][1] for k in (1, 3, 5, 7)] if len(tokens) == 8 else []
        if kinds != shape or punctuation != ["(", ",", ",", ")"]:
            raise CircuitError(number, "write a fused multiply-add as fma(x, y, w) with three names")
        return "fma", (tokens[2][1], tokens[4][1], tokens[6][1])
    if any(op in tokens for op in (("op", "("), ("op", ")"), ("op", ","))):
        raise CircuitError(number, "parentheses and commas appear only in fma(x, y, w)")
    if kinds[:3] == ["number", "op", "name"] and tokens[1] == ("op", "/"):
        if tokens[0][1] != "1":
            raise CircuitError(number, f"a reciprocal is written 1 / {tokens[2][1]}; scale it on another line")
        if len(tokens) != 3:
            raise CircuitError(number, f"a reciprocal stands alone on its line, as 1 / {tokens[2][1]}")
        return "reciprocal", (tokens[2][1],)
    if kinds[:3] == ["name", "op", "name"] and tokens[1] == ("op", "/"):
        if len(tokens) != 3:
            raise CircuitError(number, f"a quotient stands alone on its line, as {tokens[0][1]} / {tokens[2][1]}")
        return "quotient", (tokens[0][1], tokens[2][1])
    for left, right in zip(tokens, tokens[1:]):
        if left == ("op", "/") and right[0] == "name":
            raise CircuitError(number, f"a quotient stands alone on its line, as x / {right[1]}")
    return None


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


def spelling(c, name):
    """The one spelling of the term c*name in a combination, such as 2*x, x/2, or 3/2*x."""
    sign, c = ("-" if c < 0 else ""), abs(c)
    if c == 1:
        return f"{sign}{name}"
    if c.numerator == 1:
        return f"{sign}{name}/{c.denominator}"
    return f"{sign}{c}*{name}"


def _constant(tokens, number):
    """The name and value of a constant line constant name = n or constant name = p/q."""
    usage = "a constant line reads constant name = value, where the value is a positive integer or fraction"
    if len(tokens) < 4 or tokens[1][0] != "name" or tokens[2] != ("op", "="):
        raise CircuitError(number, usage)
    if tokens[3] == ("op", "-"):
        raise CircuitError(number, "a constant is positive; write its sign where it is used")
    if tokens[3][0] != "number" or len(tokens) not in (4, 6):
        raise CircuitError(number, usage)
    value = Fraction(_integer(tokens[3][1], number, "a constant"))
    if len(tokens) == 6:
        if tokens[4] != ("op", "/") or tokens[5][0] != "number":
            raise CircuitError(number, usage)
        denominator = _integer(tokens[5][1], number, "a denominator")
        if denominator < 2 or gcd(value.numerator, denominator) != 1:
            raise CircuitError(number, f"write the fraction {value.numerator}/{denominator} in lowest terms with a "
                                       f"denominator above 1")
        value = Fraction(value.numerator, denominator)
    return tokens[1][1], value


# Algebraic constants. The line constant c = root(p, a) names the real root of the polynomial p that lies within one
# unit of the last digit of the decimal a, where p has rational coefficients and is written in c and in earlier
# algebraic constants. A polynomial of degree at least 2 in c alone has its root isolated by a Sturm sequence, and a
# polynomial in earlier constants must be linear in c, so that it defines c as a polynomial in them. Each constant
# becomes the variable SYMBOL_BASE + k of the exact evaluation, where k numbers the distinct constants of a process
# by their identity: the polynomial up to a factor with the rank of the root, or the defining polynomial. Two files
# that declare the same constant, under any names, therefore share its variable.

SYMBOL_BASE = 1 << 40
ALGEBRAIC_LINE = re.compile(r"constant[ \t]+(?P<name>[A-Za-z][A-Za-z0-9_]*)[ \t]*=[ \t]*root[ \t]*\((?P<inner>.*)\)")
ALGEBRAIC_HEAD = re.compile(r"constant[ \t]+[A-Za-z][A-Za-z0-9_]*[ \t]*=[ \t]*root\b")
APPROXIMATION = re.compile(r"(?:0|[1-9][0-9]*)(?:\.(?P<decimals>[0-9]+))?")
# the precision to which the value of a constant defined by earlier constants must fall inside its interval
DEFINING_PRECISION = 1000
_SYMBOLS = {}
_DEFINITIONS = {}
_INTERVALS = {}


@dataclass(frozen=True, eq=False)
class Algebraic:
    """An algebraic constant of a circuit file: the root of the polynomial text near the decimal approximation. The
    polynomial relation holds in the variables of the exact evaluation. A root of a polynomial in itself has its
    coefficients, from degree 0 up, and a constant defined by earlier constants has its value, a polynomial in their
    variables, instead."""
    name: str
    text: str
    approximation: str
    index: int
    relation: dict
    identity: tuple
    coefficients: tuple = None
    value: dict = None

    def __str__(self):
        return f"root({self.text}, {self.approximation})"

    def bounds(self, width):
        """Rational bounds lower < value < upper, or a single rational value, at most width apart."""
        return bounds(self.index, width)


def _poly_value(coefficients, x):
    out = Fraction(0)
    for c in reversed(coefficients):
        out = out * x + c
    return out


def _poly_remainder(a, b):
    a = list(a)
    while len(a) >= len(b) and any(a):
        c = a[-1] / b[-1]
        shift = len(a) - len(b)
        for i, v in enumerate(b):
            a[shift + i] -= c * v
        a.pop()
    while a and a[-1] == 0:
        a.pop()
    return a


def _sturm(coefficients):
    """The Sturm sequence p, p', -rem(p, p'), ... of a polynomial without repeated trailing zeros."""
    sequence = [list(coefficients), [k * c for k, c in enumerate(coefficients)][1:]]
    while sequence[-1]:
        rest = _poly_remainder(sequence[-2], sequence[-1])
        if not rest:
            break
        sequence.append([-c for c in rest])
    return sequence


def _variations(sequence, x):
    """Sign changes of the Sturm sequence at x, or at minus infinity when x is None."""
    if x is None:
        signs = [(1 if p[-1] > 0 else -1) * (-1) ** (len(p) - 1) for p in sequence]
    else:
        signs = [v for v in (_poly_value(p, x) for p in sequence) if v]
    return sum(1 for a, b in zip(signs, signs[1:]) if (a > 0) != (b > 0))


def _rational_root(coefficients, lower, upper):
    """A rational root of a polynomial with integer coefficients strictly between the bounds, or None, found among
    the candidates p/q of the rational root theorem whose denominator q divides the leading coefficient."""
    lead = abs(int(coefficients[-1]))
    if lead > 10 ** 12:
        return None
    for q in (d for d in range(1, int(lead ** 0.5) + 1) if lead % d == 0):
        for r in {q, lead // q}:
            p = round(r * (lower + upper) / 2)
            if lower < Fraction(p, r) < upper and _poly_value(coefficients, Fraction(p, r)) == 0:
                return Fraction(p, r)
    return None


def bounds(index, width):
    """Rational bounds on the algebraic constant with the given variable, refined until they lie at most width apart:
    an open interval around a root, refined by bisection, or the bounds of the defining polynomial."""
    constant = _DEFINITIONS[index]
    if constant.value is not None:
        return _bounds_within(constant.value, width)
    lower, upper, sequence = _INTERVALS[index]
    while upper - lower > width:
        middle = (lower + upper) / 2
        if _poly_value(constant.coefficients, middle) == 0:
            lower = upper = middle
            break
        if _variations(sequence, lower) - _variations(sequence, middle) == 1:
            upper = middle
        else:
            lower = middle
    _INTERVALS[index] = (lower, upper, sequence)
    return lower, upper


def _interval_value(poly, width):
    """Bounds on the value of a polynomial in the variables of algebraic constants, each bounded to width."""
    lower = upper = Fraction(0)
    for m, c in poly.items():
        lo = hi = c
        for i in m:
            a, b = bounds(i, width)
            products = (lo * a, lo * b, hi * a, hi * b)
            lo, hi = min(products), max(products)
        lower, upper = lower + lo, upper + hi
    return lower, upper


def _bounds_within(poly, width):
    """Bounds at most width apart on a polynomial in algebraic constants, refining the bounds on the constants."""
    step = width
    for _ in range(64):
        lower, upper = _interval_value(poly, step)
        if upper - lower <= width:
            return lower, upper
        step /= 1024
    raise ValueError(f"the bounds on a polynomial in algebraic constants do not shrink to {width}")


def _nonzero(poly, width=Fraction(1, 10 ** 40)):
    """Whether bounds prove that a polynomial in the inputs and the algebraic constants is nonzero at the constants:
    some coefficient of a monomial in the inputs has bounds that exclude zero."""
    parts = {}
    for m, c in poly.items():
        inputs = tuple(i for i in m if i < SYMBOL_BASE)
        parts.setdefault(inputs, {})[tuple(i for i in m if i >= SYMBOL_BASE)] = c
    for part in parts.values():
        lower, upper = _interval_value(part, width)
        if lower > 0 or upper < 0:
            return True
    return False


def _algebraic(line, number, earlier):
    """The constant of a line constant name = root(p, a), where earlier maps the names of the algebraic constants
    declared above it to their records."""
    usage = "an algebraic constant reads constant name = root(polynomial, approximation)"
    match = ALGEBRAIC_LINE.fullmatch(line)
    if not match or "," not in match["inner"]:
        raise CircuitError(number, usage)
    name = match["name"]
    text, _, approximation = match["inner"].rpartition(",")
    text, approximation = text.strip(" \t"), approximation.strip(" \t")
    found = APPROXIMATION.fullmatch(approximation)
    if not found:
        if approximation.startswith("-"):
            raise CircuitError(number, "a constant is positive; write its sign where it is used")
        raise CircuitError(number, f"{usage}, where the approximation is a decimal number such as 0.7071")
    names = [*earlier, name]
    try:
        local = polynomial(text, names, what="an earlier algebraic constant or the constant itself")
    except (ValueError, TooLarge) as error:
        raise CircuitError(number, f"the polynomial of {name}: {error}") from None
    me = len(earlier)
    variables = [constant.index for constant in earlier.values()]
    degree = max((m.count(me) for m in local), default=0)
    if degree == 0:
        raise CircuitError(number, f"the polynomial of {name} does not depend on {name}")
    approximate = Fraction(approximation)
    unit = Fraction(1, 10 ** len(found["decimals"] or ""))
    coefficients, value = None, None
    if any(i != me for m in local for i in m):
        if degree != 1 or any(me in m and m != (me,) for m in local):
            raise CircuitError(number, f"a polynomial in earlier constants reads a*{name} + q, where the number a is "
                                       f"nonzero and q does not depend on {name}")
        lead = local[(me,)]
        value = {tuple(sorted(variables[i] for i in m)): -c / lead for m, c in local.items() if m != (me,)}
        if all(not m for m in constant_normal_form(value)):
            raise CircuitError(number, f"the polynomial of {name} gives it a rational value; declare {name} by its "
                                       f"value")
        identity = ("value", tuple(sorted(value.items())))
    else:
        if degree == 1:
            raise CircuitError(number, f"the root of a polynomial of degree 1 is rational; declare {name} by its value")
        values = [Fraction(0)] * (degree + 1)
        for m, c in local.items():
            values[len(m)] = c
        scale = 1
        for c in values:
            scale = scale * c.denominator // gcd(scale, c.denominator)
        integers = [int(c * scale) for c in values]
        common = 0
        for c in integers:
            common = gcd(common, c)
        sign = 1 if integers[-1] > 0 else -1
        coefficients = tuple(Fraction(sign * c // common) for c in integers)
        lower, upper = approximate - unit, approximate + unit
        if _poly_value(coefficients, lower) == 0 or _poly_value(coefficients, upper) == 0:
            raise CircuitError(number, f"a root of the polynomial of {name} lies one unit of the last digit from "
                                       f"{approximation}; give one more digit")
        sequence = _sturm(coefficients)
        count = _variations(sequence, lower) - _variations(sequence, upper)
        if count != 1:
            raise CircuitError(number, f"{count} real roots of the polynomial of {name} lie within one unit of the "
                                       f"last digit of {approximation}, and the approximation must isolate one")
        if _rational_root(coefficients, lower, upper) is not None:
            raise CircuitError(number, f"the root of the polynomial of {name} near {approximation} is rational; "
                                       f"declare {name} by its value")
        identity = ("root", tuple(int(c) for c in coefficients), _variations(sequence, None) -
                    _variations(sequence, lower))
    index = _SYMBOLS.setdefault(identity, SYMBOL_BASE + len(_SYMBOLS))
    relation = {tuple(sorted(index if i == me else variables[i] for i in m)): c for m, c in local.items()}
    constant = Algebraic(name, text, approximation, index, relation, identity, coefficients, value)
    if index not in _DEFINITIONS:
        _DEFINITIONS[index] = constant
        if coefficients is not None:
            _INTERVALS[index] = (lower, upper, sequence)
    if value is not None:
        low, high = _bounds_within(value, unit / DEFINING_PRECISION)
        if not approximate - unit < low <= high < approximate + unit:
            raise CircuitError(number, f"the value of {name} lies farther than one unit of the last digit from "
                                       f"{approximation}")
    width = unit
    for _ in range(256):
        low, high = bounds(index, width)
        if low > 0:
            return constant
        if high < 0:
            break
        width /= 2
    raise CircuitError(number, "a constant is positive; write its sign where it is used")


def relations(program):
    """The polynomials that the algebraic constants of a program satisfy, in the variables of the exact evaluation."""
    return [dict(constant.relation) for constant in program.algebraic.values()]


# The normal form of a polynomial modulo the relations of the constants replaces every constant defined by earlier
# constants with its value and reduces the power of every root below the degree of its polynomial. Since the defined
# constants enter their relations linearly and the roots have one polynomial each, in distinct variables, these
# relations form a Groebner basis for a lexicographic order with the defined constants first, so that the normal form
# is unique and is zero exactly when the polynomial lies in the ideal of the relations.
_FORMS = {}


def _variable_form(index):
    """The normal form of the variable of a constant: itself for a root, and the normal form of its value for a
    constant defined by earlier ones."""
    if index not in _FORMS:
        constant = _DEFINITIONS[index]
        _FORMS[index] = {(index,): Fraction(1)} if constant.value is None else constant_normal_form(constant.value)
    return _FORMS[index]


def _reduce_powers(poly):
    """Reduce the power of every root variable below the degree of its polynomial."""
    poly, out = dict(poly), {}
    while poly:
        m, c = poly.popitem()
        for i in set(m):
            constant = _DEFINITIONS.get(i) if i >= SYMBOL_BASE else None
            if constant is None or constant.value is not None:
                continue
            degree = len(constant.coefficients) - 1
            if m.count(i) >= degree:
                rest = list(m)
                for _ in range(degree):
                    rest.remove(i)
                lead = constant.coefficients[-1]
                for k, a in enumerate(constant.coefficients[:-1]):
                    if a:
                        key = tuple(sorted(rest + [i] * k))
                        value = poly.get(key, 0) - c * a / lead
                        if value:
                            poly[key] = value
                        else:
                            poly.pop(key, None)
                break
        else:
            value = out.get(m, 0) + c
            if value:
                out[m] = value
            else:
                out.pop(m, None)
    return out


def constant_normal_form(poly):
    """The normal form of a polynomial in the inputs and the algebraic constants modulo the relations of the
    constants, in which every variable of a constant is a root with a power below its degree."""
    if not any(i >= SYMBOL_BASE for m in poly for i in m):
        return poly
    out = {}
    budget = _Budget(EVALUATION_TERMS)
    for m, c in poly.items():
        term = {(): c}
        for i in m:
            if i >= SYMBOL_BASE:
                term = _reduce_powers(_multiply(term, _variable_form(i), budget))
        inputs = tuple(i for i in m if i < SYMBOL_BASE)
        for m2, c2 in term.items():
            key = tuple(sorted(inputs + m2))
            out[key] = out.get(key, 0) + c2
    return {m: c for m, c in out.items() if c}


# Finite fields. A circuit over a fixed finite field GF(p)[x]/(g) declares the field on the line field GF(p)[x]/(g)
# after its input lines, and the constant line constant a = gf(f) names the element f of that field, a polynomial in
# x of degree below that of g whose coefficients lie between 1 and p - 1. The exact evaluation treats x as the
# variable FIELD_VARIABLE, reduces its powers modulo g and every coefficient modulo p, and so computes in the field
# itself. The linter checks that the field is the one that the circuit's instance fixes for the base ring.

FIELD_VARIABLE = SYMBOL_BASE - 1
# input coordinates lie below INPUT_LIMIT, and the primitive N-th root of unity of a cyclotomic field is the variable
# ZETA_BASE + N
INPUT_LIMIT = SYMBOL_BASE - (1 << 30)
ZETA_BASE = INPUT_LIMIT
CYCLOTOMIC_LINE = re.compile(r"field[ \t]+Q\(zeta_(?P<n>[0-9]+)\)")
CYCLOTOMIC_START = re.compile(r"field[ \t]+Q[ \t]*\(")
ELEMENT_CONSTANT = re.compile(
    r"constant[ \t]+(?P<name>[A-Za-z][A-Za-z0-9_]*)[ \t]*=[ \t]*element[ \t]*\((?P<element>[^()]*)\)")
ELEMENT_HEAD = re.compile(r"constant[ \t]+[A-Za-z][A-Za-z0-9_]*[ \t]*=[ \t]*element\b")
# the largest order of a root of unity that a field line may name
CYCLOTOMIC_ORDER = 1000
FIELD_LINE = re.compile(r"field[ \t]+GF\((?P<p>[0-9]+)\)\[x\][ \t]*/[ \t]*\((?P<modulus>[^()]*)\)")
FIELD_CONSTANT = re.compile(r"constant[ \t]+(?P<name>[A-Za-z][A-Za-z0-9_]*)[ \t]*=[ \t]*gf[ \t]*\((?P<element>[^()]*)\)")
FIELD_START = re.compile(r"field[ \t]+GF[ \t]*\(")
FIELD_HEAD = re.compile(r"constant[ \t]+[A-Za-z][A-Za-z0-9_]*[ \t]*=[ \t]*gf\b")
# the largest number of monic trial divisors that the irreducibility test of a modulus tries
FIELD_DIVISORS = 10 ** 5


@dataclass(frozen=True)
class FiniteField:
    """The field GF(p)[x]/(g) for a prime p and a monic polynomial g irreducible modulo p, with the coefficients of g
    from degree 0 up."""
    characteristic: int
    modulus: tuple
    text: str

    @property
    def degree(self):
        return len(self.modulus) - 1

    @property
    def variable(self):
        return FIELD_VARIABLE

    def __str__(self):
        return f"GF({self.characteristic})[x]/({self.text})"


@dataclass(frozen=True)
class CyclotomicField:
    """The cyclotomic field Q(ζ_N) generated by ζ_N := exp(2πi/N), presented as the rationals' polynomials in z modulo
    the cyclotomic polynomial Φ_N, with the coefficients of Φ_N from degree 0 up."""
    order: int
    modulus: tuple

    characteristic = 0

    @property
    def degree(self):
        return len(self.modulus) - 1

    @property
    def variable(self):
        return ZETA_BASE + self.order

    @property
    def text(self):
        return f"Q(zeta_{self.order})"

    def __str__(self):
        return self.text


_CYCLOTOMIC = {}


def cyclotomic_polynomial(n):
    """The cyclotomic polynomial Φ_n with integer coefficients from degree 0 up: x^n - 1 divided by Φ_d for every
    proper divisor d of n."""
    if n not in _CYCLOTOMIC:
        out = [-1] + [0] * (n - 1) + [1]
        for d in range(1, n):
            if n % d == 0:
                divisor, quotient = cyclotomic_polynomial(d), [0] * (len(out) - len(cyclotomic_polynomial(d)) + 1)
                while len(out) >= len(divisor):
                    c, shift = out[-1], len(out) - len(divisor)
                    quotient[shift] = c
                    for k, a in enumerate(divisor):
                        out[shift + k] -= c * a
                    out.pop()
                out = quotient
        _CYCLOTOMIC[n] = tuple(out)
    return _CYCLOTOMIC[n]


def cyclotomic_field(order):
    return CyclotomicField(order, cyclotomic_polynomial(order))


@dataclass(frozen=True, eq=False)
class FieldElement:
    """A constant of a circuit over a finite field: the class of a polynomial in x, with its coefficients from degree
    0 up, each between 0 and p - 1."""
    name: str
    text: str
    coefficients: tuple

    def __str__(self):
        return f"gf({self.text})"


def _is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def _mod_remainder(a, b, p):
    """The remainder of a by the monic b, both lists of integers from degree 0 up, modulo p."""
    a = [c % p for c in a]
    while len(a) >= len(b):
        c = a[-1]
        if c:
            shift = len(a) - len(b)
            for i, v in enumerate(b):
                a[shift + i] = (a[shift + i] - c * v) % p
        a.pop()
    return a


def _irreducible(coefficients, p):
    """Whether a monic polynomial modulo p has no monic factor of degree from 1 to half its degree, tried one by one,
    or None when there are too many to try."""
    degree = len(coefficients) - 1
    if sum(p ** k for k in range(1, degree // 2 + 1)) > FIELD_DIVISORS:
        return None
    for k in range(1, degree // 2 + 1):
        for code in range(p ** k):
            divisor = [(code // p ** i) % p for i in range(k)] + [1]
            if not any(_mod_remainder(list(coefficients), divisor, p)):
                return False
    return True


def _integer_coefficients(poly, what, number):
    """The coefficients of a polynomial in the single variable 0, from degree 0 up, which must be integers."""
    if not poly:
        return []
    out = [0] * (max(len(m) for m in poly) + 1)
    for m, c in poly.items():
        if c.denominator != 1:
            raise CircuitError(number, f"{what} has the coefficient {c}, which is not an integer")
        out[len(m)] = int(c)
    return out


def _field_line(line, number):
    """The field of a line field GF(p)[x]/(g)."""
    match = FIELD_LINE.fullmatch(line)
    if not match:
        raise CircuitError(number, "a field line reads field GF(p)[x]/(g) for a prime p and a monic polynomial g in x")
    p = int(match["p"])
    if not _is_prime(p):
        raise CircuitError(number, f"{p} is not a prime")
    text = match["modulus"].strip(" \t")
    try:
        poly = polynomial(text, ["x"], what="the variable x")
    except (ValueError, TooLarge) as error:
        raise CircuitError(number, f"the modulus: {error}") from None
    coefficients = _integer_coefficients(poly, "the modulus", number)
    if len(coefficients) < 3:
        raise CircuitError(number, "the modulus has degree at least 2; over a prime field, write constants as integers")
    if coefficients[-1] != 1 or any(not 0 <= c < p for c in coefficients):
        raise CircuitError(number, f"the modulus is monic, with coefficients from 0 to {p - 1}")
    found = _irreducible(coefficients, p)
    if found is False:
        raise CircuitError(number, f"the modulus {text} is reducible modulo {p}")
    if found is None:
        raise CircuitError(number, f"the modulus {text} has too many possible factors to test")
    return FiniteField(p, tuple(coefficients), text)


def finite_field(characteristic, modulus):
    """The finite field GF(p)[x]/(g) of a prime p and a modulus written in x, checked as a field line is."""
    return _field_line(f"field GF({characteristic})[x]/({modulus})", None)


def _field_element(line, number, field):
    """The name and element of a line constant name = gf(f) over the declared field."""
    match = FIELD_CONSTANT.fullmatch(line)
    if not match:
        raise CircuitError(number, "a field constant reads constant name = gf(f) for a polynomial f in x")
    if field is None:
        raise CircuitError(number, "declare the field on a field line before its elements")
    if not isinstance(field, FiniteField):
        raise CircuitError(number, "declare a finite field on a line field GF(p)[x]/(g) before its elements")
    name, text = match["name"], match["element"].strip(" \t")
    try:
        poly = polynomial(text, ["x"], what="the variable x")
    except (ValueError, TooLarge) as error:
        raise CircuitError(number, f"the element {name}: {error}") from None
    coefficients = _integer_coefficients(poly, f"the element {name}", number)
    p = field.characteristic
    if len(coefficients) > field.degree or any(not 0 <= c < p for c in coefficients):
        raise CircuitError(number, f"write the element {name} reduced, of degree below {field.degree} with "
                                   f"coefficients from 1 to {p - 1}")
    if len(coefficients) < 2:
        raise CircuitError(number, f"the element {name} lies in the prime field; write it as an integer")
    return name, FieldElement(name, text, tuple(coefficients))


def field_normal_form(poly, field):
    """A polynomial in the inputs and the variable of the field, with the powers of the variable reduced modulo the
    modulus and, over a finite field, every coefficient reduced modulo p to an integer from 1 to p - 1."""
    p, modulus, degree, x = field.characteristic, field.modulus, field.degree, field.variable
    poly, out = dict(poly), {}
    while poly:
        m, c = poly.popitem()
        if p and c.denominator % p == 0:
            raise ValueError(f"the coefficient {c} divides by the characteristic {p}")
        if m.count(x) >= degree:
            rest = list(m)
            for _ in range(degree):
                rest.remove(x)
            for k, a in enumerate(modulus[:-1]):
                if a:
                    key = tuple(sorted(rest + [x] * k))
                    poly[key] = poly.get(key, 0) - c * a
            continue
        value = (out.get(m, 0) + c.numerator * pow(c.denominator, -1, p)) % p if p else out.get(m, 0) + c
        if value:
            out[m] = Fraction(value)
        else:
            out.pop(m, None)
    return out


def _cyclotomic_line(line, number):
    """The field of a line field Q(zeta_N)."""
    match = CYCLOTOMIC_LINE.fullmatch(line)
    if not match:
        raise CircuitError(number, "a cyclotomic field line reads field Q(zeta_N) for an integer N")
    n = int(match["n"])
    if match["n"].startswith("0") or not 3 <= n <= CYCLOTOMIC_ORDER:
        raise CircuitError(number, f"the order N of Q(zeta_N) lies between 3 and {CYCLOTOMIC_ORDER}, since Q(zeta_1) "
                                   f"and Q(zeta_2) are the rationals")
    return cyclotomic_field(n)


def _cyclotomic_element(line, number, field):
    """The name and element of a line constant name = element(f) over the declared cyclotomic field."""
    match = ELEMENT_CONSTANT.fullmatch(line)
    if not match:
        raise CircuitError(number, "an element of a cyclotomic field reads constant name = element(f) for a polynomial "
                                   "f in z")
    if not isinstance(field, CyclotomicField):
        raise CircuitError(number, "declare a cyclotomic field on a line field Q(zeta_N) before its elements")
    name, text = match["name"], match["element"].strip(" \t")
    try:
        poly = polynomial(text, ["z"], what="the variable z")
    except (ValueError, TooLarge) as error:
        raise CircuitError(number, f"the element {name}: {error}") from None
    coefficients = [Fraction(0)] * (max((len(m) for m in poly), default=0) + 1)
    for m, c in poly.items():
        coefficients[len(m)] = c
    if len(coefficients) > field.degree:
        raise CircuitError(number, f"write the element {name} reduced, of degree below {field.degree}, the degree of "
                                   f"Φ_{field.order}")
    if len(coefficients) < 2:
        raise CircuitError(number, f"the element {name} is rational; declare it by its value")
    return name, FieldElement(name, text, tuple(coefficients))


def cyclotomic_normal_form(poly):
    """A polynomial in the inputs and the roots of unity of cyclotomic fields, with every root of unity written as a
    power of a primitive L-th root for the least common multiple L of their orders, reduced modulo Φ_L. Two values
    of circuits over different cyclotomic fields are compared in this common field."""
    orders = sorted({i - ZETA_BASE for m in poly for i in m if ZETA_BASE < i < FIELD_VARIABLE})
    if not orders:
        return poly
    common = 1
    for n in orders:
        common = common * n // gcd(common, n)
    field = cyclotomic_field(common)
    lifted = {}
    for m, c in poly.items():
        key = []
        for i in m:
            if ZETA_BASE < i < FIELD_VARIABLE:
                key += [field.variable] * (common // (i - ZETA_BASE))
            else:
                key.append(i)
        key = tuple(sorted(key))
        lifted[key] = lifted.get(key, 0) + c
    return field_normal_form({m: c for m, c in lifted.items() if c}, field)


def check_field(program, domain):
    """Check the field line of a program against the domain record that the circuit's instance fixes for the base
    ring, or None: the domain must be the finite field of the same characteristic and modulus, and a circuit over a
    cyclotomic field computes over the complex numbers, which a fixed domain must be."""
    if program.field is None:
        return
    field = program.field
    if isinstance(field, CyclotomicField):
        if isinstance(domain, dict) and domain.get("slug") != "complex-numbers":
            raise CircuitError(None, f"the circuit has constants in {field}, complex numbers, and its instance fixes "
                                     f"{domain['id']} for the base ring")
        return
    if not isinstance(domain, dict) or domain.get("type") != "finite-field":
        raise CircuitError(None, f"the circuit computes over {field}, and its instance fixes no finite field for the "
                                 f"base ring")
    q = field.characteristic ** field.degree
    if domain.get("characteristic") != field.characteristic or domain.get("cardinality") != q:
        raise CircuitError(None, f"the circuit computes over {field}, which has {q} elements, and its instance fixes "
                                 f"{domain['id']}, which has {domain.get('cardinality')}")
    try:
        modulus = finite_field(field.characteristic, domain.get("modulus", "")).modulus
    except CircuitError:
        modulus = None
    if modulus != field.modulus:
        raise CircuitError(None, f"the circuit computes over {field}, and {domain['id']} is presented by the modulus "
                                 f"{domain.get('modulus')}")


def _check_constants(entry, constants):
    """Reject constants where the format has another spelling: as factors, divisors, and dividends, and as the only
    terms of a line, which would compute a constant from constants alone. An algebraic constant may also stand first
    in a product with a sign alone, which scales the other factor by it, and so may an element of a finite field.
    Return the line, marked as a scaling when it is one."""
    number = entry.number
    if (entry.is_product or entry.is_quotient) and all(name in constants for name in entry.operands()):
        raise CircuitError(number, "the line computes a constant from constants alone; declare its value on a "
                                   "constant line")
    algebraic = {name for name, c in constants.items() if isinstance(c, (Algebraic, FieldElement))}
    if entry.is_product:
        x, y = entry.factors
        if y in algebraic:
            raise CircuitError(number, f"write the constant first, as {y} * {x}")
        if x in algebraic:
            if abs(entry.coefficient) != 1:
                raise CircuitError(number, f"a product with the constant {x} takes a sign alone; declare the scaled "
                                           f"constant on a constant line")
            return replace(entry, scaling=True)
        if x in constants or y in constants:
            name, other = (x, y) if x in constants else (y, x)
            raise CircuitError(number, f"the factor {name} is a constant; write the product as the term "
                                       f"{spelling(constants[name] * entry.coefficient, other)}")
    elif entry.is_quotient:
        x, y = entry.args
        if y in algebraic:
            raise CircuitError(number, f"the divisor {y} is a constant; declare its reciprocal on a constant line and "
                                       f"multiply by it")
        if x in algebraic:
            raise CircuitError(number, f"the dividend {x} is a constant; write the reciprocal 1 / {y} and multiply it "
                                       f"by {x}")
        if y in constants:
            raise CircuitError(number, f"the divisor {y} is a constant; write the quotient as the term "
                                       f"{spelling(1 / constants[y], x)}")
        if x in constants:
            scale = "" if constants[x] == 1 else " and scale it on another line"
            raise CircuitError(number, f"the dividend {x} is a constant; write the reciprocal 1 / {y}{scale}")
    elif entry.is_reciprocal:
        if entry.args[0] in constants:
            raise CircuitError(number, f"1 / {entry.args[0]} is a constant; declare its value on a constant line")
    elif entry.is_fma:
        for name in entry.args[:2]:
            if name in constants:
                raise CircuitError(number, f"the factor {name} is a constant, and fma(x, y, w) multiplies two values "
                                           f"that depend on the inputs; write the weighted sum as a combination")
    elif all(name in constants for _, name in entry.terms):
        raise CircuitError(number, "the line computes a constant from constants alone; declare its value on a "
                                   "constant line")
    return entry


def parse(text):
    """Parse a circuit file strictly and check its names, raising CircuitError with the line number."""
    if not isinstance(text, str):
        raise CircuitError(None, "a circuit file must be text")
    source = text.split("\n")
    if source and source[-1] == "":
        source.pop()
    inputs, input_lines, outputs, output_line, lines = [], [], None, None, []
    constants, constant_lines, values, algebraic, elements = {}, {}, {}, {}, {}
    field, field_line = None, None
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
        if FIELD_START.match(line) or CYCLOTOMIC_START.match(line):
            if field is not None:
                raise CircuitError(number, f"a second field line; the first is line {field_line}")
            if not inputs or constants or outputs is not None or lines:
                raise CircuitError(number, "the field line follows the input lines and comes before the constant lines")
            reader = _field_line if FIELD_START.match(line) else _cyclotomic_line
            field, field_line = reader(line, number), number
            continue
        if ALGEBRAIC_HEAD.match(line) or FIELD_HEAD.match(line) or ELEMENT_HEAD.match(line):
            # the polynomial and the decimal approximation of an algebraic constant have tokens of their own
            tokens = _tokens(line.split("(", 1)[0], number)
        else:
            tokens = _tokens(line, number)
        head = tokens[0]
        if head == ("name", "constant"):
            if not inputs:
                raise CircuitError(number, "constant lines follow the input lines")
            if outputs is not None or lines:
                raise CircuitError(number, "constant lines come before the output line and the assignments")
            if len(tokens) > 3 and tokens[3] == ("name", "element"):
                name, value = _cyclotomic_element(line, number, field)
                if name in RESERVED:
                    raise CircuitError(number, f"{name} is a reserved word")
                if name in defined:
                    raise CircuitError(number, f"{name} is already defined on line {defined[name]}")
                key = ("element", value.coefficients)
                elements[name] = value
            elif len(tokens) > 3 and tokens[3] == ("name", "gf"):
                if isinstance(field, CyclotomicField):
                    raise CircuitError(number, "an element of a cyclotomic field reads constant name = element(f)")
                name, value = _field_element(line, number, field)
                if name in RESERVED:
                    raise CircuitError(number, f"{name} is a reserved word")
                if name in defined:
                    raise CircuitError(number, f"{name} is already defined on line {defined[name]}")
                key = ("gf", value.coefficients)
                elements[name] = value
            elif len(tokens) > 3 and tokens[3] == ("name", "root"):
                if field is not None:
                    raise CircuitError(number, f"a circuit over {field} has no algebraic constants beside its elements")
                match = ALGEBRAIC_LINE.fullmatch(line)
                name = match["name"] if match else tokens[1][1]
                if name in RESERVED:
                    raise CircuitError(number, f"{name} is a reserved word")
                if name in defined:
                    raise CircuitError(number, f"{name} is already defined on line {defined[name]}")
                value = _algebraic(line, number, algebraic)
                key = ("algebraic", value.identity)
                algebraic[name] = value
            else:
                name, value = _constant(tokens, number)
                if name in RESERVED:
                    raise CircuitError(number, f"{name} is a reserved word")
                if name in defined:
                    raise CircuitError(number, f"{name} is already defined on line {defined[name]}")
                key = value
            if key in values:
                raise CircuitError(number, f"the constant {values[key]} on line {constant_lines[values[key]]} "
                                           f"already has the value {value}")
            defined[name] = constant_lines[name] = number
            constants[name], values[key] = value, name
            continue
        if head in (("name", "input"), ("name", "output")):
            names = [value for kind, value in tokens[1:]]
            if not names or any(kind != "name" for kind, _ in tokens[1:]):
                raise CircuitError(number, f"an {head[1]} line lists names separated by spaces")
            if head[1] == "input":
                if outputs is not None or lines:
                    raise CircuitError(number, "input lines come before the output line and the assignments")
                if constants:
                    raise CircuitError(number, "input lines come before the constant lines")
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
        operation = _operation(tokens[2:], number)
        if operation:
            entry = Line(number, name, line, operation=operation[0], args=operation[1])
        else:
            terms, factors, coefficient = _expression(tokens[2:], number)
            entry = Line(number, name, line, terms, factors, coefficient)
        for operand in entry.operands():
            if operand in RESERVED:
                raise CircuitError(number, f"{operand} is a reserved word")
            if operand not in defined:
                raise CircuitError(number, f"{operand} is used before it is defined")
        entry = _check_constants(entry, constants)
        if field is not None and entry.divides:
            raise CircuitError(number, f"a circuit over {field} has no divisions, which its exact evaluation does "
                                       f"not cover")
        defined[name] = number
        lines.append(entry)
    if not inputs:
        raise CircuitError(None, "a circuit file needs at least one input line")
    if outputs is None:
        raise CircuitError(None, "a circuit file needs an output line")
    for name in outputs:
        if name not in defined:
            raise CircuitError(output_line, f"the output {name} is never defined")
    return Program(inputs, outputs, lines, input_lines, output_line, source, constants, constant_lines, algebraic,
                   elements, field)


def divides(program):
    """Whether the program divides by a wire, in a quotient or a reciprocal."""
    return any(line.divides for line in program.lines)


def fused_lines(program):
    """The fused multiply-add lines of a program."""
    return [line for line in program.lines if line.is_fma]


def check_fused_tag(program, tagged):
    """Compare the tag fused_multiply_add of a circuit record with its program: the tag is true exactly when the
    program has an fma line, whose two factors the format requires to depend on the inputs."""
    found = fused_lines(program)
    if tagged and not found:
        raise CircuitError(None, "fused_multiply_add is true, and the program has no fma line")
    if not tagged and found:
        raise CircuitError(found[0].number, "fused_multiply_add is false, and this line is an fma gate")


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
    quotients: int = 0
    reciprocals: int = 0
    fused: int = 0
    cache: dict = field(default_factory=dict, repr=False)

    @property
    def additions_and_subtractions(self):
        return self.additions + self.subtractions

    @property
    def divisions(self):
        return self.quotients + self.reciprocals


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


def _degree_sum(*degrees):
    return None if None in degrees else sum(degrees)


def _degree_max(*degrees):
    return None if None in degrees else max(degrees)


def analyze(program):
    """Count the operations of a parsed program and classify every name.

    A combination of k terms costs k - 1 additions and subtractions and one scalar multiplication for each coefficient
    other than 1 and -1, and a product costs one product and, for a coefficient other than 1 and -1, one scalar
    multiplication. A sign is free where a subtraction or a scaling absorbs it, so a negation is counted only for a
    line whose coefficients all equal -1. A copy y = x costs nothing. A scaling c * x by an algebraic constant, with
    either sign, costs one scalar multiplication. A fused multiply-add costs one product and one addition, which it
    performs in one step, and quotients and reciprocals are counted apart. Constants have depth 0 and degree 0, and a
    value that divides has no degree.
    """
    depths, arguments, degrees = {}, {}, {}
    for index, group in enumerate(program.inputs):
        for name in group:
            depths[name], arguments[name], degrees[name] = 0, frozenset({index}), 1
    for name in program.constants:
        depths[name], arguments[name], degrees[name] = 0, frozenset(), 0
    uses = Counter()
    counts = Counter()
    stages = {name: arguments[name] for name in arguments if name not in program.constants}
    separated = len(program.inputs) == 2 and not program.constants
    for line in program.lines:
        operands = line.operands()
        uses.update(operands)
        arguments[line.name] = frozenset().union(*(arguments[n] for n in operands))
        if line.operation:
            separated = False
            stages[line.name] = None
            depths[line.name] = max(depths[n] for n in operands) + 1
            if line.is_fma:
                x, y, w = line.args
                counts["products"] += 1
                counts["additions"] += 1
                counts["fused"] += 1
                degrees[line.name] = _degree_max(_degree_sum(degrees[x], degrees[y]), degrees[w])
            else:
                counts["quotients" if line.is_quotient else "reciprocals"] += 1
                degrees[line.name] = None
            continue
        if line.is_scaling:
            # a scaling c * x multiplies by the constant c, and its sign is part of the scalar
            x, y = line.factors
            counts["scalar_multiplications"] += 1
            depths[line.name] = depths[y] + 1
            degrees[line.name] = degrees[y]
            separated = False
            stages[line.name] = None
            continue
        if line.is_product:
            x, y = line.factors
            counts["products"] += 1
            if abs(line.coefficient) != 1:
                counts["scalar_multiplications"] += 1
            elif line.coefficient == -1:
                counts["negations"] += 1
            depths[line.name] = max(depths[x], depths[y]) + 1
            degrees[line.name] = _degree_sum(degrees[x], degrees[y])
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
        degrees[line.name] = _degree_max(*(degrees[n] for _, n in line.terms))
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
                    separated, unused, counts["quotients"], counts["reciprocals"], counts["fused"])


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
    """Every denominator of a coefficient or a constant in the program."""
    out = {c.denominator for c in program.rational_constants().values() if c.denominator != 1}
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


# Polynomials map each monomial, the sorted tuple of the numbers of its input coordinates with repetition, to a nonzero
# coefficient, a Fraction over the rationals or an integer from 0 to p - 1 modulo a prime p. Monomials are ordered by
# degree and then lexicographically with the first coordinate largest, which is a monomial order.

ONE = {(): Fraction(1)}


def _order(m):
    return len(m), tuple(-i for i in m)


def _lead(poly):
    return max(poly, key=_order)


def _monomial_divides(a, b):
    """Whether the monomial a divides the monomial b, both sorted tuples."""
    i = 0
    for x in b:
        if i < len(a) and a[i] == x:
            i += 1
        elif i < len(a) and a[i] < x:
            return False
    return i == len(a)


def _monomial_quotient(b, a):
    out = list(b)
    for x in a:
        out.remove(x)
    return tuple(out)


def _monomial_lcm(a, b):
    return tuple(sorted((Counter(a) | Counter(b)).elements()))


class _Budget:
    """A count of operations on terms that raises TooLarge once it runs out."""

    def __init__(self, limit):
        self.limit, self.left = limit, limit

    def spend(self, n):
        self.left -= n
        if self.left < 0:
            raise TooLarge(f"the expansion exceeds {self.limit} term operations")


def _field(c, modulus):
    return c % modulus if modulus else c


def _inverse(c, modulus):
    return pow(c, -1, modulus) if modulus else 1 / Fraction(c)


def _combine(pairs, budget, modulus=0):
    """The sum of c * poly over the pairs (c, poly)."""
    out = {}
    for c, poly in pairs:
        budget.spend(len(poly))
        for m, v in poly.items():
            out[m] = _field(out.get(m, 0) + c * v, modulus)
    return {m: v for m, v in out.items() if v}


def _multiply(left, right, budget, modulus=0):
    budget.spend(len(left) * len(right))
    out = {}
    for m1, a in left.items():
        for m2, b in right.items():
            m = tuple(sorted(m1 + m2))
            out[m] = _field(out.get(m, 0) + a * b, modulus)
    return {m: v for m, v in out.items() if v}


def _exact_quotient(f, g, budget):
    """The polynomial q with f = q g, or None when g does not divide f. Division by the single polynomial g leaves the
    remainder 0 exactly when g divides f, since g alone is a Groebner basis of the ideal it generates."""
    lg, cg = _lead(g), g[_lead(g)]
    rest, quotient = dict(f), {}
    while rest:
        m = _lead(rest)
        if not _monomial_divides(lg, m):
            return None
        shift, c = _monomial_quotient(m, lg), rest[m] / cg
        quotient[shift] = c
        budget.spend(len(g))
        for mg, v in g.items():
            key = tuple(sorted(shift + mg))
            value = rest.get(key, 0) - c * v
            if value:
                rest[key] = value
            else:
                rest.pop(key, None)
    return quotient


def _normalize(num, den, budget):
    """A fraction of polynomials with a monic denominator, cancelled when one part divides the other."""
    if not num:
        return {}, ONE
    if den is ONE:
        return num, ONE
    if len(den) == 1 and () in den:
        return _combine([(1 / den[()], num)], budget), ONE
    c = den[_lead(den)]
    if c != 1:
        num, den = _combine([(1 / c, num)], budget), _combine([(1 / c, den)], budget)
    whole = _exact_quotient(num, den, budget)
    if whole is not None:
        return whole, ONE
    if set(num) != {()}:
        part = _exact_quotient(den, num, budget)
        if part is not None:
            # num divides den, so the fraction is 1 / part, normalized again to a monic denominator
            return _normalize({(): Fraction(1)}, part, budget)
    return num, den


def _sum(terms, budget):
    """The sum of c * (num / den) over the terms (c, (num, den)), over the product of the distinct denominators."""
    dens = []
    for _, (_, den) in terms:
        if den is not ONE and all(den != d for d in dens):
            dens.append(den)
    if not dens:
        return _combine([(c, num) for c, (num, _) in terms], budget), ONE
    common = dens[0]
    for den in dens[1:]:
        common = _multiply(common, den, budget)
    parts = []
    for c, (num, den) in terms:
        factor = ONE
        for other in dens:
            if other is not den and other != den:
                factor = _multiply(factor, other, budget)
        parts.append((c, _multiply(num, factor, budget)))
    return _normalize(_combine(parts, budget), common, budget)


def _times(left, right, budget):
    (n1, d1), (n2, d2) = left, right
    den = d2 if d1 is ONE else d1 if d2 is ONE else _multiply(d1, d2, budget)
    return _normalize(_multiply(n1, n2, budget), den, budget)


def rational_values(program, limit=EVALUATION_TERMS):
    """The value of every name of a program as a rational function over the rationals in the input coordinates,
    numbered in input order: a pair (numerator, denominator) of polynomials, whose denominator is ONE for a polynomial.
    An algebraic constant is the variable of its index, and every value is reduced to its normal form modulo the
    relations of the constants. Over a finite field, the variable of the field is FIELD_VARIABLE, and every value is
    reduced modulo the modulus and the characteristic. A division by a value that is zero as a rational function, or
    that bounds on the constants do not show to be nonzero, raises CircuitError at its line."""
    if len(program.lines) > EVALUATION_LINES:
        raise TooLarge(f"the program has more than {EVALUATION_LINES} lines")
    values, budget = {}, _Budget(limit)
    for index, name in enumerate(program.input_names()):
        values[name] = ({(index,): Fraction(1)}, ONE)
    for name, c in program.constants.items():
        if isinstance(c, Algebraic):
            values[name] = ({(c.index,): Fraction(1)}, ONE)
        elif isinstance(c, FieldElement):
            values[name] = ({(program.field.variable,) * k: Fraction(a) for k, a in enumerate(c.coefficients) if a},
                            ONE)
        else:
            values[name] = ({(): c}, ONE)
    algebraic = bool(program.algebraic)
    for line in program.lines:
        if line.is_product:
            num, den = _times(values[line.factors[0]], values[line.factors[1]], budget)
            if line.coefficient != 1:
                num = _combine([(line.coefficient, num)], budget)
            values[line.name] = (num, den)
        elif line.is_fma:
            x, y, w = (values[n] for n in line.args)
            values[line.name] = _sum([(1, _times(x, y, budget)), (1, w)], budget)
        elif line.divides:
            num, den = (ONE, ONE) if line.is_reciprocal else values[line.args[0]]
            divisor = values[line.args[-1]]
            if not divisor[0]:
                raise CircuitError(line.number, f"the divisor {line.args[-1]} is zero as a rational function")
            if algebraic and not _nonzero(divisor[0]):
                raise CircuitError(line.number, f"the bounds on the algebraic constants do not show that the divisor "
                                                f"{line.args[-1]} is nonzero")
            values[line.name] = _times((num, den), (divisor[1], divisor[0]), budget)
        else:
            values[line.name] = _sum([(c, values[n]) for c, n in line.terms], budget)
        if algebraic:
            num, den = values[line.name]
            values[line.name] = (constant_normal_form(num), den if den is ONE else constant_normal_form(den))
        if program.field is not None:
            try:
                values[line.name] = (field_normal_form(values[line.name][0], program.field), ONE)
            except ValueError as error:
                raise CircuitError(line.number, str(error)) from None
    return values


def evaluate_rational(program, limit=EVALUATION_TERMS):
    """The output coordinates of a program as rational functions, pairs (numerator, denominator) of polynomials."""
    values = rational_values(program, limit)
    return [values[name] for name in program.outputs]


def evaluate(program, limit=EVALUATION_TERMS):
    """The output coordinates of a program that does not divide as polynomials over the rationals in its input
    coordinates, numbered in input order. A polynomial maps each monomial, the sorted tuple of the numbers of its input
    coordinates with repetition, to a nonzero Fraction."""
    if divides(program):
        raise CircuitError(None, "the program divides, so its outputs are rational functions; use evaluate_rational")
    return [num for num, _ in evaluate_rational(program, limit)]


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


# Polynomial equations on the inputs, which a circuit record states for its input domain and its nonvanishing
# hypothesis, and their Groebner bases

POLYNOMIAL_TOKEN = re.compile(r"\s*(?:(?P<name>[A-Za-z][A-Za-z0-9_]*)|(?P<number>[0-9]+)|(?P<op>[-+*/^()]))")


def polynomial(text, names, limit=EVALUATION_TERMS, what="an input of the circuit file"):
    """A polynomial written with integers, the given names of input coordinates, the signs + and -, the operators
    +, -, *, ^ with a nonnegative integer exponent, / by a positive integer, and parentheses. The words what describe
    the names in an error."""
    tokens, position = [], 0
    while position < len(text):
        match = POLYNOMIAL_TOKEN.match(text, position)
        if not match or match.end() == position:
            rest = text[position:].strip()
            if not rest:
                break
            raise ValueError(f"unexpected character {rest[0]!r}")
        tokens.append((match.lastgroup, match.group(match.lastgroup)))
        position = match.end()
    index = {name: k for k, name in enumerate(names)}
    budget, at = _Budget(limit), [0]

    def peek():
        return tokens[at[0]] if at[0] < len(tokens) else (None, None)

    def take():
        token = peek()
        at[0] += 1
        return token

    def integer(token, what):
        if token[0] != "number" or (len(token[1]) > 1 and token[1][0] == "0") or len(token[1]) > 40:
            raise ValueError(f"expected {what}")
        return int(token[1])

    def atom():
        kind, value = take()
        if kind == "number":
            return {(): Fraction(integer((kind, value), "a number"))} if int(value) else {}
        if kind == "name":
            if value not in index:
                raise ValueError(f"{value} is not {what}")
            return {(index[value],): Fraction(1)}
        if (kind, value) == ("op", "("):
            inner = expression()
            if take() != ("op", ")"):
                raise ValueError("expected )")
            return inner
        raise ValueError("expected a number, an input, or (")

    def power():
        base = atom()
        if peek() == ("op", "^"):
            take()
            n = integer(take(), "an integer exponent")
            if n > RECORD_EXPONENT:
                raise ValueError(f"an exponent above {RECORD_EXPONENT}")
            out = dict(ONE)
            for _ in range(n):
                out = _multiply(out, base, budget)
            return out
        return base

    def term():
        out = power()
        while peek() in (("op", "*"), ("op", "/")):
            if take() == ("op", "*"):
                out = _multiply(out, power(), budget)
            else:
                n = integer(take(), "a positive integer after /")
                if n == 0:
                    raise ValueError("a division by zero")
                out = _combine([(Fraction(1, n), out)], budget)
        return out

    def expression():
        sign = 1
        if peek() in (("op", "-"), ("op", "+")):
            sign = -1 if take() == ("op", "-") else 1
        out = _combine([(sign, term())], budget)
        while peek() in (("op", "+"), ("op", "-")):
            sign = 1 if take() == ("op", "+") else -1
            out = _combine([(1, out), (sign, term())], budget)
        return out

    out = expression()
    if at[0] != len(tokens):
        raise ValueError(f"unexpected {peek()[1]!r}")
    return out


def equation(text, names):
    """The polynomial p - q of an equation p = q between polynomials in the given names."""
    sides = text.split("=")
    if len(sides) != 2:
        raise ValueError("an equation has exactly one =")
    return _combine([(1, polynomial(sides[0], names)), (-1, polynomial(sides[1], names))], _Budget(EVALUATION_TERMS))


def record_polynomials(program, texts, kind):
    """The polynomials of a list of equations (kind "equation") or polynomials (kind "polynomial") in the input names
    of a program, each nonconstant."""
    if len(texts) > RECORD_POLYNOMIALS:
        raise CircuitError(None, f"more than {RECORD_POLYNOMIALS} {kind}s")
    out = []
    for k, text in enumerate(texts, 1):
        try:
            poly = (equation if kind == "equation" else polynomial)(text, program.input_names())
        except (ValueError, TooLarge) as error:
            raise CircuitError(None, f"{kind} {k}: {error}") from None
        if not poly or set(poly) == {()}:
            raise CircuitError(None, f"{kind} {k} is constant")
        out.append(poly)
    return out


def _reduce_by(poly, basis, budget, modulus=0):
    """The remainder of a polynomial on division by a list of monic polynomials, reducing every term."""
    leads = [_lead(g) for g in basis]
    rest, remainder = dict(poly), {}
    while rest:
        m = _lead(rest)
        c = rest.pop(m)
        for g, lg in zip(basis, leads):
            if _monomial_divides(lg, m):
                shift = _monomial_quotient(m, lg)
                budget.spend(len(g))
                for mg, v in g.items():
                    if mg == lg:
                        continue
                    key = tuple(sorted(shift + mg))
                    value = _field(rest.get(key, 0) - c * v, modulus)
                    if value:
                        rest[key] = value
                    else:
                        rest.pop(key, None)
                break
        else:
            remainder[m] = c
    return remainder


def _monic(poly, modulus):
    c = _inverse(poly[_lead(poly)], modulus)
    return {m: _field(v * c, modulus) for m, v in poly.items()}


def groebner(polys, modulus=0, limit=EVALUATION_TERMS):
    """A Groebner basis of the ideal that the polynomials generate, over the rationals or modulo a prime, by
    Buchberger's algorithm, skipping pairs whose leading monomials are coprime."""
    budget = _Budget(limit)
    basis = [_monic(f, modulus) for f in polys if f]
    pairs = [(i, j) for j in range(len(basis)) for i in range(j)]
    while pairs:
        i, j = pairs.pop()
        a, b = _lead(basis[i]), _lead(basis[j])
        if not set(a) & set(b):
            continue
        lcm = _monomial_lcm(a, b)
        left = {tuple(sorted(_monomial_quotient(lcm, a) + m)): v for m, v in basis[i].items()}
        right = {tuple(sorted(_monomial_quotient(lcm, b) + m)): v for m, v in basis[j].items()}
        s = _reduce_by(_combine([(1, left), (-1, right)], budget, modulus), basis, budget, modulus)
        if s:
            basis.append(_monic(s, modulus))
            pairs.extend((k, len(basis) - 1) for k in range(len(basis) - 1))
    return basis


def disagreements(left, right, modulus=0, domain=(), labels=None, limit=EVALUATION_TERMS):
    """The output positions at which two lists of rational functions (numerator, denominator) differ, comparing
    n1 d2 - n2 d1 with zero after reducing it modulo a prime and modulo the ideal of the domain polynomials. A zero
    remainder modulo a Groebner basis proves that the difference lies in the ideal, so that the two outputs agree
    wherever the domain equations hold and the denominators do not vanish."""
    budget = _Budget(limit)
    basis = groebner(reduce(list(domain), modulus), modulus, limit) if domain else None
    out = []
    for k, ((n1, d1), (n2, d2)) in enumerate(zip(left, right, strict=True)):
        if d1 == d2:
            diff = _combine([(1, n1), (-1, n2)], budget)
        else:
            diff = _combine([(1, _multiply(n1, d2, budget)), (-1, _multiply(n2, d1, budget))], budget)
        diff = reduce([cyclotomic_normal_form(constant_normal_form(diff))], modulus)[0]
        if basis is not None:
            diff = _reduce_by(diff, basis, budget, modulus)
        if diff:
            out.append(labels[k] if labels else k)
    return out


def unit_sphere(program):
    """The polynomial whose zeros are the inputs of a program of one argument with squared norm 1."""
    poly = {(i, i): Fraction(1) for i in range(len(program.input_names()))}
    poly[()] = Fraction(-1)
    return poly


def is_unit_sphere(program, domain):
    """Whether the domain equations of a program of one argument state exactly that the squared norm is 1."""
    if len(program.inputs) != 1 or len(domain) != 1:
        return False
    poly, sphere = domain[0], unit_sphere(program)
    if set(poly) != set(sphere):
        return False
    c = poly[()] / sphere[()]
    return all(poly[m] == c * v for m, v in sphere.items())


def check_divisors(program, values, hypotheses, domain=(), limit=EVALUATION_TERMS):
    """Check that a nonvanishing hypothesis makes every division of a program defined. The numerator of each divisor
    must be a nonzero constant times a product of powers of the hypothesis polynomials, each of which must divide some
    divisor, and no divisor may vanish identically on the input domain. Since every denominator of the evaluation is a
    product of earlier divisors, the divisions are then defined at every input where the polynomials and the constants
    are invertible. Return the primes that divide the numerators of the constants, which the caller must find
    invertible in the base ring."""
    budget, used, primes = _Budget(limit), set(), set()
    basis = groebner(domain, 0, limit) if domain else None
    for line in program.lines:
        if not line.divides:
            continue
        rest = values[line.args[-1]][0]
        for k, factor in enumerate(hypotheses):
            while any(i < SYMBOL_BASE for m in rest for i in m):
                quotient = _exact_quotient(rest, factor, budget)
                if quotient is None:
                    break
                rest = quotient
                used.add(k)
        if any(i < SYMBOL_BASE for m in rest for i in m) or (set(rest) != {()} and not _nonzero(rest)):
            raise CircuitError(line.number, f"the nonvanishing hypothesis does not make the divisor "
                                            f"{line.args[-1]} invertible")
        if basis is not None and not _reduce_by(values[line.args[-1]][0], basis, budget):
            raise CircuitError(line.number, f"the divisor {line.args[-1]} vanishes on the whole input domain")
        content = 0
        for c in rest.values():
            content = gcd(content, c.numerator)
        primes |= prime_factors(abs(content))
    for k in range(len(hypotheses)):
        if k not in used:
            raise CircuitError(None, f"nonvanishing polynomial {k + 1} divides no divisor of the program")
    return primes


def wire_degrees(program, analysis, limit=EVALUATION_TERMS):
    """The degree of every name of a program that does not divide, read from its polynomial after cancellation, with
    -1 for the zero polynomial; computed once for each analysis."""
    if "degrees" not in analysis.cache:
        try:
            values = rational_values(program, limit)
        except TooLarge as error:
            raise CircuitError(None, f"the degrees of the wires need the exact evaluation, and {error}") from None
        analysis.cache["degrees"] = {name: max((sum(i < INPUT_LIMIT for i in m) for m in num), default=-1)
                                     for name, (num, _) in values.items()}
    return analysis.cache["degrees"]


# counting rules for pinned versions of the models and measures that state their rules in words
MODEL_RULES = {
    ("MOD000001", 1, "bilinear-algorithms"): "bilinear",
    ("MOD000003", 1, "separated-dyadic-circuits"): "dyadic-separated",
    ("MOD000004", 1, "dyadic-straight-line-programs"): "dyadic",
    ("MOD000005", 1, "affine-factor-dyadic-programs"): "dyadic-affine",
    ("MOD000006", 1, "unit-sphere-affine-factor-dyadic-programs"): "dyadic-unit-affine",
    ("MOD000007", 1, "unit-sphere-quadratic-dyadic-programs"): "dyadic-unit-quadratic",
    ("MOD000008", 1, "dyadic-straight-line-programs-with-divisions"): "dyadic-divisions",
    ("MOD000009", 1, "straight-line-programs"): "operations",
    ("MOD000011", 1, "straight-line-programs-counted-signs"): "operations-with-signs",
    ("MOD000012", 1, "quadratic-algorithms"): "quadratic",
    ("MOD000013", 1, "nonscalar-programs-with-divisions"): "nonscalar",
}
MEASURE_RULES = {
    ("MEAS000001", 1, "tensor-rank"): "products",
    ("MEAS000003", 1, "products"): "products",
    ("MEAS000004", 1, "additions"): "additions",
    ("MEAS000006", 1, "total-operations"): "total",
    ("MEAS000006", 2, "total-operations"): "total-and-divisions",
    ("MEAS000007", 1, "total-operations-with-divisions"): "total-with-divisions",
    ("MEAS000008", 1, "nonscalar-operations"): "nonscalar",
    ("MEAS000008", 2, "nonscalar-operations"): "nonscalar-and-reciprocals",
}
DYADIC_FORMS = frozenset({"dyadic", "dyadic-separated", "dyadic-affine", "dyadic-unit-affine", "dyadic-unit-quadratic",
                          "dyadic-divisions"})
# the constants that each form supplies: any constant, only the constant 1, or none when a form is absent
CONSTANTS = {"operations": "any", "nonscalar": "any", "dyadic-unit-affine": "one", "dyadic-unit-quadratic": "one"}
# forms whose correctness is required only on inputs with squared norm 1
UNIT_SPHERE_FORMS = frozenset({"dyadic-unit-affine", "dyadic-unit-quadratic"})
# forms that allow quotients and reciprocals
DIVIDING_FORMS = frozenset({"dyadic-divisions", "nonscalar"})


def rule(record, table):
    """The rule for a model or measure version, whose meaning never changes. The slug guards against applying a rule
    to another record with the same identifier, such as a test fixture."""
    return table.get((record["id"], record["version"], record.get("slug")))


def admissible(program, model, domain=()):
    """Check what a model allows besides the form of its steps: divisions, constants, and an input domain."""
    form, label = rule(model, MODEL_RULES), model["id"]
    if model.get("division_free") or (form is not None and form not in DIVIDING_FORMS):
        line = next((line for line in program.lines if line.divides), None)
        if line:
            raise CircuitError(line.number, f"{label} allows no division")
    supplied = CONSTANTS.get(form)
    for name, value in program.constants.items():
        if supplied is None:
            raise CircuitError(program.constant_lines[name], f"{label} supplies no constants")
        if supplied == "one" and value != 1:
            raise CircuitError(program.constant_lines[name], f"{label} supplies the constant 1 alone")
    if domain:
        if form in UNIT_SPHERE_FORMS:
            if not is_unit_sphere(program, domain):
                raise CircuitError(None, f"{label} requires correctness on the inputs with squared norm 1, and the "
                                         f"input domain is another set")
        else:
            raise CircuitError(None, f"{label} requires correctness on every input, and the circuit has an input "
                                     f"domain")


def dyadic_gates(program, analysis, form):
    """The number of linear gates a u + b v under a dyadic model, after checking the model's form. A fused
    multiply-add is a product followed by the gate that adds its third argument."""
    if form == "dyadic-separated" and not analysis.separated:
        raise CircuitError(None, "a separated circuit multiplies a linear form of the first input by one of the second "
                                 "and combines only products after them")
    if form == "dyadic-unit-quadratic":
        degrees = wire_degrees(program, analysis)
        for line in program.lines:
            if line.is_fma and degrees[line.args[0]] + degrees[line.args[1]] > 2:
                raise CircuitError(line.number, f"the product of {line.args[0]} and {line.args[1]} has degree "
                                                f"above two")
            if degrees[line.name] > 2:
                raise CircuitError(line.number, f"{line.name} has degree {degrees[line.name]}, above two")
    gates = 0
    for line in program.lines:
        if line.is_scaling:
            raise CircuitError(line.number, f"one dyadic gate cannot scale by the algebraic constant {line.factors[0]}")
        if line.is_product or line.is_fma:
            if form in ("dyadic-affine", "dyadic-unit-affine"):
                for name in line.operands()[:2]:
                    if analysis.degrees[name] != 1:
                        raise CircuitError(line.number, f"the factor {name} is not affine in the inputs")
            if line.is_fma:
                gates += 1
                continue
            c = line.coefficient
            if c == -1:
                gates += analysis.uses[line.name] > 0
            elif c != 1:
                if c not in DYADIC_SINGLES:
                    raise CircuitError(line.number, f"one dyadic gate cannot scale by {c}")
                gates += 1
            continue
        if line.divides:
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
    """The operations of a program under a model that lists its operations, checking that the model permits them.
    A quotient uses divide, a reciprocal uses inverse when the model lists it and divide otherwise, and a fused
    multiply-add uses fma when the model lists it and multiply and add otherwise."""
    scalar = "scalar-multiply" in permitted
    counts = Counter()
    for line in program.lines:
        used = Counter()
        if line.is_quotient:
            used["divide"] += 1
        elif line.is_reciprocal:
            used["inverse" if "inverse" in permitted else "divide"] += 1
        elif line.is_fma:
            used.update(["fma"] if "fma" in permitted else ["multiply", "add"])
        elif line.is_scaling:
            used["scalar-multiply" if scalar else "multiply"] += 1
        elif line.is_product:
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


def nonscalar_operations(program, measure, reciprocals):
    """The multiplications and divisions of two values that both depend on the inputs: products, fused multiply-adds,
    and quotients, since the format gives no product, quotient, or fused factor a constant argument other than the
    algebraic constant of a scaling, which is a scalar multiplication. A reciprocal
    1 / x divides a constant by such a value, and it counts as one division when reciprocals is true; otherwise the
    measure does not say whether it counts, and a reciprocal fails."""
    if not reciprocals:
        for line in program.lines:
            if line.is_reciprocal:
                raise CircuitError(line.number, f"{measure['id']} v{measure['version']} does not state whether a "
                                                f"reciprocal 1 / x counts, so no rule evaluates it")
    return sum((line.is_product and not line.is_scaling) or line.is_fma or line.divides for line in program.lines)


def cost(program, analysis, model, measure, resolve=None, domain=()):
    """The cost of a program under a model and a measure, both records, as a Fraction, or a dictionary of the
    components of a vector measure; resolve maps a measure reference to its record, and domain holds the polynomials
    of the circuit's input domain."""
    if "components" in measure:
        return {key: cost(program, analysis, model, resolve(item["measure"]), resolve, domain)
                for key, item in measure["components"].items()}
    admissible(program, model, domain)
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
        conforms(program, analysis, model, domain)
        return Fraction(analysis.products)
    if form in DYADIC_FORMS:
        gates = dyadic_gates(program, analysis, form)
        counts = {"products": analysis.products, "additions": gates}
        # total-and-divisions extends total to the programs with divisions, where it equals total-with-divisions
        if form == "dyadic-divisions":
            total = analysis.products + gates + analysis.divisions
            counts["total-with-divisions"] = counts["total-and-divisions"] = total
        else:
            counts["total"] = counts["total-and-divisions"] = analysis.products + gates
        if quantity in counts:
            return Fraction(counts[quantity])
    if form in ("operations", "operations-with-signs") and quantity in ("total", "total-and-divisions"):
        operations(program, analysis, model.get("operations", []))
        total = analysis.products + analysis.additions_and_subtractions + analysis.scalar_multiplications
        return Fraction(total + (analysis.negations if form == "operations-with-signs" else 0))
    if form == "nonscalar" and quantity in ("nonscalar", "nonscalar-and-reciprocals"):
        operations(program, analysis, model.get("operations", []))
        return Fraction(nonscalar_operations(program, measure, quantity == "nonscalar-and-reciprocals"))
    raise CircuitError(None, f"no rule evaluates {measure['id']} v{measure['version']} under "
                             f"{model['id']} v{model['version']} on a circuit file")


def conforms(program, analysis, model, domain=()):
    """Check that a program has the form a model requires, independently of any measure."""
    admissible(program, model, domain)
    form = rule(model, MODEL_RULES)
    if form in DYADIC_FORMS:
        dyadic_gates(program, analysis, form)
    elif form == "bilinear":
        if not analysis.separated:
            raise CircuitError(None, "a bilinear algorithm multiplies a linear form of the first input by one of the "
                                     "second and combines only products")
    elif form == "quadratic":
        for line in program.lines:
            if (line.is_product or line.is_fma) and any(analysis.degrees[n] != 1 for n in line.operands()[:2]):
                raise CircuitError(line.number, "a quadratic algorithm multiplies two linear forms")
    elif "operations" in model:
        operations(program, analysis, model["operations"])
    else:
        raise CircuitError(None, f"no rule checks circuit files under {model['id']} v{model['version']}")
