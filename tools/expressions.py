"""Parse Open TANUKI numerical formulas and evaluate supported values exactly.

Run python -m tools.expressions '3*n/2' n=5 from the repository root.
The grammar is documented in docs/catalogue.md. No input is executed as code.
"""

import argparse
import math
import re
from fractions import Fraction

_TOKEN = re.compile(r"[0-9]+(?:\.[0-9]+)?|[A-Za-z][A-Za-z0-9_]*|[-+*/^(),]")
_ARITY = {"floor": 1, "ceil": 1, "sqrt": 1, "log2": 1, "log": 2, "min": 2, "max": 2}
_PRECEDENCE = {"+": 1, "-": 1, "*": 2, "/": 2, "^": 4}
_MAX_BITS = 8192


class UnsupportedValue(ValueError):
    """A well-formed formula outside the exact evaluator's supported range."""


def _tokens(source):
    if not isinstance(source, str) or len(source) > 2048:
        raise ValueError("Expected a formula of at most 2048 characters")
    index = 0
    tokens = []
    while index < len(source):
        if source[index] == " ":
            index += 1
            continue
        match = _TOKEN.match(source, index)
        if not match:
            raise ValueError(f"Invalid character at position {index + 1}")
        tokens.append(match.group())
        index = match.end()
    if len(tokens) > 512:
        raise UnsupportedValue("Formula exceeds 512 tokens")
    return iter(tokens + [""])


def parse(source):
    """Return an expression tree without substituting values for parameters."""
    tokens = _tokens(source)
    token = next(tokens)

    def take():
        nonlocal token
        if not token:
            raise ValueError("Unexpected end of formula")
        current = token
        token = next(tokens)
        return current

    def close_parenthesis():
        if take() != ")":
            raise ValueError("Expected a closing parenthesis")

    def expression(precedence=0, depth=0):
        if depth > 64:
            raise UnsupportedValue("Formula exceeds the nesting limit")
        head = take()
        if head in ("+", "-"):
            left = ("unary", head, expression(3, depth + 1))
        elif head == "(":
            left = expression(0, depth + 1)
            close_parenthesis()
        elif head[0].isdigit():
            left = ("number", Fraction(head))
        elif head[0].isalpha() and token == "(":
            if head not in _ARITY:
                raise ValueError(f"Unknown function {head}")
            take()
            args = [expression(0, depth + 1)]
            while token == ",":
                take()
                args.append(expression(0, depth + 1))
            close_parenthesis()
            if len(args) != _ARITY[head]:
                raise ValueError(f"{head} expects {_ARITY[head]} arguments")
            left = (head, *args)
        elif head[0].isalpha():
            left = ("variable", head)
        else:
            raise ValueError(f"Expected an operand, found {head!r}")
        while token in _PRECEDENCE and _PRECEDENCE[token] >= precedence:
            op = take()
            # Powers associate to the right. The other binary operators associate left.
            right = expression(_PRECEDENCE[op] + (op != "^"), depth + 1)
            left = (op, left, right)
        return left

    tree = expression()
    if token:
        raise ValueError(f"Unexpected token {token!r}. Use * for multiplication.")
    return tree


def _bounded(number):
    if max(number.numerator.bit_length(), number.denominator.bit_length()) > _MAX_BITS:
        raise UnsupportedValue("Numerator or denominator exceeds 8192 bits")
    return number


def _sqrt(x):
    if x < 0:
        raise ValueError("Square root of a negative value")
    root = Fraction(math.isqrt(x.numerator), math.isqrt(x.denominator))
    if root * root != x:
        raise UnsupportedValue("Square root is irrational")
    return root


def _log(x, base):
    if x <= 0 or base <= 1 or base.denominator != 1:
        raise ValueError("Expected a positive argument and an integer base greater than one")
    # Only integral logarithms are supported. Include negative powers of the base.
    value = 1 / x if x < 1 else x
    if value.denominator == 1:
        n = value.numerator
        if base == 2 and n & (n - 1) == 0:
            return Fraction((1 if x >= 1 else -1) * (n.bit_length() - 1))
        power = 0
        while n > 1 and n % base.numerator == 0:
            n //= base.numerator
            power += 1
        if n == 1:
            return Fraction(power if x >= 1 else -power)
    raise UnsupportedValue("Only integral logarithm results are supported")


def _power(x, exponent):
    if not x and exponent <= 0:
        raise ValueError("Zero requires a positive exponent")
    if exponent.denominator == 2:
        x = _sqrt(x)
    elif exponent.denominator != 1:
        raise UnsupportedValue("Expected an integer or half-integer exponent")
    n = exponent.numerator
    if abs(n) > _MAX_BITS:
        raise UnsupportedValue("Power exceeds the exponent limit")
    if (max(x.numerator.bit_length(), x.denominator.bit_length()) - 1) * abs(n) >= _MAX_BITS:
        raise UnsupportedValue("Power exceeds the size limit")
    return x ** n


def evaluate(source, parameters=None):
    """Return a Fraction. Reject unknown variables, undefined operations and rounding."""
    parameters = {} if parameters is None else parameters

    def visit(node):
        op, *args = node
        if op == "variable":
            name = args[0]
            if name not in parameters:
                raise ValueError(f"Missing parameter {name}")
            x = parameters[name]
            if type(x) not in (int, Fraction):
                raise ValueError(f"{name} must be an integer or Fraction")
            return _bounded(Fraction(x))
        if op == "number":
            return _bounded(args[0])
        if op == "unary":
            value = visit(args[1])
            return value if args[0] == "+" else -value
        values = [visit(child) for child in args]
        return _bounded(_OPERATIONS[op](*values))

    return visit(parse(source))


def _divide(x, y):
    if not y:
        raise ValueError("Division by zero")
    return x / y


_OPERATIONS = {
    "+": lambda x, y: x + y,
    "-": lambda x, y: x - y,
    "*": lambda x, y: x * y,
    "/": _divide,
    "^": _power,
    "floor": lambda x: Fraction(math.floor(x)),
    "ceil": lambda x: Fraction(math.ceil(x)),
    "sqrt": _sqrt,
    "log": _log,
    "log2": lambda x: _log(x, Fraction(2)),
    "min": min,
    "max": max,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("expression")
    parser.add_argument("bindings", metavar="name=value", nargs="*")
    args = parser.parse_args()
    parameters = {}
    try:
        for pair in args.bindings:
            name, _, value = pair.partition("=")
            if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) or name in parameters:
                raise ValueError(f"Invalid or repeated parameter {name!r}")
            if len(value) > 2048 or not re.fullmatch(r"[+-]?[0-9]+(?:[./][0-9]+)?", value):
                raise ValueError(f"Expected an integer, decimal, or fraction for {name}")
            parameters[name] = Fraction(value)
        print(evaluate(args.expression, parameters))
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
