"""Structural checks and bounded exact comparison of division-free straight-line programs."""

from collections import Counter
from fractions import Fraction
from math import isqrt


OPERATION_CLASSES = {"scalar-multiply"}


def check_program(program, dimensions=None, *, division_free=False, operations=None):
    """Validate gate order and return model-specific operation counts in one pass."""
    inputs, outputs = program["inputs"], program["outputs"]
    if dimensions is not None:
        sizes = [len(group) for group in inputs] + [len(outputs)]
        if len(sizes) != len(dimensions) or any(
            n is not None and n != actual for n, actual in zip(dimensions, sizes)
        ):
            raise ValueError(f"Coordinate counts {sizes} disagree with map dimensions {dimensions}")
    names = set()

    def declare(name):
        if name in names:
            raise ValueError(f"Repeated input, constant or gate name {name}")
        names.add(name)

    for group in inputs:
        for name in group:
            declare(name)
    constants = set(program.get("constants", {}))
    for name in constants:
        declare(name)
    counts = Counter()
    distinguish_scalars = operations is not None and "scalar-multiply" in operations
    for gate in program["gates"]:
        label, op = gate["id"], gate["op"]
        if division_free and op in ("divide", "inverse"):
            raise ValueError(f"Division-free program cannot use {op} at gate {label}")
        for argument in gate["args"]:
            if argument not in names:
                raise ValueError(f"Gate {label} uses {argument} before it is defined")
        # Follow data dependencies, even if algebraic cancellation would remove an input.
        if all(name in constants for name in gate["args"]):
            constants.add(label)
        if op == "multiply" and distinguish_scalars and any(name in constants for name in gate["args"]):
            op = "scalar-multiply"
        if operations is not None and op not in operations:
            raise ValueError(f"Model does not permit {op} at gate {label}")
        counts[op] += 1
        declare(label)
    for name in outputs:
        if name not in names:
            raise ValueError(f"Undefined output {name}")
    return counts


class UnsupportedProgram(ValueError):
    """An exact comparison is unavailable for this coefficient or expansion size."""


def _expand(program, prime, pointwise):
    # Represent a polynomial by a dictionary from exponent tuples to coefficients.
    count = sum(map(len, program["inputs"]))
    if count > 128 or len(program["gates"]) > 10000:
        raise UnsupportedProgram("Program exceeds the exact comparison limits")
    zero = (0,) * count
    env = {}
    budget = 100000

    def add_term(poly, powers, coefficient):
        nonlocal budget
        budget -= 1
        if budget < 0 or max(powers).bit_length() > 256:
            raise UnsupportedProgram("Polynomial expansion exceeds the term or degree limit")
        c = poly.get(powers, 0) + coefficient
        if prime:
            c %= prime
        elif max(c.numerator.bit_length(), c.denominator.bit_length()) > 8192:
            raise UnsupportedProgram("Expanded coefficient exceeds 8192 bits")
        if c:
            poly[powers] = c
        else:
            poly.pop(powers, None)

    def product(left, right):
        out = {}
        for x, a in left.items():
            for y, b in right.items():
                powers = tuple(i + j for i, j in zip(x, y))
                if pointwise:
                    # Over F_p, x^p = x as functions, including at zero.
                    powers = tuple(1 + (n - 1) % (prime - 1) if n else 0 for n in powers)
                add_term(out, powers, a * b)
        return out

    for group in program["inputs"]:
        for name in group:
            i = len(env)
            env[name] = {zero[:i] + (1,) + zero[i + 1:]: 1}
    for name, value in program.get("constants", {}).items():
        if isinstance(value, dict):
            if "expression" in value:
                raise UnsupportedProgram("Symbolic constants need an interpretation")
            a, b = int(value["numerator"]), int(value["denominator"])
            value = a * pow(b, -1, prime) if prime else Fraction(a, b)
        env[name] = {}
        add_term(env[name], zero, value if isinstance(value, Fraction) else int(value))
    for gate in program["gates"]:
        op = gate["op"]
        args = [env[name] for name in gate["args"]]
        if op in ("multiply", "fma"):
            out = product(*args[:2])
            terms = args[2:]
        else:
            out, terms = {}, args
        for index, term in enumerate(terms):
            sign = -1 if op == "negate" or (op == "subtract" and index == 1) else 1
            for powers, coefficient in term.items():
                add_term(out, powers, sign * coefficient)
        env[gate["id"]] = out
    return [env[name] for name in program["outputs"]]


def equivalent(left, right, *, equality, prime=None):
    """Compare formal polynomials over Q or F_p, or functions on all of F_p^n."""
    from .catalogue import validator

    if equality not in ("formal", "pointwise") or (equality == "pointwise" and prime is None):
        raise ValueError("Use formal equality or specify a prime field for pointwise equality")
    if prime is not None and (type(prime) is not int or not 2 <= prime <= 2**31 - 1
                              or any(prime % d == 0 for d in range(2, isqrt(prime) + 1))):
        raise ValueError("Expected a prime at most 2^31 - 1")
    for program in (left, right):
        validator("straight-line-program").validate(program)
        check_program(program, division_free=True)
    if list(map(len, left["inputs"])) != list(map(len, right["inputs"])):
        raise ValueError("Programs have different input spaces")
    return _expand(left, prime, equality == "pointwise") == _expand(right, prime, equality == "pointwise")
