"""Canonical codes and table lookups for the enumerated censuses of small algebras.

A law of dimension d over F_q is a tuple t of d**3 field elements, where t[k*d*d + i*d + j]
is the coefficient of e_k in the product e_i e_j. A field element is the integer whose base-p
digits, least significant first, are the coefficients of 1, t, t^2, ... of a polynomial modulo
the field's monic modulus, so that F_p itself uses 0, ..., p - 1.

The code of a law is the integer sum of t[s] * q**s over all positions s. A census stores, for
each isomorphism class, the least code in the class, where two laws are isomorphic when a
simultaneous change of basis in both inputs and the output carries one to the other. Two
dimensional codes are written as d**3 digits, least significant first, and three dimensional
codes over F_2 as seven hexadecimal digits.

    python -m tools.census lookup F000001 --field 7 10000000
    python -m tools.census verify F000002
"""

import argparse
import csv
import gzip
import itertools
import re
import sys
from functools import lru_cache
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]

# Characteristic, degree, and the low coefficients c of the monic modulus
# t^m + c[m-1] t^(m-1) + ... + c[0], as in the census programs.
FIELDS = {2: (2, 1, ()), 3: (3, 1, ()), 4: (2, 2, (1, 1)), 5: (5, 1, ()), 7: (7, 1, ()),
          8: (2, 3, (1, 1, 0)), 9: (3, 2, (1, 0))}


class Field:
    """Arithmetic in one of the small finite fields used by the censuses."""

    def __init__(self, q):
        if q not in FIELDS:
            raise ValueError(f"No census field of order {q}")
        self.q = q
        self.p, self.degree, modulus = FIELDS[q]
        p, m = self.p, self.degree

        def digits(a):
            return [(a // p**i) % p for i in range(m)]

        def encode(v):
            return sum(c * p**i for i, c in enumerate(v))

        self.add = [[encode([(x + y) % p for x, y in zip(digits(a), digits(b))]) for b in range(q)] for a in range(q)]
        self.mul = [[0] * q for _ in range(q)]
        for a in range(q):
            for b in range(q):
                product = [0] * (2 * m - 1)
                for i, x in enumerate(digits(a)):
                    for j, y in enumerate(digits(b)):
                        product[i + j] = (product[i + j] + x * y) % p
                for degree in range(2 * m - 2, m - 1, -1):
                    for j, c in enumerate(modulus):
                        product[degree - m + j] = (product[degree - m + j] - product[degree] * c) % p
                self.mul[a][b] = encode(product[:m])
        self.neg = [next(b for b in range(q) if self.add[a][b] == 0) for a in range(q)]
        self.inv = [None] + [next(b for b in range(q) if self.mul[a][b] == 1) for a in range(1, q)]

    def dot(self, xs, ys):
        total = 0
        for x, y in zip(xs, ys):
            total = self.add[total][self.mul[x][y]]
        return total


def determinant(field, g):
    if len(g) == 1:
        return g[0][0]
    total = 0
    for column in range(len(g)):
        minor = [row[:column] + row[column + 1:] for row in g[1:]]
        term = field.mul[g[0][column]][determinant(field, minor)]
        total = field.add[total][term if column % 2 == 0 else field.neg[term]]
    return total


def inverse(field, g):
    """The inverse matrix, from the adjugate."""
    d, det = len(g), determinant(field, g)
    scale = field.inv[det]
    result = [[0] * d for _ in range(d)]
    for i in range(d):
        for j in range(d):
            minor = [row[:i] + row[i + 1:] for k, row in enumerate(g) if k != j]
            cofactor = determinant(field, minor) if minor else 1
            if (i + j) % 2:
                cofactor = field.neg[cofactor]
            result[i][j] = field.mul[scale][cofactor]
    return result


@lru_cache(maxsize=None)
def general_linear(q, d):
    """Every invertible d by d matrix over F_q, each paired with its inverse."""
    field = Field(q)
    group = []
    for entries in itertools.product(range(q), repeat=d * d):
        g = [list(entries[r * d:(r + 1) * d]) for r in range(d)]
        if determinant(field, g):
            group.append((g, inverse(field, g)))
    return tuple(group)


def act(field, law, g, h):
    """The structure constants after the basis change g, with h the inverse of g.

    The new coefficient of e_a in e_b e_c is the sum of g[a][i] h[j][b] h[k][c] t[i,j,k]."""
    d = len(g)
    t = [[[law[k * d * d + i * d + j] for j in range(d)] for i in range(d)] for k in range(d)]
    right = [[[field.dot(t[k][i], [h[j][c] for j in range(d)]) for c in range(d)] for i in range(d)] for k in range(d)]
    left = [[[field.dot([right[k][i][c] for i in range(d)], [h[i][b] for i in range(d)]) for c in range(d)]
             for b in range(d)] for k in range(d)]
    return tuple(field.dot([left[k][b][c] for k in range(d)], g[a]) for a in range(d) for b in range(d) for c in range(d))


def code_value(q, law):
    return sum(value * q**s for s, value in enumerate(law))


def law_of(q, d, value):
    return tuple((value // q**s) % q for s in range(d**3))


def code_text(q, d, value):
    if d == 3:
        return f"{value:07x}"
    return "".join(str(digit) for digit in law_of(q, d, value))


def parse_code(q, d, text):
    """A law from its census code, or from d**3 comma-separated coefficients in position order."""
    text = text.strip()
    if "," in text:
        law = tuple(int(part) for part in text.split(","))
    elif d == 3 and q == 2 and re.fullmatch(r"[0-9a-fA-F]{1,7}", text):
        law = law_of(q, d, int(text, 16))
    elif re.fullmatch(r"[0-9]+", text) and len(text) == d**3:
        law = tuple(int(c) for c in text)
    else:
        raise ValueError(f"Cannot read {text!r} as a law of dimension {d} over F_{q}")
    if len(law) != d**3 or any(not 0 <= c < q for c in law):
        raise ValueError(f"A law of dimension {d} over F_{q} has {d**3} coefficients in 0..{q - 1}")
    return law


def canonical(q, d, law):
    """The least code of the isomorphism class of law, and the number of basis changes fixing law."""
    field = Field(q)
    best, fixed = None, 0
    for g, h in general_linear(q, d):
        image = act(field, law, g, h)
        value = code_value(q, image)
        best = value if best is None else min(best, value)
        fixed += image == law
    return best, fixed


def families(root=ROOT):
    for path in sorted((Path(root) / "families").rglob("family.yml")):
        record = yaml.safe_load(path.read_text(encoding="utf-8"))
        yield record, path


def find_family(key, root=ROOT):
    for record, path in families(root):
        if key in (record["id"], record["slug"]):
            return record, path
    raise ValueError(f"No family {key}")


def census_of(record, q=None):
    """The census of a family over F_q, or its only census."""
    tables = record.get("censuses", [])
    if q is None and len(tables) == 1:
        return tables[0]
    for table in tables:
        if table["field"] == q:
            return table
    choices = ", ".join(str(t["field"]) for t in tables)
    raise ValueError(f"Choose a field with --field, one of {choices}")


def rows(path, census):
    with gzip.open(path.parent / census["table"], "rt", encoding="utf-8", newline="") as handle:
        yield from csv.DictReader(handle)


def lookup(key, text, q=None, root=ROOT):
    """The census row of the class of a law, found by its canonical code."""
    record, path = find_family(key, root)
    census = census_of(record, q)
    q, d = census["field"], record["dimension"]
    value, _ = canonical(q, d, parse_code(q, d, text))
    code = code_text(q, d, value)
    for row in rows(path, census):
        if row[census["key"]] == code:
            return row
    raise ValueError(f"Class {code} is missing from the census")


def verify(key, root=ROOT):
    """Check every row: its code is least in its class and its orbit size is right.

    This replays the whole group action on every representative and needs numpy."""
    import numpy as np

    record, path = find_family(key, root)
    d = record["dimension"]
    for census in record["censuses"]:
        q = census["field"]
        field = Field(q)
        p, m = field.p, field.degree
        n = d**3 * m
        table = list(rows(path, census))
        codes = np.array([int(r[census["key"]], 16) if d == 3 else code_value(q, parse_code(q, d, r[census["key"]]))
                          for r in table], dtype=np.int64)
        # each code is a base-p number whose digits are the coordinates of the law over F_p
        digits = ((codes[:, None] // p ** np.arange(n, dtype=np.int64)) % p).astype(np.float64)
        powers = (p ** np.arange(n, dtype=np.int64)).astype(np.float64)
        least, fixed = codes.copy(), np.zeros(len(codes), dtype=np.int64)
        for g, h in general_linear(q, d):
            # the basis change is F_p-linear: column s is the image of the s-th unit vector
            matrix = np.zeros((n, n))
            for s in range(n):
                position, digit = divmod(s, m)
                unit = [0] * d**3
                unit[position] = p**digit
                image = act(field, tuple(unit), g, h)
                for position2, value in enumerate(image):
                    for digit2 in range(m):
                        matrix[position2 * m + digit2, s] = (value // p**digit2) % p
            for start in range(0, len(codes), 100_000):
                block = slice(start, start + 100_000)
                images = np.rint((digits[block] @ matrix.T) % p) @ powers
                images = np.rint(images).astype(np.int64)
                least[block] = np.minimum(least[block], images)
                fixed[block] += images == codes[block]
        order = len(general_linear(q, d))
        sizes = np.array([int(r["orbit_size"]) for r in table], dtype=np.int64)
        problems = []
        if (least != codes).any():
            problems.append(f"{int((least != codes).sum())} codes are not least in their class")
        if (order // fixed != sizes).any():
            problems.append(f"{int((order // fixed != sizes).sum())} orbit sizes disagree")
        if int(sizes.sum()) != q ** d**3:
            problems.append(f"orbit sizes sum to {int(sizes.sum())}, not {q ** d**3}")
        if len(table) != census["members"]:
            problems.append(f"{len(table)} rows, not {census['members']}")
        status = "; ".join(problems) or "every code is least in its class and every orbit size is right"
        print(f"{record['id']} over F_{q}: {len(table):,} classes, {status}")
        if problems:
            return False
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    find = commands.add_parser("lookup", help="find the census row of a law")
    find.add_argument("family", help="family ID or slug")
    find.add_argument("law", help="census code, or comma-separated coefficients in position order")
    find.add_argument("--field", type=int, help="order of the field, for a family with several censuses")
    check = commands.add_parser("verify", help="replay the group action on every census row (needs numpy)")
    check.add_argument("family", help="family ID or slug")
    args = parser.parse_args()
    if args.command == "lookup":
        row = lookup(args.family, args.law, args.field)
        print("\n".join(f"{name}: {value}" for name, value in row.items()))
        return 0
    return 0 if verify(args.family) else 1


if __name__ == "__main__":
    sys.exit(main())
