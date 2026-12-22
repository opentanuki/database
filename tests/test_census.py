"""Canonical codes and lookups agree with the census tables."""

import csv
import gzip
import random
import unittest

from tools.census import Field, act, canonical, code_text, find_family, general_linear, lookup, parse_code


def table(slug, q=None):
    record, path = find_family(slug)
    census = next(c for c in record["censuses"] if q in (None, c["field"]))
    with gzip.open(path.parent / census["table"], "rt", encoding="utf-8", newline="") as handle:
        return census, list(csv.DictReader(handle))


class CensusCodes(unittest.TestCase):
    def test_group_orders(self):
        for q, d, order in ((2, 2, 6), (3, 2, 48), (9, 2, 5760), (2, 3, 168)):
            self.assertEqual(len(general_linear(q, d)), order)

    def test_small_fields_completely(self):
        # every class over F_2, F_3, and F_4 is least in its orbit, with the recorded orbit size
        for q in (2, 3, 4):
            census, rows = table("two-dimensional-algebras", q)
            order = len(general_linear(q, 2))
            for row in rows:
                value, fixed = canonical(q, 2, parse_code(q, 2, row["code"]))
                self.assertEqual(code_text(q, 2, value), row["code"])
                self.assertEqual(order // fixed, int(row["orbit_size"]))

    def test_relabelled_laws(self):
        # a random basis change of a representative leads back to it, over every census field
        generator = random.Random(2026)
        cases = [("two-dimensional-algebras", q, 2) for q in (5, 7, 8, 9)] + [("three-dimensional-algebras-f2", 2, 3)]
        for slug, q, d in cases:
            census, rows = table(slug, q)
            field, group = Field(q), general_linear(q, d)
            for row in generator.sample(rows, 10):
                g, h = generator.choice(group)
                moved = act(field, parse_code(q, d, row[census["key"]]), g, h)
                self.assertEqual(code_text(q, d, canonical(q, d, moved)[0]), row[census["key"]])

    def test_lookup(self):
        # e_0 e_0 = e_0 over F_7 is a law of rank one, written with coefficients or as its code
        row = lookup("F000002", "1,0,0,0,0,0,0,0", q=7)
        self.assertEqual((row["code"], row["tr"]), ("10000000", "1"))
        # the quaternion-like law e_1 e_1 = e_0 over F_2 needs the field when several censuses exist
        with self.assertRaises(ValueError):
            lookup("F000002", "00010000")
        self.assertEqual(lookup("three-dimensional-algebras-f2", "0")["tr"], "0")
        with self.assertRaises(ValueError):
            parse_code(2, 2, "1234")


if __name__ == "__main__":
    unittest.main()
