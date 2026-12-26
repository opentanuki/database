"""The Lean theorem that a circuit computes its map states what the records claim.

The test reads a checkout of lean-proofs, named by the variable OT_LEAN_PROOFS or
found beside this repository as lean-proofs or machine-proofs, and it is skipped
when there is none. Every circuit whose evidence cites a formalization in P000500
must cite the theorem Circuits.<ID>.correct in circuits/Circuits/<ID>.lean. The
statement of that theorem must name the first Lean declaration that the record
of the circuit's map lists. Over a generic ring it must assume exactly the
primes that the records of the circuit and its algorithm assume invertible.
A statement over the real, complex or rational numbers needs no such
assumption, and one over the integers modulo n needs n > 1, so that the ring is
not zero, and assumed primes that do not divide n. It must assume the unit
sphere exactly when the circuit record has an input domain.
"""

import os
import re
import unittest
from pathlib import Path

from tools.catalogue import ROOT
from tools.circuits import prime_factors
from tools.lint import load

STATEMENT = re.compile(r"^theorem correct\b(.*?):= by", re.S | re.M)
GENERIC = re.compile(r"^\s*\((\w+) : Type\*\)")


def lean_proofs():
    """The lean-proofs checkout to read, or None."""
    named = os.environ.get("OT_LEAN_PROOFS")
    candidates = [Path(named)] if named else [ROOT.parent / "lean-proofs", ROOT.parent / "machine-proofs"]
    return next((path for path in candidates if (path / "circuits" / "Circuits").is_dir()), None)


def records():
    found = {}
    for directory in ("circuits", "algorithms", "maps"):
        for path in sorted((ROOT / directory).glob("*/*.yml")):
            record = load(path)
            if isinstance(record, dict) and "id" in record:
                found[record["id"]] = record
    return found


def assumed_primes(*items):
    primes = set()
    for item in items:
        for fact in item.get("assumptions", []):
            if fact["predicate"] == "invertible" and isinstance(fact.get("value"), int):
                primes |= prime_factors(fact["value"])
    return primes


class FormalizationStatements(unittest.TestCase):
    def test_correct_statements_match_the_records(self):
        root = lean_proofs()
        if root is None:
            self.skipTest("no checkout of lean-proofs")
        catalogue = records()
        checked = 0
        for key, circuit in sorted(catalogue.items()):
            if not key.startswith("C"):
                continue
            for entry in circuit.get("evidence", []):
                citation = entry.get("citation", {})
                if entry.get("role") != "formalization" or citation.get("reference") != "P000500":
                    continue
                with self.subTest(circuit=key):
                    self.check(root, catalogue, key, circuit, citation)
                    checked += 1
        self.assertGreater(checked, 0)

    def check(self, root, catalogue, key, circuit, citation):
        self.assertEqual(citation.get("path"), f"circuits/Circuits/{key}.lean")
        self.assertEqual(citation.get("declaration"), f"Circuits.{key}.correct")
        match = STATEMENT.search((root / citation["path"]).read_text(encoding="utf-8"))
        self.assertIsNotNone(match, "the module states no theorem correct")
        statement = match.group(1)
        algorithm = catalogue[circuit["algorithm"]]
        mapping = catalogue[algorithm["map"]]
        declarations = mapping.get("formalization", {}).get("declarations", [])
        self.assertTrue(declarations, f"{mapping['id']} lists no Lean declaration")
        # the modules open the namespace Catalogue
        name = declarations[0]["name"].removeprefix("Catalogue.")
        self.assertRegex(statement, rf"(?<![\w.']){re.escape(name)}(?![\w'])")
        generic = GENERIC.match(statement)
        expected = assumed_primes(circuit, algorithm)
        if generic:
            binders = re.findall(rf"\[Invertible \((\d+) : {generic.group(1)}\)\]", statement)
            self.assertEqual({int(p) for p in binders}, expected)
        else:
            self.assertNotIn("Invertible", statement)
            moduli = {int(n) for n in re.findall(r"ZMod (\d+)", statement)}
            if moduli:
                # every equation holds in the zero ring, so a statement over ZMod 1 proves nothing
                self.assertTrue(all(n > 1 for n in moduli), f"the statement is over ZMod {min(moduli)}")
                self.assertFalse([p for p in expected for n in moduli if n % p == 0])
            else:
                # a fixed ring: the reals, the complex numbers, the rationals, or the integers (as for the Hurwitz
                # quaternions and the octavians)
                self.assertRegex(statement, r"[ℝℂℚℤ]")
        self.assertEqual("hdom" in statement, "input_domain" in circuit)


if __name__ == "__main__":
    unittest.main()
