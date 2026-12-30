from copy import deepcopy
import unittest

from tools.publication import release_results


class PublishedResults(unittest.TestCase):
    def test_audit_must_match_the_pinned_citation_and_target(self):
        source = {"reference": "P000500", "revision": "a" * 40}
        proof = {"path": "results/Example.lean", "declaration": "Example.main"}
        result = {"id": "R000001", "status": "established", "review": "accepted",
                  "evidence": [{"role": "formalization", "citation": {**source, **proof}}]}
        verification = {"id": "V000001", "method": "proof-assistant", "checker": {"name": "Lean"},
                        "source": source, "targets": [{"result": result["id"], **proof,
                        "formal_statement": "theorem Example.main : True",
                        "scope": {"coverage": "full", "statement": "True", "correspondence": "The theorem asserts True."}}],
                        "runs": [{"outcomes": {"R000001": {"outcome": "passed"}}}]}
        accepted = release_results([result], [verification])
        self.assertIn({"role": "verification", "verification": "V000001"}, accepted["R000001"]["evidence"])
        for field in ("reference", "revision", "path", "declaration"):
            with self.subTest(field=field):
                other = deepcopy(result)
                del other["evidence"][0]["citation"][field]
                self.assertEqual(release_results([other], [verification]), {})
        unverified = dict(result, id="R010489")
        self.assertNotIn("R010489", release_results([unverified], [verification]))
        self.assertEqual(release_results([result], []), {})
        verification["runs"].append({"outcomes": {"R000001": {"outcome": "failed"}}})
        self.assertEqual(release_results([result], [verification]), {})


class AcceptedFormalizations(unittest.TestCase):
    """An outside formalization accepted by the maintainers verifies the declarations it pins, and nothing else."""

    def setUp(self):
        self.reference = {"id": "P000999", "type": "formalization", "title": "Outside proofs",
                          "repository": {"url": "https://example.org/proofs", "revision": "b" * 40},
                          "acceptance": {"status": "accepted", "basis": "Machine-checked by its registry.",
                                         "date": "2026-12-30"}}
        self.citation = {"reference": "P000999", "revision": "b" * 40, "declaration": "Outside.bound"}
        self.result = {"id": "R000002", "status": "established", "review": "accepted",
                       "evidence": [{"role": "formalization", "citation": dict(self.citation)}]}

    def test_accepted_reference_verifies_its_pinned_declarations(self):
        from tools.publication import accepted_formalizations, property_verified, theorem_verified
        accepted = accepted_formalizations({"P000999": self.reference})
        self.assertEqual(accepted, {"P000999": "b" * 40})
        self.assertIn("R000002", release_results([self.result], [], accepted=accepted))
        self.assertTrue(property_verified({"reference": "P000999", "declaration": "Outside.simple"}, "O000001",
                                          {"P000999": self.reference}, {}, set()))
        theorem = {"id": "T000001", "evidence": [{"role": "formalization", "citation": dict(self.citation)}]}
        self.assertTrue(theorem_verified(theorem, set(), accepted))

    def test_acceptance_needs_the_field_a_pin_and_a_declaration(self):
        from tools.publication import accepted_formalizations, property_verified
        unaccepted = {k: v for k, v in self.reference.items() if k != "acceptance"}
        self.assertEqual(accepted_formalizations({"P000999": unaccepted}), {})
        unpinned = deepcopy(self.reference)
        del unpinned["repository"]["revision"]
        self.assertEqual(accepted_formalizations({"P000999": unpinned}), {})
        accepted = accepted_formalizations({"P000999": self.reference})
        for change in ({"revision": "c" * 40}, {"declaration": None}):
            with self.subTest(change=change):
                other = deepcopy(self.result)
                other["evidence"][0]["citation"].update(change)
                self.assertEqual(release_results([other], [], accepted=accepted), {})
        self.assertEqual(release_results([self.result], []), {})
        self.assertFalse(property_verified({"reference": "P000999"}, "O000001", {"P000999": self.reference},
                                           {}, set()))
