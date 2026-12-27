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
