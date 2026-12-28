"""Agreement between the manifests of the kernels repository and the kernel records."""

import tempfile
import unittest
from copy import deepcopy
from pathlib import Path

import yaml

from tools import kernels

MANIFEST = dict(
    id="I000001", name="Square", algorithm_slug="square", placeholder_references=False,
    map="M000001", algorithm="A000001", circuit="C000001", abi_version=3,
    input_dimensions=[4], output_dimension=4, layout="row-major", batched=True,
    symbols={"float32": "ot_square_f32", "float64": "ot_square_f64"},
    variants={
        "scalar": dict(kernel="K000001", architecture="generic", requires=[], source="scalar.c",
                       fused_multiply_add=False),
        "avx2": dict(kernel="K000002", architecture="x86_64", requires=["avx2", "fma"], source="avx2.c",
                     fused_multiply_add=True),
    })


def kernel(key, backend, architecture, requires):
    record = dict(id=key, name=f"square-{backend}", implementation="I000001", circuit="C000001",
                  architecture=architecture, data_types=["float32", "float64"],
                  source=dict(path=f"kernels/square/direct/{backend}.c",
                              manifest="kernels/square/direct/implementation.yml"))
    if requires:
        record["instruction_sets"] = requires
    return record


RECORDS = {
    "P000001": dict(id="P000001", type="software", title="Kernels",
                    repository=dict(url="https://github.com/opentanuki/kernels")),
    "A000001": dict(id="A000001", map="M000001"),
    "I000001": dict(id="I000001", algorithm="A000001", circuit="C000001", data_types=["float32", "float64"],
                    source=dict(reference="P000001", path="kernels/square/direct")),
    "K000001": kernel("K000001", "scalar", "generic", []),
    "K000002": kernel("K000002", "avx2", "x86_64", ["avx2", "fma"]),
}


class KernelAgreementTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.manifest = deepcopy(MANIFEST)
        self.records = deepcopy(RECORDS)

    def compare(self):
        path = self.root / "kernels/square/direct/implementation.yml"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(yaml.safe_dump(self.manifest), encoding="utf-8")
        return kernels.compare(self.records, self.root)

    def assertDisagreement(self, text):
        errors = self.compare()
        self.assertTrue(any(text in message for message in errors), errors)

    def test_agreement(self):
        self.assertEqual(self.compare(), [])

    def test_incremental_manifest_agreement(self):
        entries = [("kernels/square/direct", self.manifest)]
        added = {"I000001", "K000001", "K000002"}
        self.assertEqual(kernels.compare(self.records, self.root, entries=entries, added=added), [])
        self.assertEqual(kernels.compare(self.records, self.root, entries=[], added=set()), [])
        self.assertTrue(kernels.compare(self.records, self.root, entries=[], added=added))
        self.assertTrue(kernels.compare(self.records, self.root, entries=entries, added=set()))

    def test_manifest_without_records(self):
        self.manifest["placeholder_references"] = True
        self.assertDisagreement("placeholder references")
        self.manifest["placeholder_references"] = False
        del self.records["K000002"]
        self.assertDisagreement("no kernel record K000002 for avx2")
        del self.records["I000001"]
        self.assertDisagreement("no implementation record I000001")

    def test_records_without_manifest(self):
        self.records["K000003"] = kernel("K000003", "sse2", "x86_64", ["sse2"])
        self.assertDisagreement("K000003: no manifest lists this kernel")
        self.records["I000002"] = dict(self.records["I000001"], id="I000002")
        self.assertDisagreement("I000002: no manifest has this implementation")
        # code from another project needs no manifest
        self.records["I000002"]["source"] = dict(reference="P000002")
        self.assertFalse(any("I000002" in message for message in self.compare()))

    def test_links_and_paths(self):
        for key, field, value, text in [
            ("I000001", "circuit", "C000002", "circuit C000002 differs"),
            ("I000001", "source", dict(reference="P000001", path="kernels/square/other"), "source must be"),
            ("A000001", "map", "M000002", "the algorithm computes M000002"),
            ("K000002", "implementation", "I000002", "implementation I000002 differs"),
            ("K000002", "instruction_sets", ["avx2"], "instruction sets"),
            ("K000002", "architecture", "aarch64", "architecture aarch64 differs"),
            ("K000002", "data_types", ["float64"], "data types"),
            ("K000002", "source", dict(path="kernels/square/direct/avx512.c"), "source path"),
            ("K000002", "fallback", dict(circuit="C000003", when="Always."), "fallback circuit"),
        ]:
            with self.subTest(field=field):
                saved = deepcopy(self.records[key])
                self.records[key][field] = value
                self.assertDisagreement(text)
                self.records[key] = saved

    def test_stamp(self):
        files = {}
        for key in ("K000001", "K000002"):
            files[key] = self.root / f"{key}.yml"
            files[key].write_text(f"id: {key}\nsource:\n  path: {self.records[key]['source']['path']}\n",
                                  encoding="utf-8")
        self.records["K000002"]["source"]["revision"] = "b" * 40
        commit = lambda root, paths: "a" * 40 if paths[0].endswith("scalar.c") else None
        self.assertEqual(kernels.stamp(self.records, files, self.root, commit), ["K000001"])
        written = yaml.safe_load(files["K000001"].read_text(encoding="utf-8"))
        self.assertEqual(written["source"], {"revision": "a" * 40, "path": "kernels/square/direct/scalar.c"})
        self.assertNotIn("revision", files["K000002"].read_text(encoding="utf-8"))
        # a commit that lacks the routine stamps nothing
        del self.records["K000001"]["source"]["revision"]
        self.assertEqual(kernels.stamp(self.records, files, self.root, lambda root, paths: None), [])


if __name__ == "__main__":
    unittest.main()
