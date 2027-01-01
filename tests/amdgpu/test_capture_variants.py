"""Offline tests of the stored launches of every `_bwd_preprocess` variant."""

import json
import sys
import tempfile
import unittest
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/amdgpu"))
import capture_paths
import capture_variants
import specialise

EVIDENCE = ROOT / "docs/amdgpu/evidence"
# Configs that AITER lists for the device of the captures. Places 0 and 1 of gfx950 have one code object, which
# is recorded under the config that launched it last.
LAUNCHED = {"gfx942": {1, 3}, "gfx950": {0, 1, 2}}


class VariantTests(unittest.TestCase):
    def test_every_variant_has_its_call(self):
        served = capture_variants.served()
        self.assertEqual(len(served), 180)
        calls = [json.dumps(capture_variants.call_of(v)[1]) for v in served.values()]
        self.assertEqual(len(set(calls)), 180)

    def test_archives_hold_every_variant_and_config(self):
        for target, places in LAUNCHED.items():
            table = capture_variants.compiled_table(target)
            with ZipFile(EVIDENCE / f"captures-{target}-variants.zip") as archive:
                for index in capture_variants.served():
                    name = f"{capture_variants.PREFIX}{index:04}/capture.json"
                    data = json.loads(archive.read(name))
                    launched = {row["code_object_sha256"] for row in data["launches"]}
                    self.assertEqual(launched, {table[place][index] for place in places})
                    self.assertEqual(data["status"], "passed")

    def check(self, change):
        """Check one stored case after `change` edited its capture.json."""
        with tempfile.TemporaryDirectory() as folder:
            case = Path(folder) / "bwd-preprocess-0000"
            with ZipFile(EVIDENCE / "captures-gfx942-variants.zip") as archive:
                data = json.loads(archive.read(f"{case.name}/capture.json"))
            change(data)
            case.mkdir()
            (case / "capture.json").write_text(json.dumps(data))
            capture_paths.write_sums(case)
            capture_variants.check_directory(case)

    def test_changed_records_are_rejected(self):
        def other_variant(data):
            data["variant_index"] = 1

        def other_object(data):
            data["launches"][0]["code_object_sha256"] = "0" * 64

        def other_options(data):
            data["options"]["heads"] = 2

        def other_revision(data):
            data["verified_revision"] = "0" * 40

        for change, message in [
            (other_variant, "unexpected case"),
            (other_object, "compiled table"),
            (other_options, "unexpected case"),
            (other_revision, "revision"),
        ]:
            with self.subTest(change.__name__):
                with self.assertRaisesRegex(ValueError, message):
                    self.check(change)

    def test_variant_of_the_arguments(self):
        for variant in capture_variants.served().values():
            kinds = specialise.representative(variant)
            self.assertEqual(specialise.variant_of(kinds), variant)


if __name__ == "__main__":
    unittest.main()
