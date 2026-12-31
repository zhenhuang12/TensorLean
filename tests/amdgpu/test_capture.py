"""Exercise the offline verifier on a recorded, unmodified AITER launch and corruptions."""

import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/amdgpu"))
from capture import kernel_symbols


class CaptureTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="tensorlean-capture-", dir="/tmp")
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)
        with ZipFile(ROOT / "docs/amdgpu/evidence/fa2-delta-gfx950.zip") as source:
            source.extractall(self.directory)
        self.manifest = self.directory / "capture.json"
        self.data = json.loads(self.manifest.read_text())
        preprocess = next(
            row for row in self.data["launches"] if row["symbol"] == "_bwd_preprocess"
        )
        self.folder = self.directory / preprocess["code_object_sha256"]

    def check(self, error=None, target="gfx950"):
        output = self.directory / "check"
        result = subprocess.run(
            [
                sys.executable,
                ROOT / "tools/amdgpu/verify.py",
                "--target",
                target,
                "--check-capture",
                self.directory,
                "--output",
                output,
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        report = json.loads((output / "report.json").read_text())
        self.assertFalse(report["signed_off"])
        if error is None:
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertEqual(report["status"], "passed")
        else:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(error, report["error"])

    def test_recorded_capture(self):
        self.check()

    def test_wrong_device(self):
        self.check("capture target mismatch", "gfx942")

    def test_wrong_origin(self):
        self.data["repository"] = "test/replacement"
        self.manifest.write_text(json.dumps(self.data))
        self.check("unrecognized AITER source")

    def test_missing_launch(self):
        self.data["launches"].pop()
        self.manifest.write_text(json.dumps(self.data))
        self.check("missing or unexpected FA2 dispatch")

    def test_changed_tolerance(self):
        self.data["atol"] = 0.1
        self.manifest.write_text(json.dumps(self.data))
        self.check("unexpected FA2 Delta sample configuration")

    def test_overlapping_arguments(self):
        path = self.folder / "metadata.txt"
        path.write_text(
            path.read_text().replace(".offset:         8\n", ".offset:         0\n", 1)
        )
        self.check("overlapping or out-of-bounds kernarg")

    def test_modified_binary(self):
        with (self.folder / "kernel.hsaco").open("ab") as stream:
            stream.write(b"x")
        self.check("HSACO digest mismatch")

    def test_reserved_descriptor_bit(self):
        path = self.folder / "kernel.hsaco"
        binary = path.read_bytes()
        _, (_, descriptor) = kernel_symbols(binary, "_bwd_preprocess")
        self.assertEqual(binary.count(descriptor), 1)
        changed = bytearray(binary)
        changed[binary.index(descriptor) + 57] |= 4
        path.write_bytes(changed)
        digest = hashlib.sha256(changed).hexdigest()
        self.folder.rename(self.directory / digest)
        self.data["launches"][1]["code_object_sha256"] = digest
        self.manifest.write_text(json.dumps(self.data))
        self.check("reserved GFX9 wave32 descriptor bit")

    def test_modified_instruction_word(self):
        path = self.folder / "disassembly.txt"
        path.write_text(path.read_text().replace("BF810000", "BF810001", 1))
        self.check("disassembly bytes differ")

    def test_wrong_mnemonic_for_original_bytes(self):
        path = self.folder / "disassembly.txt"
        path.write_text(path.read_text().replace("s_endpgm", "s_nop", 1))
        self.check("missing or ambiguous opcode for s_nop")

    def test_modified_argument_size(self):
        path = self.folder / "metadata.txt"
        path.write_text(
            path.read_text().replace(
                ".kernarg_segment_size: 80", ".kernarg_segment_size: 0"
            )
        )
        self.check("unexpected AMDHSA metadata")

    def test_in_bounds_but_wrong_argument_size(self):
        path = self.folder / "metadata.txt"
        path.write_text(
            path.read_text().replace(".size:           8\n", ".size:           4\n", 1)
        )
        self.check("metadata differs from embedded HSACO note")

    def test_modified_source_trees(self):
        self.data["source_trees"] = {"utils": "unverified"}
        self.manifest.write_text(json.dumps(self.data))
        self.check("missing or modified AITER source trees")

    def test_source_match_cannot_claim_a_verified_installation(self):
        self.data.update(
            revision_method="source-match", verified_revision=self.data["revision"]
        )
        self.manifest.write_text(json.dumps(self.data))
        self.check("inconsistent AITER revision evidence")

    def test_invalid_warp_count(self):
        config = self.folder / "kernel.json"
        values = json.loads(config.read_text())
        values["num_warps"] = 0
        config.write_text(json.dumps(values))
        self.check("invalid Triton num_warps")


if __name__ == "__main__":
    unittest.main()
