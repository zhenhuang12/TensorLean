"""Offline tests of the capture archives."""

import hashlib
import sys
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/amdgpu"))
import capture_pack
import capture_paths

CODE = b"code object"
DIGEST = hashlib.sha256(CODE).hexdigest()


class ArchiveTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.source = self.root / "captures"
        for name in ("fa2-fwd", "fa2-bwd"):
            stored = self.source / name / DIGEST
            stored.mkdir(parents=True)
            (stored / "kernel.hsaco").write_bytes(CODE)
            (stored / "metadata.txt").write_text(name)
            (stored / "disassembly.txt").write_text("text")
            record = f'{{"case": "{name}", "target": "gfx950"}}'
            (self.source / name / "capture.json").write_text(record)
            capture_paths.write_sums(self.source / name)

    def pack(self, name="a.zip"):
        capture_pack.pack(self.source, self.root / name)
        return self.root / name

    def check(self, archive):
        with (
            mock.patch.object(capture_pack.capture_native, "llvm", return_value="new"),
            mock.patch.object(capture_paths, "check_directory") as check,
        ):
            check.side_effect = capture_paths.check_sums
            return capture_pack.check_archive(archive)

    def rewrite(self, archive, change):
        with zipfile.ZipFile(archive) as source:
            members = {name: source.read(name) for name in source.namelist()}
        change(members)
        with zipfile.ZipFile(archive, "w") as output:
            for name, data in members.items():
                output.writestr(name, data)

    def test_same_captures_give_the_same_archive(self):
        first = self.pack("a.zip").read_bytes()
        for path in self.source.rglob("*"):
            path.touch()
        self.assertEqual(first, self.pack("b.zip").read_bytes())

    def test_shared_code_object_is_stored_once_without_disassembly(self):
        with zipfile.ZipFile(self.pack()) as archive:
            names = archive.namelist()
        self.assertEqual([f"objects/{DIGEST}.hsaco"], names[-1:])
        self.assertEqual(1, sum(name.endswith(".hsaco") for name in names))
        self.assertFalse([name for name in names if "disassembly" in name])

    def test_restored_cases_pass(self):
        self.assertEqual(2, self.check(self.pack()))

    def test_changed_code_object_is_rejected(self):
        archive = self.pack()
        self.rewrite(archive, lambda m: m.update({f"objects/{DIGEST}.hsaco": b"x"}))
        with self.assertRaisesRegex(ValueError, "kernel.hsaco differs"):
            self.check(archive)

    def test_missing_code_object_is_rejected(self):
        archive = self.pack()
        self.rewrite(archive, lambda m: m.pop(f"objects/{DIGEST}.hsaco"))
        with self.assertRaises(FileNotFoundError):
            self.check(archive)

    def test_unlisted_file_is_rejected(self):
        archive = self.pack()
        self.rewrite(archive, lambda m: m.update({"fa2-fwd/extra.txt": b"x"}))
        with self.assertRaisesRegex(ValueError, "not in SHA256SUMS"):
            self.check(archive)

    def test_modified_capture_is_not_packed(self):
        (self.source / "fa2-fwd/capture.json").write_text("{}")
        with self.assertRaisesRegex(ValueError, "differ from SHA256SUMS"):
            self.pack()

    def test_unknown_file_is_not_packed(self):
        (self.source / "fa2-fwd/notes.txt").write_text("x")
        (self.source / "fa2-fwd/SHA256SUMS").unlink()
        capture_paths.write_sums(self.source / "fa2-fwd")
        with self.assertRaisesRegex(ValueError, "unexpected file"):
            self.pack()


if __name__ == "__main__":
    unittest.main()
