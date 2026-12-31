"""Compare the archived AITER sources with the capture records, and reject changed copies.

Set AITER_SOURCES to a directory with one checkout of ROCm/aiter for each captured revision, named by
the first eight digits of the revision.
"""

import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/amdgpu"))
import verify

CAPTURES = {"gfx950": "581579ab", "gfx942": "e7d2453f"}


@unittest.skipUnless(os.environ.get("AITER_SOURCES"), "AITER_SOURCES is not set")
class SourceLinkTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="tensorlean-source-", dir="/tmp")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def capture(self, target):
        directory = self.root / target
        with ZipFile(
            ROOT / f"docs/amdgpu/evidence/fa2-delta-{target}-git-head.zip"
        ) as f:
            f.extractall(directory)
        return directory, json.loads((directory / "capture.json").read_text())

    def source(self, target):
        return Path(os.environ["AITER_SOURCES"], CAPTURES[target])

    def copy(self, target):
        """An archive without a git repository."""
        archive = self.root / "archive"
        tree = "aiter/ops/triton"
        shutil.copytree(self.source(target) / tree, archive / tree)
        return archive

    def test_recorded_sources(self):
        for target in CAPTURES:
            with self.subTest(target=target):
                directory, data = self.capture(target)
                report = verify.check_source(directory, data, self.source(target))
                self.assertEqual(report["source_sha256"], data["source_sha256"])
                self.assertEqual(len(report["named_locations"]), 3)
                self.assertTrue(all(report["named_locations"].values()))

    def test_other_revision(self):
        directory, data = self.capture("gfx950")
        with self.assertRaisesRegex(ValueError, "differs from the captured source"):
            verify.check_source(directory, data, self.source("gfx942"))

    def test_changed_files(self):
        directory, data = self.capture("gfx950")
        archive = self.copy("gfx950")
        report = verify.check_source(directory, data, archive)
        self.assertEqual(report["revision"], "pinned blob identifiers")
        kernels = archive / "aiter/ops/triton/_triton_kernels"
        kernels /= verify.SOURCES[data["revision"]][0]
        for path, message in (
            (kernels / "bwd.py", "differs from the captured source"),
            (kernels / "fwd_prefill.py", "trees differ from the revision"),
        ):
            with self.subTest(path=path.name):
                original = path.read_bytes()
                path.write_bytes(original + b"\n")
                with self.assertRaisesRegex(ValueError, message):
                    verify.check_source(directory, data, archive)
                path.write_bytes(original)

    def test_changed_locations(self):
        directory, data = self.capture("gfx950")
        row = data["launches"][1]
        path = directory / row["code_object_sha256"] / "kernel.ttir"
        original = path.read_text()
        kernel = next(
            line for line in original.splitlines() if line.startswith("#loc = loc(")
        )
        prefix, line, column = kernel.rsplit(":", 2)
        moved = f"{prefix}:{int(line) + 1}:{column}"
        name = next(
            line.split('"')[1]
            for line in original.splitlines()
            if line.startswith("#loc") and '"(#loc' in line
        )
        for changed, message in (
            (original.replace(kernel, moved), "is not defined at"),
            (
                original.replace(f'loc("{name}"(', 'loc("absent"('),
                "does not occur around",
            ),
        ):
            with self.subTest(message=message):
                self.assertNotEqual(changed, original)
                path.write_text(changed)
                with self.assertRaisesRegex(ValueError, message):
                    verify.check_source(directory, data, self.source("gfx950"))


if __name__ == "__main__":
    unittest.main()
