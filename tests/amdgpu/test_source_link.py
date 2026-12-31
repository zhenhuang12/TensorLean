"""Compare the archived AITER sources with the capture records, and reject changed copies.

Set AITER_SOURCES to a directory with one checkout of ROCm/aiter for each captured revision, named by
the first eight digits of the revision. Set TRITON_WHEEL to the unpacked wheel that
source-binding.json names to compile these sources again as well. BindingTests needs neither.
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "tools/amdgpu"), str(ROOT / "tests/amdgpu")]
import recompile_source
import verify

CAPTURES = {"gfx950": "581579ab", "gfx942": "e7d2453f"}


class BindingTests(unittest.TestCase):
    """The files of the captures are those that source-binding.json names."""

    def setUp(self):
        self.binding = json.loads(recompile_source.BINDING.read_text())

    def read(self, target):
        pins = self.binding["targets"][target]
        path = recompile_source.EVIDENCE / pins["archive"]
        self.assertEqual(verify.sha256(path), pins["archive_sha256"])
        archive = ZipFile(path)
        self.addCleanup(archive.close)
        return pins, archive, json.loads(archive.read("capture.json"))

    def test_every_stage(self):
        for target in CAPTURES:
            pins, archive, data = self.read(target)
            for key in ("repository", "revision", "source_sha256", "source_trees"):
                self.assertEqual(data[key], pins[key])
            self.assertEqual(
                pins["source_trees"], verify.SOURCE_TREES[data["revision"]]
            )
            self.assertEqual(
                {r["symbol"] for r in data["launches"]}, set(pins["kernels"])
            )
            for row in data["launches"]:
                with self.subTest(target=target, kernel=row["symbol"]):
                    kernel = pins["kernels"][row["symbol"]]
                    folder = row["code_object_sha256"]
                    self.assertEqual(kernel["sha256"]["hsaco"], folder)
                    for stage, name in recompile_source.STAGES.items():
                        self.assertEqual(
                            recompile_source.digest(archive.read(f"{folder}/{name}")),
                            kernel["sha256"][stage],
                        )
                    options = archive.read(f"{folder}/kernel.json")
                    self.assertEqual(
                        recompile_source.digest(options), kernel["options_sha256"]
                    )
                    recorded = json.loads(options)
                    self.assertEqual(
                        recorded["triton_version"], self.binding["triton"]["version"]
                    )
                    for key, value in (kernel["config"] | kernel["options"]).items():
                        self.assertEqual(recorded[key], value)
                    lean = (
                        ROOT / "lean/AMDGPU/Frontend/Captures" / f"{folder[:8]}.hsaco"
                    )
                    self.assertEqual(verify.sha256(lean), folder)

    def test_changed_stage(self):
        """A changed byte in any stage of a recorded kernel is seen."""
        _, archive, data = self.read("gfx950")
        folder = data["launches"][1]["code_object_sha256"]
        stages = {
            stage: archive.read(f"{folder}/{name}")
            for stage, name in recompile_source.STAGES.items()
        }
        text = 0x800

        class Kernel:
            asm = stages

        with tempfile.TemporaryDirectory(
            prefix="tensorlean-stage-", dir="/tmp"
        ) as temp:
            for stage, name in recompile_source.STAGES.items():
                Path(temp, name).write_bytes(stages[stage])
            same = recompile_source.same_stages(Kernel, Path(temp))
            self.assertEqual(sorted(same["loaded"]), sorted(recompile_source.LOADED))
            self.assertTrue(same["ttir"] and same["amdgcn"] and same["hsaco"])
            for stage, contents in stages.items():
                changed = bytearray(contents)
                changed[text] ^= 1
                Kernel.asm = stages | {stage: bytes(changed)}
                same = recompile_source.same_stages(Kernel, Path(temp))
                self.assertFalse(same[stage])
                self.assertEqual(".text" in same["loaded"], stage != "hsaco")


@unittest.skipUnless(
    os.environ.get("AITER_SOURCES") and os.environ.get("TRITON_WHEEL"),
    "AITER_SOURCES or TRITON_WHEEL is not set",
)
class RecompileTests(unittest.TestCase):
    def test_unmodified_sources(self):
        """All six kernels give the recorded TTIR, and the comparisons on record hold."""
        for target, revision in CAPTURES.items():
            with self.subTest(target=target):
                output = subprocess.run(
                    [sys.executable, ROOT / "tests/amdgpu/recompile_source.py"]
                    + ["--target", target, "--triton", os.environ["TRITON_WHEEL"]]
                    + ["--aiter", Path(os.environ["AITER_SOURCES"], revision)],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(output.returncode, 0, output.stderr)
                rebuilt = json.loads(output.stdout)["rebuilt"]
                self.assertEqual(len(rebuilt), 3)
                self.assertTrue(all(same["ttir"] for same in rebuilt.values()))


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
