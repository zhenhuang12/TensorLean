"""Enforce the documented paths and detect changes to the upstream inputs."""

import contextlib
import io
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts/lint"))
import layout
import upstream


class LayoutTests(unittest.TestCase):
    def test_main_paths(self):
        for name in [
            "lean/AMDGPU/Target.lean",
            "lean/AMDGPU/Target/Gfx950/Rules.lean",
            "lean/AMDGPU/Symbolic/MetaTheory/Sound.lean",
            "lean/Common/Layout.lean",
            "specs/AMDGPU/AITER/Delta.lean",
            "tests/amdgpu/reject.lean",
            "tools/amdgpu/capture.py",
            "scripts/lint/layout.py",
        ]:
            with self.subTest(path=name):
                self.assertIsNone(layout.main_error(Path(name)))
        for name in [
            "lean/PtxSem/AMDGPU/Step.lean",
            "lean/AMDGPU/Gfx942/Step.lean",
            "lean/AMDGPU/Target/Gfx1259/Rules.lean",
            "lean/AMDGPU/Frontend/gfx950/Decode.lean",
            "lean/AMDGPU/Semantics/MetaTheory/Lemma.lean",
            "lean/AMDGPU/Semantics/Goal.lean",
            "specs/CUDA/AMD.lean",
            "tools/amd/capture.py",
            "tests/verify.py",
            "scripts/check.py",
        ]:
            with self.subTest(path=name):
                self.assertIsNotNone(layout.main_error(Path(name)))

    def test_proof_paths(self):
        self.assertIsNone(layout.proof_error(Path("AMDGPU.lean")))
        base = Path("AMDGPU/gfx942/AITER/_bwd_preprocess/sample")
        for name in ("Goal.lean", "BugDisproof.lean", "Internal/DRF/Proof.lean"):
            self.assertIsNone(layout.proof_error(base / name))
        for name in [
            "FA2/amd/instance/Goal.lean",
            "AMDGPU/gfx942/FA2/op/instance/Goal.lean",
            "AMDGPU/gfx1259/AITER/op/instance/Goal.lean",
            "AMDGPU/gfx942/AITER/op/Goal.lean",
            "AMDGPU/gfx942/AITER/op/instance/Internal/Goal.lean",
        ]:
            with self.subTest(path=name):
                self.assertIsNotNone(layout.proof_error(Path(name)))

    def test_baseline_and_upstream(self):
        with tempfile.TemporaryDirectory(dir="/tmp") as folder:
            root = Path(folder)

            def git(*args):
                return subprocess.check_output(
                    [
                        "git",
                        "-C",
                        folder,
                        "-c",
                        "user.name=Test",
                        "-c",
                        "user.email=layout@example.org",
                        *args,
                    ],
                    text=True,
                ).strip()

            git("init", "-q")
            git("commit", "--allow-empty", "-qm", "proof fixture")
            proof = git("rev-parse", "HEAD")
            git("update-index", "--add", "--cacheinfo", f"160000,{proof},proofs")
            git("commit", "-qm", "baseline")
            base = git("rev-parse", "HEAD")
            (root / "README.md").write_text("Documentation")
            git("add", "README.md")
            git("commit", "-qm", "docs")
            (root / "Misplaced.lean").touch()
            with self.assertRaisesRegex(SystemExit, "Misplaced.lean"):
                layout.check_tree(root, base, layout.main_error)
            with (
                patch.object(upstream, "MAIN", base),
                patch.object(upstream, "PROOFS", proof),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                self.assertFalse(upstream.compare(root, "HEAD"))
                git("update-index", "--cacheinfo", f"160000,{base},proofs")
                git("commit", "-qm", "advance proofs")
                self.assertTrue(upstream.compare(root, "HEAD"))
                git("update-index", "--cacheinfo", f"160000,{proof},proofs")
                git("add", "Misplaced.lean")
                git("commit", "-qm", "new code")
                self.assertTrue(upstream.compare(root, "HEAD"))
            with self.assertRaisesRegex(SystemExit, "Misplaced.lean"):
                layout.check_tree(root, base, layout.main_error)
