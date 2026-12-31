"""Regression checks for the source-level AMDGPU import rules."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts/lint"))
import lean


class BoundaryTests(unittest.TestCase):
    def check_modules(self, sources):
        with tempfile.TemporaryDirectory(dir="/tmp") as directory:
            subprocess.run(["git", "init", "-q", directory], check=True)
            for name, source in sources.items():
                path = Path(directory, *name.split(".")).with_suffix(".lean")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(source)
            graph = {}
            lean.read_modules(Path(directory), graph, "*.lean")
            lean.check_imports(graph)

    def test_transitive_ptx_import(self):
        with self.assertRaisesRegex(
            SystemExit, "AMDGPU.Frontend -> Spec.Helper -> PtxSem.Semantics"
        ):
            self.check_modules(
                {
                    "AMDGPU.Frontend": "public import Spec.Helper",
                    "Spec.Helper": "import all PtxSem.Semantics",
                }
            )

    def test_reverse_import(self):
        with self.assertRaisesRegex(SystemExit, "Frontend -> AMDGPU"):
            self.check_modules({"Frontend": "import AMDGPU"})

    def test_target_leak(self):
        with self.assertRaisesRegex(SystemExit, "forbidden Lean import"):
            self.check_modules(
                {"AMDGPU.Target.Gfx942.Wave": "import AMDGPU.Target.Gfx950.Wave"}
            )

    def test_certificate_leak(self):
        with self.assertRaisesRegex(SystemExit, "forbidden Lean import"):
            self.check_modules({"AMDGPU.gfx942.Goal": "import AMDGPU.gfx950.Goal"})

    def test_shared_spec_requires_neutral_dependencies(self):
        modules = {
            "AMDGPU.gfx950.Goal": "import CUDA.Spec",
            "CUDA.Spec": "import CuTe.Layout",
        }
        self.check_modules(modules)
        modules["CuTe.Layout"] = "import PtxSem.Semantics"
        with self.assertRaisesRegex(SystemExit, "CuTe.Layout -> PtxSem.Semantics"):
            self.check_modules(modules)

    def test_quote_character_cannot_hide_placeholder(self):
        with self.assertRaisesRegex(SystemExit, "forbidden sorry"):
            self.check_modules(
                {
                    "AMDGPU.ProofCore": """def q := '"'
theorem claim : True := by sorry
def r := '"'"""
                }
            )

    def test_unchecked_proof_modes(self):
        for token in ["native_decide", "unsafe", "set_option debug.skipKernelTC true"]:
            with (
                self.subTest(token=token),
                self.assertRaisesRegex(SystemExit, "forbidden"),
            ):
                self.check_modules({"AMDGPU.ProofCore": token})

    def test_proof_placeholder(self):
        with self.assertRaisesRegex(SystemExit, "forbidden sorry"):
            self.check_modules({"AMDGPU.ProofCore": "theorem claim : True := by sorry"})

    def test_comments_and_strings(self):
        self.check_modules(
            {
                "AMDGPU.Semantics": "import AMDGPU.Target\n/- /- sorry -/ import PtxSem -/\n"
                'def label := "admit" -- axiom'
            }
        )


if __name__ == "__main__":
    unittest.main()
