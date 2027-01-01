"""Check the theorems that compare AMDGPU definitions with the PTX semantics.

AMDGPU modules may not import the PTX side, so these theorems are in the files `Ptx*.lean` beside this test.
"""

import re
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
IMPORT = re.compile(r"^import (\S+)", re.MULTILINE)
AXIOMS = re.compile(r"depends on axioms: \[([^\]]*)\]")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


class PtxAgreementTest(unittest.TestCase):
    def lake(self, *command):
        done = subprocess.run(
            ["lake", *command],
            cwd=ROOT / "lean",
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        return done.stdout

    def test_theorems(self):
        for path in sorted((ROOT / "tests/amdgpu").glob("Ptx*.lean")):
            with self.subTest(path.name):
                self.lake("build", *IMPORT.findall(path.read_text()))
                output = self.lake("env", "lean", str(path))
                used = {
                    axiom.strip()
                    for axioms in AXIOMS.findall(output)
                    for axiom in axioms.split(",")
                }
                self.assertIn("propext", used)
                self.assertLessEqual(used, STANDARD)


if __name__ == "__main__":
    unittest.main()
