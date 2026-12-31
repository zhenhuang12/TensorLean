"""Annotate the official AITER sources of the captured kernels and read the assertions back.

Set AITER_SOURCES to a directory with one checkout of ROCm/aiter for each captured revision, named by
the first eight digits of the revision.
"""

import ast
import hashlib
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
READER = ROOT / "tests/amdgpu/SourceAssertsRun.lean"
KERNELS = "aiter/ops/triton/_triton_kernels/flash_attn_triton_amd"
# Revision, file and SHA-256. The digests of bwd.py are in the capture records.
SOURCES = [
    (
        "581579ab",
        "bwd.py",
        "81fef0488e6e84c51ae993d826bc36cc58dadaa410bb1cc88fe39bf590453aa4",
    ),
    (
        "581579ab",
        "fwd_prefill.py",
        "6a3ae154a5aa35acd2bd5f763a35a6d58a7281daa41c65e26747faa500195257",
    ),
    (
        "e7d2453f",
        "bwd.py",
        "4a837044d8aadd735da79751371bee983cf1bdf44b1ae4d144dda57755883e97",
    ),
    (
        "e7d2453f",
        "fwd_prefill.py",
        "6a58ac8391ab98e707a2620b8f5ea30de8f8b23e7ebda75f87076a8c2bb44f59",
    ),
]
SIMPLE = (ast.Assign, ast.AugAssign, ast.AnnAssign, ast.Expr, ast.Return)


@unittest.skipUnless(os.environ.get("AITER_SOURCES"), "AITER_SOURCES is not set")
class SourceAssertsTest(unittest.TestCase):
    def read(self, name, source, annotated):
        with tempfile.TemporaryDirectory() as folder:
            paths = [Path(folder, "source.py"), Path(folder, "annotated.py")]
            paths[0].write_text(source)
            paths[1].write_text(annotated)
            return subprocess.run(
                ["lake", "env", "lean", "--run", READER, name, *paths],
                cwd=ROOT / "lean",
                capture_output=True,
                text=True,
                check=False,
            )

    def test_official_sources(self):
        for revision, name, digest in SOURCES:
            with self.subTest(revision=revision, name=name):
                path = Path(os.environ["AITER_SOURCES"], revision, KERNELS, name)
                source = path.read_text()
                self.assertEqual(hashlib.sha256(source.encode()).hexdigest(), digest)
                statements = {
                    node.lineno: node.end_lineno
                    for node in ast.walk(ast.parse(source))
                    if isinstance(node, SIMPLE)
                }
                self.assertGreater(len(statements), 100)
                annotated, expected = [], []
                for number, line in enumerate(source.split("\n"), start=1):
                    if number in statements:
                        annotated.append(f"# TENSORLEAN_ASSERT(x == {number})")
                        expected.append(
                            f"{len(annotated)} {number} {statements[number]} (x == {number})"
                        )
                    annotated.append(line)
                result = self.read(name, source, "\n".join(annotated))
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertEqual(result.stdout.splitlines(), expected)

                changed = min(statements)
                position = annotated.index(f"# TENSORLEAN_ASSERT(x == {changed})") + 1
                annotated[position] += " "
                result = self.read(name, source, "\n".join(annotated))
                self.assertEqual(result.returncode, 1)
                self.assertEqual(
                    result.stdout.strip(),
                    f"{name}:{changed}: the copy differs from the captured source at this line",
                )


if __name__ == "__main__":
    unittest.main()
