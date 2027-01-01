"""The shards of the kernel check in CI leave out no module."""

import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/amdgpu"))

import kernel_check


class KernelCheckTest(unittest.TestCase):
    def test_shards_divide_all_modules(self):
        modules = kernel_check.source_modules(ROOT / "lean")
        sizes = {module: len(module) for module in modules}
        for count in (1, 6):
            divided = kernel_check.shards(sizes, count)
            self.assertEqual(sum(map(len, divided)), len(modules))
            self.assertEqual(set().union(*divided), modules)
            for shard in divided:
                for module in shard:
                    submodules = {m for m in modules if m.startswith(module + ".")}
                    self.assertLessEqual(submodules, shard)

    def test_uncompiled_module(self):
        with tempfile.TemporaryDirectory() as name:
            with self.assertRaisesRegex(ValueError, "A.B is not compiled"):
                kernel_check.module_sizes(Path(name), {"A.B"})

    def test_wrong_modules(self):
        for output, message in (
            ("replaying A\n", r"not checked: \['B'\]"),
            ("replaying A\nreplaying B\nreplaying C\n", r"without a source: \['C'\]"),
        ):
            with mock.patch.object(kernel_check, "run", return_value=output):
                with self.assertRaisesRegex(ValueError, message):
                    kernel_check.check(ROOT, {"A", "B"})


if __name__ == "__main__":
    unittest.main()
