"""Offline tests of the HIP launch log parser and the native kernel records."""

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/amdgpu"))
import capture_native

PREFIX = ":4:rocvirtual.cpp           :1097: 29229 us: [pid:1 tid: 0x2]"
LOG = f"""\
:3:hip_module.cpp :909 : 1 us: [pid:1 tid: 0x2] [32m hipLaunchKernel ( 0x7f, {{2,2,4}}, {{256,1,1}}, 0x7ff, 0, char array:<null> ) [0m
{PREFIX} Arg0:   = ptr:0x732f9c248010
{PREFIX} Arg1:   = val:0x60 (size:0x4)
:3:rocvirtual.cpp :4556: 1 us: [pid:1 tid: 0x2] ShaderName : void aiter::norm_kernel<4, false>(float*, int)
:3:hip_module.cpp :909 : 1 us: [pid:1 tid: 0x2] [32m hipLaunchKernel ( 0x7f, {{1,1,1}}, {{64,1,1}}, 0x7ff, 0, char array:<null> ) [0m
{PREFIX} Arg0:   = val:0x1 (size:0x4)
:3:rocvirtual.cpp :4556: 1 us: [pid:1 tid: 0x2] ShaderName : void at::native::reduce_kernel<512>(int)
:3:hip_module.cpp :588 : 1 us: [pid:1 tid: 0x2] [32m hipModuleLaunchKernel ( 0x72, 4, 2, 2, 256, 1, 1, 0, char array:<null>, char array:<null>, 0x72 ) [0m
{PREFIX} Arg0:  dQ_acc = ptr:0x72baae240000
{PREFIX} Arg1:  ptr_seqstart_q = ptr:(nil)
:3:rocvirtual.cpp :4556: 1 us: [pid:1 tid: 0x2] ShaderName : aiter::dq_shuffle
"""
METADATA = """\
amdhsa.kernels:
  - .args:
      - .offset:         0
        .size:           8
    .symbol:         first.kd
    .wavefront_size: 64
  - .args:           []
    .symbol:         second.kd
    .wavefront_size: 32
"""


class LaunchLogTests(unittest.TestCase):
    def test_official_launches_with_sizes_and_arguments(self):
        first, second = capture_native.parse_launches(LOG)
        self.assertEqual(
            first["name"], "void aiter::norm_kernel<4, false>(float*, int)"
        )
        self.assertEqual(first["sizes"], {"grid": [2, 2, 4], "workgroup": [256, 1, 1]})
        self.assertEqual([a["value"] for a in first["arguments"]], [0x10, "0x60"])
        self.assertEqual([a["size"] for a in first["arguments"]], [8, 4])
        self.assertEqual(second["name"], "aiter::dq_shuffle")
        self.assertEqual(second["sizes"], {"grid": [4, 2, 2], "workgroup": [256, 1, 1]})
        self.assertEqual(
            [(a["name"], a["value"]) for a in second["arguments"]],
            [("dQ_acc", 0), ("ptr_seqstart_q", None)],
        )

    def test_official_names_and_dispatch_order(self):
        split = (
            "std::enable_if<true, void>::type ck_tile::kentry<ck_tile::Split<1>>(int)"
        )
        self.assertTrue(capture_native.is_official(split))
        self.assertFalse(capture_native.is_official("void at::native::reduce(int)"))
        matches = capture_native.dispatch_matches
        self.assertTrue(matches([split], ["ck_tile::Split<"]))
        self.assertFalse(matches([split, split], ["ck_tile::Split<"]))
        self.assertFalse(matches([split], ["ck_tile::Combine<"]))

    def test_only_the_marked_part_of_the_log_counts(self):
        mark = ":3:hip_memory.cpp :1 : 1 us: [pid:1 tid: 0x2] hipMemGetInfo ( 0x7f ) \n"
        self.assertEqual(
            capture_native.recorded_log("a\n" + mark + "b\n" + mark + "c\n"),
            "\nb\n",
        )
        with self.assertRaisesRegex(ValueError, "expected two marks"):
            capture_native.recorded_log("a\n" + mark)

    def test_kernel_without_a_launch_call_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "no launch call"):
            capture_native.parse_launches("x ShaderName : aiter::dq_shuffle\n")


class CodeObjectTests(unittest.TestCase):
    def test_metadata_of_one_kernel_among_many(self):
        entry = capture_native.kernel_entry(METADATA, "second")
        self.assertIn(".wavefront_size: 32", entry)
        self.assertNotIn("first", entry)
        with self.assertRaisesRegex(ValueError, "one metadata entry"):
            capture_native.kernel_entry(METADATA, "third")


if __name__ == "__main__":
    unittest.main()
