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
        for name in (
            "_ZN7ck_tile6kentryILi1ENS_19GroupedFlatmmKernelE",
            "opus_gemm_gfx950_mxfp8_k_grouped_tn_f32",
            "fmha_fwd_d64_bf16_combine(FmhaFwdCombineParams)",
        ):
            self.assertTrue(capture_native.is_official(name))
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


class CaseTests(unittest.TestCase):
    def test_default_cases_need_no_further_setup(self):
        names = capture_native.default_cases("gfx950")
        self.assertIn("asm-bwd", names)
        for name in ("ck-splitkv", "ck-paged-varlen", "native-splitkv-16"):
            self.assertNotIn(name, names)
        self.assertIn("native-splitkv-16", capture_native.default_cases("gfx942"))

    def test_example_runs_with_validation_and_the_requested_splits(self):
        command = capture_native.example_command("bin", {"num_splits": 64})
        self.assertEqual(command[0], "bin")
        self.assertIn("-v=1", command)
        self.assertIn("-num_splits=64", command)


class CodeObjectTests(unittest.TestCase):
    def test_only_pc_relative_distances_are_cleared(self):
        def code(distance, constant):
            # s_getpc_b64 s[2:3], s_add_u32 s2, s2, distance, s_mov_b32 s4, constant
            words = [0xBE821C00, 0x8002FF02, distance, 0xBE8400FF, constant]
            return b"".join(word.to_bytes(4, "little") for word in words)

        clear = capture_native.without_addresses
        self.assertEqual(clear(code(16, 7)), clear(code(32, 7)))
        self.assertNotEqual(clear(code(16, 7)), clear(code(16, 8)))

    def test_metadata_of_one_kernel_among_many(self):
        entry = capture_native.kernel_entry(METADATA, "second")
        self.assertIn(".wavefront_size: 32", entry)
        self.assertNotIn("first", entry)
        with self.assertRaisesRegex(ValueError, "one metadata entry"):
            capture_native.kernel_entry(METADATA, "third")


if __name__ == "__main__":
    unittest.main()
