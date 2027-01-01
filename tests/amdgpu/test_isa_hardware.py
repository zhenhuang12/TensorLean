"""The device reports belong to the current cases, and the comparison behind them rejects wrong rules.

`docs/amdgpu/evidence/shared/isa-<gfx>.json` are the reports of `isa_hardware.py check`. The files
`isa-sample-<gfx>.json.xz` hold the device outputs of some of its cases, with the hashes in the report. A
mutant is a wrong rule: an instruction mutant of `IsaRun.lean`, or a changed line of `Accuracy.lean`. The
comparison with the stored outputs must fail for each. `python3 test_isa_hardware.py RAW` writes the sample.
"""

import copy
import json
import lzma
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import isa_hardware as hardware
import isa_launch

sys.path.insert(0, str(hardware.ROOT / "scripts/lint"))
import instructions  # noqa: E402

SHARED = hardware.ROOT / "docs/amdgpu/evidence/shared"
# The modules with the rules, each after those that it imports.
RULES = ["DevicePremises", "Accuracy"]
COMPILED = hardware.ROOT / "lean/.lake/build/lib/lean/AMDGPU"
TARGETS = ("gfx942", "gfx950")
CLANG = Path(os.environ.get("ROCM_PATH", "/opt/rocm")) / "llvm/bin/clang"
PROBE = """
import AMDGPU.Frontend
open AMDGPU.Frontend
def kept : File := code_object% "kept.hsaco"
def flushing : File := code_object% "flushing.hsaco"
def operands : File := code_object% "operands.hsaco"
def private_ : File := code_object% "private.hsaco"
def answer (file : File) : String := match file.onlyKernel with | .ok _ => "accepted" | .error message => message
#eval answer kept
#eval answer flushing
#eval answer operands
#eval match private_.onlyKernel >>= (·.abi) with
  | .ok abi => s!"{abi.privateBytes} {abi.userSgprCount}"
  | .error message => message
"""

# Each mutant with a case that must fail, on every target that has the case.
INSTRUCTION_MUTANTS = {
    "bf16 operands": ["v_cvt_pk_bf16", "nan_v_cvt_pk_bf16_f32"],
    "d16 half": ["ds_read_u16_d16", "global_load_ubyte_d16"],
    "sign of a narrow load": ["ds_read_i8_d16"],
    "approximate operand": [
        "v_exp_f32",
        "v_log_f32",
        "v_rcp_f32",
        "v_rcp_iflag_f32",
        "v_sqrt_f32",
        "v_rsq_f32",
    ],
    "binary64 outcomes": ["v_cmp_f64_f_eq_le_gt_lg", "v_cmp_f64_ge_o_u_nge_nlg"],
    "binary64 extrema": ["v_min_max_f64"],
    "binary64 rounding": ["v_round_f64"],
    "sign of a binary64 conversion": ["v_cvt_int_f64", "v_cvt_f64_int"],
    "binary16 half": ["v_fma_f16", "v_pk_f16"],
    "bf8 operands": ["v_cvt_pk_bf8_f32"],
    "wide atomic data": ["global_atomic_add_x2", "global_atomic_cmpswap_x2"],
    "approximate operation": ["v_exp_f32", "v_log_f32", "v_rcp_f32", "v_sqrt_f32"],
    "fmas operands": ["v_div_fmas_f32_scaled"],
    "bitop3 table": ["v_bitop3_b16"],
    "sign of a maximum": ["s_max_i32", "s_max_u32"],
    "atomic data": ["global_atomic_add_f32"],
    "fp8 operands": ["v_cvt_pk_fp8_f32"],
    "fp8 half": ["v_cvt_pk_fp8_f32_high"],
    "matrix factors": ["v_mfma_16x16x16_bf16"],
    "matrix addend": ["v_mfma_16x16x16_bf16", "v_mfma_16x16x16_partial_exec"],
    "zero for a missing lane": [
        "v_mov_dpp_keep_row_mirror_exec",
        "v_mov_dpp_keep_row_shr_3",
    ],
    "halves of a mixed operand": ["v_fma_mix_f32"],
    "VGPR index": ["v_mov_indexed"],
    "direction of a permutation": ["ds_permute"],
    "record of a buffer": ["buffer_idxen_x4"],
}
SPREAD = "v_mfma_16x16x16_spread"
SMALL = "v_mfma_16x16x32_fp8_fp8"
TINY = "v_mfma_16x16x32_bf8_bf8_tiny"
# Old and new text, a case that must fail, and the targets whose rule it changes.
RULE_MUTANTS = {
    "a zero addend is only special for 16-bit formats": (
        "if addend = 0 then sum", "if addend = 0 ∧ grouping = .whole then sum", TINY, TARGETS),
    "one place less": ("| .whole | .parity => 24", "| .whole | .parity => 23", SPREAD, TARGETS),
    "one place more in a half": ("| .halves => 13", "| .halves => 14", SMALL, ("gfx950",)),
    "products are rounded down": (
        "truncateTo (largest - places)", "floorTo (largest - places)", SPREAD, TARGETS),
    "a coarser grid": ("let grid := largest - 24", "let grid := largest - 23", SPREAD, TARGETS),
    "a large addend drops one more bit": ("(leading - 31)", "(leading - 30)", SPREAD, TARGETS),
    "a small addend is never dropped": ("leading + 2 ≤ coarse", "leading + 99 ≤ coarse", SMALL, TARGETS),
    "gfx942 splits like gfx950": ("| .gfx942 => .parity", "| .gfx942 => .halves", SMALL, ("gfx942",)),
    "gfx950 splits like gfx942": ("| .gfx950 => .halves", "| .gfx950 => .parity", SMALL, ("gfx950",)),
    "descending groups": ("((List.range ((products.length + size - 1) / size)).map",
                          "((List.range ((products.length + size - 1) / size)).reverse.map", SPREAD, TARGETS),
    "groups of 4": ("| .whole => 8\n", "| .whole => 4\n", SPREAD, TARGETS),
    "another transpose": ("lane.val % 16 / 4 + 4 * item.val", "lane.val % 16 / 4 + item.val",
                          "ds_read_b64_tr_b16", ("gfx950",)),
}  # fmt: skip


def sample_names():
    mutants = [name for names in INSTRUCTION_MUTANTS.values() for name in names]
    return dict.fromkeys(mutants + [row[2] for row in RULE_MUTANTS.values()])


def sample_path(target):
    return SHARED / f"isa-sample-{target}.json.xz"


def write_sample(raw):
    target = raw["target"]
    names = sample_names()
    sample = {
        case.name: {"code": case.reference or case.code,
                    "words": hardware.assemble(target, case.reference or case.code),
                    "outputs": raw["results"][case.name]}
        for case in hardware.cases(target) if case.name in names
    }  # fmt: skip
    text = json.dumps(sample, separators=(",", ":")).encode()
    sample_path(target).write_bytes(lzma.compress(text, preset=9))


# Cases that no device of the target has run. The report lacks them, and no registered row may name them.
NOT_RUN = {
    "gfx950": {
        f"v_mfma_{shape}_i8{suffix}"
        for shape in ("16x16x32", "32x32x16", "16x16x64", "32x32x32")
        for suffix in ("", "_addend", "_carry")
    },
    "gfx942": set(),
}


class Reports(unittest.TestCase):
    def test_reports(self):
        for target in TARGETS:
            with self.subTest(target=target):
                report = json.loads((SHARED / f"isa-{target}.json").read_text())
                cases = hardware.cases(target)
                self.assertLessEqual(NOT_RUN[target], {case.name for case in cases})
                cases = [case for case in cases if case.name not in NOT_RUN[target]]
                selected = {case.name: case for case in cases}
                self.assertEqual(report["target_id"].split(":")[0], target)
                from_launch = report["cases"].pop("dispatch_id")
                self.assertEqual(
                    from_launch, hardware.dispatch_id_case(report["launch"])
                )
                self.assertEqual(from_launch["failure_count"], 0)
                self.assertEqual(list(report["cases"]), list(selected))
                # Codes and inputs, too.
                self.assertEqual(report["cases_sha256"], hardware.digest(target, cases))
                self.assertEqual(report["failed_cases"], [])
                self.assertEqual(report["failed_sections"], {})
                self.assertEqual(report["failures"], [])
                for name, find in hardware.SECTIONS.items():
                    self.assertEqual(find(report[name]), [])
                for name, row in report["cases"].items():
                    checked = row["compared_with_model"] or row.get("left_to_device")
                    self.assertEqual(bool(checked), selected[name].modeled, name)
                    self.assertEqual(row["failure_count"], 0, name)

    def test_rows_name_cases_that_ran(self):
        for target in TARGETS:
            registered = [
                *instructions.INSTRUCTIONS.values(),
                *(row for key, row in instructions.TARGET_INSTRUCTIONS.items() if key[0] == target),
            ]
            named = {name for row in registered for name in row[1]}
            self.assertEqual(named & NOT_RUN[target], set(), target)

    def test_sections(self):
        """A wrong value in a section is found."""
        report = json.loads((SHARED / "isa-gfx942.json").read_text())
        operations = report["accuracy"]["operations"]
        changes = {
            "accuracy": [
                (operations["v_exp_f32"]["error_from_exact_ulp"], "highest", 1.01),
                (operations["v_log_f32"]["results"], "0x3f800000", "0x00000001"),
                (operations["v_rcp_f32"]["denormal_operands"], "same_as_zero", 5),
                (operations["v_rcp_iflag_f32"]["unexpected"], "count", 1),
                (
                    report["accuracy"]["unsigned_division_estimate"],
                    "largest_product_minus_2^32",
                    0,
                ),
            ],
            "launch": [
                (report["launch"], "mode_register", ["0x000003c0"]),
                (report["launch"], "dispatches", report["launch"]["dispatches"][1:]),
                (report["launch"]["dispatches"][0], "failures", ["wave 0"]),
                (report["launch"]["dispatches"][-1], "private_bytes", 0),
                (report["launch"]["flat_scratch"], "waves", 0),
                (report["launch"]["dispatch_id"]["dispatches"][1], "wrong_lanes", 1),
                (report["launch"]["dispatch_id"]["dispatches"][1], "id", 0),
            ],
            "waves": [
                (report["waves"]["poll"], "errors", 1),
                (report["waves"]["barrier"], "waves_per_stage", [0] * 12),
            ],
        }
        for section, wrong in changes.items():
            for holder, key, value in wrong:
                with self.subTest(section=section, key=key):
                    before = holder[key]
                    holder[key] = value
                    self.assertNotEqual(hardware.SECTIONS[section](report[section]), [])
                    holder[key] = before

    def test_dispatch_id_case(self):
        """Each way in which the numbered dispatches can fail is counted."""
        launch = json.loads((SHARED / "isa-gfx942.json").read_text())["launch"]
        rows = launch["dispatch_id"]["dispatches"]
        for key, value in (("wrong_lanes", 1), ("id", rows[0]["id"]), ("lanes", 1)):
            with self.subTest(key=key):
                before = rows[1][key]
                rows[1][key] = value
                self.assertEqual(hardware.dispatch_id_case(launch)["failure_count"], 1)
                rows[1][key] = before


class LaunchProbe(unittest.TestCase):
    @unittest.skipUnless(CLANG.exists(), "no AMDGPU assembler")
    def test_descriptor(self):
        """The front end accepts the descriptor of the launch probe, also with denormals flushed, but not with only
        the operands flushed."""
        source = isa_launch.assembly("gfx942")
        flushing = source.replace("denorm_mode_32 3", "denorm_mode_32 0")
        operands = source.replace("denorm_mode_32 3", "denorm_mode_32 1")
        private = isa_launch.assembly("gfx942", isa_launch.PRIVATE)
        files = {
            "kept": source,
            "flushing": flushing,
            "operands": operands,
            "private": private,
        }
        with tempfile.TemporaryDirectory(dir="/tmp") as directory:
            directory = Path(directory)
            for name, text in files.items():
                (directory / f"{name}.s").write_text(text)
                isa_launch.assemble(CLANG, "gfx942", directory / f"{name}.s", directory / f"{name}.hsaco")  # fmt: skip
            program = directory / "Probe.lean"
            program.write_text(PROBE)
            output = subprocess.run(
                ["lake", "env", "lean", program], cwd=hardware.ROOT / "lean",
                capture_output=True, text=True, check=False,
            )  # fmt: skip
        *accepted, rejected, interface = output.stdout.splitlines()
        self.assertEqual(accepted, ['"accepted"'] * 2)
        self.assertIn("FLOAT_DENORM_MODE_32 is 1, expected 0 or 3", rejected)
        self.assertEqual(interface, '"180 6"')


class Comparison(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.samples, cls.cases, cls.models = {}, {}, {}
        for target in TARGETS:
            sample = json.loads(lzma.decompress(sample_path(target).read_bytes()))
            cls.samples[target] = sample
            cls.cases[target] = {
                case.name: case
                for case in hardware.cases(target)
                if case.name in sample_names()
            }
            cls.models[target] = cls.predict(target, list(sample))

    @classmethod
    def predict(cls, target, names, **mutation):
        words = {name: cls.samples[target][name]["words"] for name in names}
        selected = [cls.cases[target][name] for name in names]
        return hardware.predict(target, selected, words=words, **mutation)

    def failures(self, target, name, outputs, model):
        return hardware.compare(self.cases[target][name], outputs, model)[0]

    def test_sample(self):
        """The stored outputs are those of the report and agree with the model."""
        for target, sample in self.samples.items():
            report = json.loads((SHARED / f"isa-{target}.json").read_text())
            self.assertEqual(set(sample), set(self.cases[target]))
            for name, row in sample.items():
                with self.subTest(target=target, name=name):
                    case = self.cases[target][name]
                    self.assertEqual(row["code"], case.reference or case.code)
                    self.assertEqual(
                        hardware.result_digest(row["outputs"]),
                        report["cases"][name]["outputs_sha256"],
                    )
                    self.assertEqual(
                        self.failures(
                            target, name, row["outputs"], self.models[target][name]
                        ),
                        [],
                    )

    def test_wrong_outputs(self):
        """Outputs that move by one lane are found in every case, also those that no model result covers."""
        for target, sample in self.samples.items():
            for name, row in sample.items():
                with self.subTest(target=target, name=name):
                    moved = copy.copy(row["outputs"])
                    moved = moved[1:] + moved[:1]
                    self.assertTrue(
                        self.failures(target, name, moved, self.models[target][name])
                    )

    def test_instruction_mutants(self):
        for mutant, names in INSTRUCTION_MUTANTS.items():
            for target, sample in self.samples.items():
                known = [name for name in names if name in sample]
                if not known:
                    continue
                model = self.predict(target, known, mutant=mutant)
                for name in known:
                    with self.subTest(mutant=mutant, target=target, name=name):
                        outputs = sample[name]["outputs"]
                        self.assertTrue(
                            self.failures(target, name, outputs, model[name])
                        )

    def test_rule_mutants(self):
        sources = {name: (hardware.ROOT / f"lean/AMDGPU/Semantics/{name}.lean").read_text() for name in RULES}  # fmt: skip
        for mutant, (old, new, name, targets) in RULE_MUTANTS.items():
            self.assertEqual(sum(source.count(old) for source in sources.values()), 1, mutant)  # fmt: skip
            with tempfile.TemporaryDirectory(dir="/tmp") as directory:
                # Lean takes every AMDGPU module from the first directory that has one, so link the others.
                library = Path(directory) / "AMDGPU"
                shutil.copytree(COMPILED, library, copy_function=os.symlink)
                changed = [old in source for source in sources.values()].index(True)
                for rule in RULES[changed:]:
                    for compiled in library.glob(f"Semantics/{rule}.*"):
                        compiled.unlink()
                for rule in RULES[changed:]:
                    module = library / f"Semantics/{rule}.lean"
                    module.write_text(sources[rule].replace(old, new))
                    subprocess.run(
                        ["lake", "env", "lean", "-R", directory, module, "-o", module.with_suffix(".olean"),
                         "-i", module.with_suffix(".ilean")],
                        cwd=hardware.ROOT / "lean", stdout=subprocess.DEVNULL, check=True,
                    )  # fmt: skip
                for target in targets:
                    with self.subTest(mutant=mutant, target=target):
                        model = self.predict(target, [name], library=directory)
                        outputs = self.samples[target][name]["outputs"]
                        self.assertTrue(
                            self.failures(target, name, outputs, model[name])
                        )


if __name__ == "__main__":
    if len(sys.argv) == 2 and os.path.exists(sys.argv[1]):
        write_sample(json.loads(Path(sys.argv[1]).read_text()))
    else:
        unittest.main()
