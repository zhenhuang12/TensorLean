"""Bind certificates to captured programs across the three Lean packages."""

import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/amdgpu"))
sys.path.insert(0, str(ROOT / "scripts/lint"))
import baseline
import contracts
import verify
from capture import kernel_symbols

SYMBOL = "_bwd_preprocess"
INSTANCE = "AMDGPU/gfx950/AITER/_bwd_preprocess/sample"
SOURCE = "proofs/FA2/flash_bwd_dot_do_o_kernel/d091f5de45/Goal.lean"
STATEMENT = "AMDGPU/AITER/Expected.lean"
AMD_LIBRARIES = {
    "lean": ("AMDGPUCore", "AMDGPU.Target"),
    "specs": ("AMDGPUSpecs", "AMDGPU.AITER.+"),
    "proofs": ("AMDGPUProofs", "AMDGPU.gfx950.+"),
}


def temporary(test):
    folder = tempfile.TemporaryDirectory(prefix="tensorlean-binding-", dir="/tmp")
    test.addCleanup(folder.cleanup)
    return Path(folder.name)


def extract_kernel(archive, folder):
    """Copy the recorded _bwd_preprocess artifacts and return the capture record."""
    with ZipFile(ROOT / "docs/amdgpu/evidence" / archive) as source:
        data = json.loads(source.read("capture.json"))
        digest = data["launches"][1]["code_object_sha256"]
        folder.mkdir(parents=True)
        for name in ("kernel.hsaco", "kernel.json"):
            (folder / name).write_bytes(source.read(f"{digest}/{name}"))
    return data


class LakeTests(unittest.TestCase):
    def setUp(self):
        self.root = temporary(self)
        # The proof fixture reuses the specs file, so no certificate checkout is needed.
        for package in AMD_LIBRARIES:
            name = "lean" if package == "lean" else "specs"
            path = self.root / package / "lakefile.toml"
            (path.parent / "AMDGPU").mkdir(parents=True)
            path.write_bytes(
                baseline.git(ROOT, "show", f"{baseline.MAIN}:{name}/lakefile.toml")
            )
        self.proofs = self.root / "proofs"
        for name, value in (
            ("PROOFS", self.commit(self.proofs)),
            ("MAIN", self.commit(self.root)),
        ):
            replacement = patch.object(baseline, name, value)
            replacement.start()
            self.addCleanup(replacement.stop)
        for package, (library, glob) in AMD_LIBRARIES.items():
            self.append(
                package, f'\n[[lean_lib]]\nname = "{library}"\nglobs = ["{glob}"]\n'
            )

    def commit(self, folder):
        git = [
            "git",
            "-C",
            folder,
            "-c",
            "user.name=T",
            "-c",
            "user.email=t@example.org",
        ]
        subprocess.run([*git, "init", "-q"], check=True)
        subprocess.run([*git, "add", "*lakefile.toml"], check=True)
        subprocess.run([*git, "commit", "-qm", "baseline"], check=True)
        return baseline.git(folder, "rev-parse", "HEAD").decode().strip()

    def append(self, package, text):
        with (self.root / package / "lakefile.toml").open("a") as stream:
            stream.write(text)

    def reject(self, message):
        with self.assertRaisesRegex(ValueError, message):
            baseline.check_inputs(self.root, self.proofs)

    def test_only_amdgpu_libraries_are_accepted(self):
        baseline.check_inputs(self.root, self.proofs)

    def test_later_core_layer(self):
        path = self.root / "lean/lakefile.toml"
        path.write_text(
            path.read_text().replace(
                '["AMDGPU.Target"]', '["AMDGPU.Target", "AMDGPU.Symbolic.+"]'
            )
        )
        baseline.check_inputs(self.root, self.proofs)

    def test_changed_ptx_option(self):
        path = self.root / "lean/lakefile.toml"
        original = path.read_text()
        path.write_text(
            original.replace("autoImplicit = false", "autoImplicit = true", 1)
        )
        self.reject("PTX Lake configuration changed")

    def test_other_additions(self):
        for package in AMD_LIBRARIES:
            path = self.root / package / "lakefile.toml"
            original = path.read_text()
            for text in (
                "\n[leanOptions]\ndebug.skipKernelTC = true\n",
                '\n[[require]]\nname = "other"\npath = "/tmp/other"\n',
                '\n[[lean_lib]]\nname = "Other"\nglobs = ["Other.+"]\n',
                'moreLeanArgs = ["-DwarningAsError=false"]\n',
            ):
                with self.subTest(package=package, text=text):
                    path.write_text(original + text)
                    self.reject("unexpected Lake configuration")
            path.write_text(original)

    def test_library_cannot_claim_another_subtree(self):
        for package, glob in (
            ("lean", "AMDGPU.+"),
            ("lean", "AMDGPU.gfx950.+"),
            ("specs", "AMDGPU.Semantics.+"),
            ("specs", "CUDA.+"),
            ("proofs", "AMDGPU.AITER.+"),
        ):
            path = self.root / package / "lakefile.toml"
            original = path.read_text()
            path.write_text(original.replace(AMD_LIBRARIES[package][1], glob))
            with self.subTest(package=package, glob=glob):
                self.reject("cannot own|unexpected Lake configuration")
            path.write_text(original)

    def test_lean_configuration_takes_precedence(self):
        (self.proofs / "lakefile.lean").touch()
        self.reject("unexpected Lake configuration.*lakefile.lean")

    def test_module_without_target(self):
        path = self.root / "lean/AMDGPU/Symbolic/Term.lean"
        path.parent.mkdir(parents=True)
        path.touch()
        self.reject("no Lake target builds AMDGPU.Symbolic.Term")


class ProgramTests(unittest.TestCase):
    def setUp(self):
        self.proofs = temporary(self)
        self.folder = self.proofs / INSTANCE
        self.data = extract_kernel("fa2-delta-gfx950-git-head.zip", self.folder)
        self.program, self.words = verify.read_program(self.folder, SYMBOL, "gfx950")
        self.contract = contracts.Contract(
            f"{INSTANCE}/Goal.lean", {}, verify.program_digest(self.program)
        )
        self.record = {"program": self.program, "launches": self.data["launches"]}

    def edit(self, part, offset):
        """Flip one bit of the kernel or descriptor and record the new file digest."""
        path = self.folder / "kernel.hsaco"
        binary = bytearray(path.read_bytes())
        content = kernel_symbols(bytes(binary), SYMBOL)[part][1]
        self.assertEqual(binary.count(content), 1)
        binary[binary.index(content) + offset] ^= 1
        path.write_bytes(binary)
        self.data["launches"][1]["code_object_sha256"] = verify.sha256(path)

    def reject(self, message):
        with self.assertRaisesRegex(ValueError, message):
            verify.bound_program(self.contract, self.record, self.proofs)

    def test_values_come_from_the_code_object(self):
        values = verify.bound_program(self.contract, self.record, self.proofs)
        self.assertEqual(len(values["words"]), 544)
        self.assertEqual(values["descriptor"][:3], [0, 0, 80])
        self.assertEqual(values["kernargs"][-1], [72, 8])
        self.assertEqual((values["num_warps"], values["shared"]), (8, 256))
        binary = (self.folder / "kernel.hsaco").read_bytes()
        self.assertEqual(values["file"]["size"], len(binary))
        self.assertEqual(
            int(values["file"]["bits"], 16), int.from_bytes(binary, "little")
        )

    def test_rebuilt_object_has_the_same_identity(self):
        other = self.proofs / "other"
        extract_kernel("fa2-delta-gfx950.zip", other)
        self.assertNotEqual(
            verify.sha256(other / "kernel.hsaco"),
            verify.sha256(self.folder / "kernel.hsaco"),
        )
        self.assertEqual(
            verify.read_program(other, SYMBOL, "gfx950"), (self.program, self.words)
        )

    def test_flipped_code_word(self):
        self.edit(0, 40)
        self.reject(r"differs from the evidence: \['text_sha256'\]")
        self.record["program"] = verify.read_program(self.folder, SYMBOL, "gfx950")[0]
        self.reject("differs from the contract")

    def test_changed_descriptor_byte(self):
        self.edit(1, 48)
        self.reject(r"differs from the evidence: \['descriptor'\]")
        self.record["program"] = verify.read_program(self.folder, SYMBOL, "gfx950")[0]
        self.reject("differs from the contract")

    def test_wrong_target(self):
        with self.assertRaisesRegex(ValueError, "do not match gfx942"):
            verify.read_program(self.folder, SYMBOL, "gfx942")

    def test_changed_launch_configuration(self):
        path = self.folder / "kernel.json"
        config = json.loads(path.read_text())
        path.write_text(json.dumps({**config, "shared": 128}))
        self.reject(r"differs from the evidence: \['shared'\]")
        path.write_text(json.dumps({**config, "num_warps": 4}))
        self.reject("inconsistent launch metadata")

    def test_code_object_must_be_the_recorded_one(self):
        self.data["launches"][1]["code_object_sha256"] = "0" * 64
        self.reject("not the code object recorded")

    def test_dispatch_is_selected_by_content(self):
        bindings = [(self.contract, self.record)]
        self.assertEqual(
            verify.select_dispatch(bindings, SOURCE, self.data, [self.program]),
            bindings,
        )
        other = {**self.program, "num_warps": 4}
        for programs in ([], [other], [self.program, other]):
            with self.assertRaisesRegex(ValueError, "unregistered dispatch"):
                verify.select_dispatch(bindings, SOURCE, self.data, programs)


class UsesTests(unittest.TestCase):
    """`uses.json` says which variants and configs compile to the code object."""

    def test_uses_belong_to_the_program(self):
        folder = temporary(self) / "kernel"
        extract_kernel("fa2-delta-gfx950-git-head.zip", folder)
        plain, _ = verify.read_program(folder, SYMBOL, "gfx950")
        self.assertNotIn("places", plain)
        digests = {verify.program_digest(plain)}
        for places in ([[2, 0]], [[2, 1]]):
            (folder / "uses.json").write_text(json.dumps(places))
            program, _ = verify.read_program(folder, SYMBOL, "gfx950")
            self.assertEqual(program["places"], places)
            digests.add(verify.program_digest(program))
        self.assertEqual(len(digests), 3)


class AssemblyTests(unittest.TestCase):
    """AITER's assembly objects have no launch file and no size for the function symbol."""

    SYMBOL = "_ZN5aiter30fmha_bwd_hd128_dq_convert_bf16E"

    def setUp(self):
        self.folder = temporary(self)
        archive = ROOT / "docs/amdgpu/evidence/captures-gfx950.zip"
        with ZipFile(archive) as captures:
            names = captures.namelist()
            (name,) = [n for n in names if n.startswith("objects/39fec8ed60")]
            self.binary = captures.read(name)
        (self.folder / "kernel.hsaco").write_bytes(self.binary)

    def read(self, target="gfx950"):
        return verify.read_program(self.folder, self.SYMBOL, target)

    def test_launch_comes_from_the_metadata(self):
        program, words = self.read()
        self.assertEqual((program["num_warps"], program["shared"]), (4, 40960))
        self.assertEqual(program["descriptor"][:3], [40960, 0, 0])
        self.assertEqual(program["kernarg_bytes"], 192)
        self.assertEqual(
            program["text_sha256"],
            hashlib.sha256(
                b"".join(word.to_bytes(4, "little") for word in words)
            ).hexdigest(),
        )

    def test_wrong_target(self):
        with self.assertRaisesRegex(ValueError, "do not match gfx942"):
            self.read("gfx942")

    def test_missing_launch_file_of_a_triton_kernel(self):
        other = self.folder / "triton"
        extract_kernel("fa2-delta-gfx950-git-head.zip", other)
        (other / "kernel.json").unlink()
        with self.assertRaisesRegex(ValueError, "inconsistent launch metadata"):
            verify.read_program(other, SYMBOL, "gfx950")


class CertificateFixture(unittest.TestCase):
    def setUp(self):
        self.root = temporary(self)
        self.proofs = self.root / "proofs"
        for package, (library, glob) in AMD_LIBRARIES.items():
            folder = self.root / package
            folder.mkdir()
            shutil.copyfile(ROOT / "lean-toolchain", folder / "lean-toolchain")
            require = {"specs": "lean", "proofs": "specs"}.get(package)
            (folder / "lakefile.toml").write_text(
                f'name = "{package}"\n'
                + (
                    f'[[require]]\nname = "{require}"\npath = "../{require}"\n'
                    if require
                    else ""
                )
                + f'[[lean_lib]]\nname = "{library}"\nglobs = ["{glob}"]\n'
            )
        target = self.root / "lean/AMDGPU/Target.lean"
        target.parent.mkdir()
        shutil.copyfile(ROOT / "lean/AMDGPU/Target.lean", target)
        statement = self.root / "specs" / STATEMENT
        statement.parent.mkdir(parents=True)
        statement.write_text(
            "import AMDGPU.Target\n"
            "def Test.Runs (words descriptor : List Nat) (target : AMDGPU.Target)\n"
            "    (kernargs : List (Nat × Nat)) (num_warps : Nat) : Prop :=\n"
            "  words.length = 544 ∧ descriptor.length = 16 ∧ target.lanes = 64 ∧\n"
            "    kernargs.length = 14 ∧ num_warps = 8\n"
            "def Test.Weaker (words descriptor : List Nat) : Prop :=\n"
            "  words.length + descriptor.length = 560\n"
        )
        self.folder = self.proofs / INSTANCE
        self.data = extract_kernel("fa2-delta-gfx950-git-head.zip", self.folder)
        self.program, self.words = verify.read_program(self.folder, SYMBOL, "gfx950")
        self.contract = contracts.Contract(
            f"{INSTANCE}/Goal.lean",
            {"goal": contracts.Check(STATEMENT, "Test.Runs", "Test.runs")},
            verify.program_digest(self.program),
        )
        replacement = patch.object(verify, "ROOT", self.root)
        replacement.start()
        self.addCleanup(replacement.stop)

    def audit(self):
        values = {**self.program, "words": self.words}
        return verify.audit_module(self.contract, self.proofs, values)

    def reject(self, message, error=RuntimeError):
        with self.assertRaisesRegex(error, message):
            self.audit()


@unittest.skipUnless(shutil.which("lake"), "requires the pinned Lean toolchain")
class CertificateTests(CertificateFixture):
    def certify(self, words=None, descriptor=None, theorem=None):
        pairs = ", ".join(f"({a}, {b})" for a, b in self.program["kernargs"])
        (self.folder / "Goal.lean").write_text(
            "import AMDGPU.AITER.Expected\n"
            f"def words : List Nat := {words or self.words}\n"
            f"def descriptor : List Nat := {descriptor or self.program['descriptor']}\n"
            f"def kernargs : List (Nat × Nat) := [{pairs}]\n"
            + (
                theorem
                or "theorem Test.runs : Test.Runs words descriptor .gfx950 kernargs 8 := by\n"
                "  unfold Test.Runs; decide +kernel\n"
            )
        )

    def test_row_replays_all_three_packages(self):
        self.certify()
        origin = {
            k: self.data[k] for k in ("repository", "revision", "entry", "backend")
        }
        record = {
            "certificate": self.contract.module,
            "declarations": {},
            "program": self.program,
            "launches": [{**origin, **row} for row in self.data["launches"]],
        }
        (self.root / "evidence").mkdir()
        (self.root / "evidence/row.json").write_text(json.dumps(record))
        (self.root / "coverage.tsv").write_text(
            f"kind\tsource\tgfx950\ngoal\t{SOURCE}\tpass@row.json\n"
        )
        # A rebuilt capture has other file digests and the same programs.
        rebuilt = json.loads(json.dumps(self.data))
        for row in rebuilt["launches"]:
            row["code_object_sha256"] = hashlib.sha256(
                row["symbol"].encode()
            ).hexdigest()
        with (
            patch.dict(contracts.CONTRACTS, {("gfx950", SOURCE): self.contract}),
            patch.object(verify, "DOCS", self.root),
        ):
            result = verify.verify_certificates(
                self.proofs, "gfx950", rebuilt, full=True, programs=[self.program]
            )
        self.assertEqual(result["certificates"], 1)
        self.assertEqual(
            result["kernel_replay"][str(self.proofs)],
            [
                "AMDGPU.AITER.Expected",
                "AMDGPU.Target",
                verify.module_name(self.contract.module),
            ],
        )

    def test_certificate_about_other_code(self):
        words = list(self.words)
        words[10] ^= 1
        self.certify(words=words)
        self.reject("type mismatch: words in Test.runs")

    def test_certificate_about_another_descriptor(self):
        descriptor = list(self.program["descriptor"])
        descriptor[12] ^= 1
        self.certify(descriptor=descriptor)
        self.reject("type mismatch: descriptor in Test.runs")

    def test_certificate_for_another_target(self):
        self.certify()
        path = self.folder / "Goal.lean"
        path.write_text(path.read_text().replace(".gfx950", ".gfx942"))
        self.reject("type mismatch: target in Test.runs")

    def test_theorem_of_another_type(self):
        self.certify(
            theorem="theorem Test.runs : Test.Weaker words descriptor := by\n"
            "  unfold Test.Weaker; decide +kernel\n"
        )
        self.reject("type mismatch: Test.runs does not prove the registered Test.Runs")

    def test_extra_axiom(self):
        self.certify(
            theorem="axiom Test.assumed : Test.Runs words descriptor .gfx950 kernargs 8\n"
            "theorem Test.runs : Test.Runs words descriptor .gfx950 kernargs 8 :=\n"
            "  Test.assumed\n"
        )
        self.reject(r"unexpected axioms: \['Test.assumed'\]", ValueError)

    def test_statement_must_name_captured_values(self):
        self.certify()
        path = self.root / "specs" / STATEMENT
        path.write_text(path.read_text().replace("num_warps", "waves"))
        self.reject("cannot bind parameter waves")

    def test_statement_must_use_captured_values(self):
        self.certify()
        path = self.root / "specs" / STATEMENT
        path.write_text(path.read_text().replace("words.length = 544", "True"))
        self.reject("Test.Runs does not use its parameter words")

    def test_every_statement_binds_the_program(self):
        self.certify()
        path = self.root / "specs" / STATEMENT
        path.write_text(path.read_text() + "def Test.Safe : Prop := True\n")
        goal = self.folder / "Goal.lean"
        goal.write_text(goal.read_text() + "theorem Test.safe : Test.Safe := trivial\n")
        self.contract.checks["safe"] = contracts.Check(
            STATEMENT, "Test.Safe", "Test.safe"
        )
        self.reject("Test.Safe does not bind the captured program", ValueError)

    def test_stale_build_output(self):
        self.certify()
        self.audit()
        compiled = self.proofs / ".lake/build/lib/lean" / INSTANCE
        saved = {file: file.read_bytes() for file in compiled.glob("Goal.*")}
        self.certify(words=[self.words[0] ^ 1, *self.words[1:]])
        # Lake accepts restored outputs whose trace names the present source.
        with self.assertRaisesRegex(RuntimeError, "type mismatch: words in Test.runs"):
            self.audit()
        trace = (compiled / "Goal.trace").read_bytes()
        for file, content in saved.items():
            file.write_bytes(content)
        (compiled / "Goal.trace").write_bytes(trace)
        verify.REBUILT.clear()
        self.reject("type mismatch: words in Test.runs")

    def test_missing_module(self):
        self.certify()
        _, owners = self.audit()
        core = self.root / "lean/AMDGPU"
        (self.root / "lean/.lake/build/lib/lean/AMDGPU/Target.olean").unlink()
        with self.assertRaisesRegex(
            ValueError, "missing compiled module AMDGPU.Target"
        ):
            verify.replay_modules(owners, self.proofs)
        (core / "Target.lean").unlink()
        self.reject("missing module AMDGPU.Target", ValueError)

    def test_module_owned_twice(self):
        self.certify()
        copy = self.proofs / STATEMENT
        copy.parent.mkdir(parents=True)
        shutil.copyfile(self.root / "specs" / STATEMENT, copy)
        self.reject("AMDGPU.AITER.Expected is defined by several packages", ValueError)


@unittest.skipUnless(shutil.which("lake"), "requires the pinned Lean toolchain")
class FileCertificateTests(CertificateFixture):
    """A statement about a `File` is bound to the bytes that verify.py reads itself."""

    def setUp(self):
        super().setUp()
        reader = self.root / "lean/AMDGPU/Frontend/CodeObject.lean"
        reader.parent.mkdir()
        shutil.copyfile(ROOT / "lean/AMDGPU/Frontend/CodeObject.lean", reader)
        lakefile = self.root / "lean/lakefile.toml"
        lakefile.write_text(
            lakefile.read_text().replace(
                '["AMDGPU.Target"]', '["AMDGPU.Target", "AMDGPU.Frontend.CodeObject"]'
            )
        )
        # Every fixture file below keeps the size and the ELF magic, so the theorem itself always holds.
        (self.root / "specs" / STATEMENT).write_text(
            "import AMDGPU.Frontend.CodeObject\n"
            "import AMDGPU.Target\n"
            "def Test.Runs (file : AMDGPU.Frontend.File) (target : AMDGPU.Target) : Prop :=\n"
            "  0 < file.size ∧ file.field 0 4 = 0x464c457f ∧ target.lanes = 64\n"
        )

    def certify(self, name="kernel.hsaco", target="gfx950"):
        (self.folder / "Goal.lean").write_text(
            "import AMDGPU.AITER.Expected\n"
            f'def captured : AMDGPU.Frontend.File := code_object% "{name}"\n'
            f"theorem Test.runs : Test.Runs captured .{target} := by\n"
            "  unfold Test.Runs; decide +kernel\n"
        )

    def audit(self):
        record = {"program": self.program, "launches": self.data["launches"]}
        values = verify.bound_program(self.contract, record, self.proofs)
        return verify.audit_module(self.contract, self.proofs, values)

    def test_captured_file(self):
        self.certify()
        self.audit()

    def test_one_flipped_byte(self):
        binary = bytearray((self.folder / "kernel.hsaco").read_bytes())
        for offset in (len(binary) - 1, len(binary) // 2, 4):
            with self.subTest(offset=offset):
                changed = bytearray(binary)
                changed[offset] ^= 0xFF
                (self.folder / "changed.hsaco").write_bytes(changed)
                self.certify("changed.hsaco")
                self.reject("type mismatch: file in Test.runs")

    def test_another_capture(self):
        # The same program in a rebuilt file, and the program for the other target.
        for archive in ("fa2-delta-gfx950.zip", "fa2-delta-gfx942-git-head.zip"):
            with self.subTest(archive=archive):
                other = self.root / archive
                extract_kernel(archive, other)
                shutil.copyfile(other / "kernel.hsaco", self.folder / "other.hsaco")
                self.certify("other.hsaco")
                self.reject("type mismatch: file in Test.runs")

    def test_another_target(self):
        self.certify(target="gfx942")
        self.reject("type mismatch: target in Test.runs")

    def test_changed_captured_file(self):
        """The certificate follows the changed file, the evidence does not."""
        path = self.folder / "kernel.hsaco"
        binary = bytearray(path.read_bytes())
        binary[-1] ^= 1
        path.write_bytes(binary)
        self.certify()
        self.reject("not the code object recorded", ValueError)


if __name__ == "__main__":
    unittest.main()
