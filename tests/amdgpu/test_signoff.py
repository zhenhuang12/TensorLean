"""Regression tests for the review findings. All fixtures live outside the repositories."""

import contextlib
import io
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch
from zipfile import BadZipFile, ZipFile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/amdgpu"))
sys.path.insert(0, str(ROOT / "scripts/lint"))
import baseline
import contracts
import verify
from capture import SOURCE_TREES, python_tree


class SignoffTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory(dir="/tmp")
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.source = "proofs/FA2/flash_bwd_dot_do_o_kernel/d091f5de45/Goal.lean"
        self.entry = "AMDGPU/gfx950/Test/Negative/Example/Goal.lean"

    def test_empty_contract_rejects_self_report(self):
        record = {"target": "gfx950", "sources": [self.source]}
        for kind in ["lean", "instr", "specs", "lowered", "shared", "goal", "disproof"]:
            with (
                self.subTest(kind=kind),
                self.assertRaisesRegex(ValueError, "no independent checks"),
            ):
                contracts.check_contract(record, "gfx950", self.source, kind, [], ROOT)

    def test_reject_self_selected_true(self):
        check = contracts.Check(
            "AMDGPU/Frontend/Launch.lean", "Test.Expected", "Test.result"
        )
        rule = contracts.Contract(self.entry, {"sourceThm": check}, "a" * 64)
        record = {
            "certificate": self.entry,
            "declarations": {
                "sourceThm": {
                    "theorem": "True.intro",
                    "statement": "True",
                    "outcome": "proved",
                }
            },
        }
        with (
            patch.dict(contracts.CONTRACTS, {("gfx950", self.source): rule}),
            self.assertRaisesRegex(ValueError, "unapproved statement"),
        ):
            contracts.check_contract(
                record, "gfx950", self.source, "goal", ["sourceThm"], ROOT
            )

    def test_hardware_must_match_configuration_and_all_launches(self):
        archive = verify.DOCS / "evidence/fa2-delta-gfx950.zip"
        with ZipFile(archive) as fixture:
            data = json.loads(fixture.read("capture.json"))
        data["source_trees"] = SOURCE_TREES[data["revision"]]
        rule = contracts.Contract(self.entry, {}, contracts.capture_digest(data))
        layers = {k: data[k] for k in ("repository", "revision", "entry", "backend")}
        record = {"launches": [{**layers, **r} for r in data["launches"]]}
        verify.match_capture(rule, record, data)
        with self.assertRaisesRegex(ValueError, "launches"):
            verify.match_capture(rule, {"launches": record["launches"][:1]}, data)
        data["seed"] += 1
        with self.assertRaisesRegex(ValueError, "configuration"):
            verify.match_capture(rule, record, data)

    def test_untracked_tree_changes(self):
        fwd = self.root / "fwd_prefill.py"
        fwd.write_text("# fixture")
        original = python_tree(self.root)
        fwd.write_text("# changed")
        self.assertNotEqual(original, python_tree(self.root))
        before = python_tree(self.root)
        (self.root / "utils.py").touch()
        self.assertNotEqual(before, python_tree(self.root))

    def test_incremental_certificate_inventory(self):
        (self.root / "evidence").mkdir()
        (self.root / "coverage.tsv").write_text(
            "kind\tsource\tgfx950\n" + f"goal\t{self.source}\tpartial@draft.json\n"
        )
        (self.root / "evidence/draft.json").write_text(
            json.dumps(
                {
                    "target": "gfx950",
                    "sources": [self.source],
                    "certificate": self.entry,
                }
            )
        )
        path = self.root / self.entry
        path.parent.mkdir(parents=True)
        path.touch()
        with patch.object(verify, "DOCS", self.root):
            result = verify.verify_certificates(self.root, "gfx950", None)
            self.assertEqual(result["pending"], [self.entry])
            self.assertEqual(result["certificates"], 0)
            with self.assertRaisesRegex(ValueError, "no registered production"):
                verify.verify_certificates(self.root, "gfx950", None, full=True)
            (path.parent / "BugDisproof.lean").touch()
            with self.assertRaisesRegex(ValueError, "unmapped"):
                verify.verify_certificates(self.root, "gfx950", None)

    def test_git_snapshot_and_weakened_theorem(self):
        def git(*args):
            return subprocess.check_output(
                ["git", "-C", self.root, *args], text=True
            ).strip()

        git("init", "-q")
        path = self.root / "FA2/Goal.lean"
        path.parent.mkdir()
        path.write_text("theorem proof : 1 = 1 := rfl\n")
        git("add", "FA2")
        git(
            "-c",
            "user.name=Test",
            "-c",
            "user.email=review@example.org",
            "commit",
            "-qm",
            "fixture",
        )
        base = git("rev-parse", "HEAD")
        clean = baseline.snapshot(self.root)
        (self.root / "other").write_text("untracked")
        self.assertNotEqual(clean, baseline.snapshot(self.root))
        path.write_text("theorem proof : True := True.intro\n")
        with (
            patch.object(baseline, "MAIN", base),
            patch.object(baseline, "PROOFS", base),
            self.assertRaisesRegex(ValueError, "PTX inputs differ"),
        ):
            baseline.check_inputs(self.root, self.root)

    def test_failures_are_reported(self):
        for error in (
            AssertionError("reference mismatch"),
            BadZipFile("broken archive"),
        ):
            out = self.root / type(error).__name__
            with (
                patch.object(verify, "capture", side_effect=error),
                patch.object(
                    sys,
                    "argv",
                    [
                        "verify.py",
                        "--target",
                        "gfx950",
                        "--hardware",
                        "--output",
                        str(out),
                    ],
                ),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                self.assertEqual(verify.main(), 1)
            report = json.loads((out / "report.json").read_text())
            self.assertEqual(report["status"], "failed")
            self.assertIn(str(error), report["error"])

    def test_open_rows_block_full_before_hardware(self):
        inventory = {"baseline": {}, "targets": {"gfx950": {"rows": {"open": 1}}}}
        out = self.root / "full"
        with (
            patch.object(verify, "run", return_value=json.dumps(inventory)),
            patch.object(verify, "capture") as hardware,
            patch.object(
                sys,
                "argv",
                ["verify.py", "--target", "gfx950", "--full", "--output", str(out)],
            ),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            self.assertEqual(verify.main(), 1)
        hardware.assert_not_called()
        report = json.loads((out / "report.json").read_text())
        self.assertEqual(report["coverage"]["rows"]["open"], 1)
        self.assertFalse(report["signed_off"])

    @unittest.skipUnless(shutil.which("lake"), "requires the pinned Lean toolchain")
    def test_real_lean_checks_owner_and_program(self):
        (self.root / "lean-toolchain").write_text((ROOT / "lean-toolchain").read_text())
        (self.root / "lakefile.toml").write_text(
            'name = "Test"\n[[lean_lib]]\nname = "AMDGPU"\nglobs = ["AMDGPU.+"]\n'
        )
        path = self.root / self.entry
        path.parent.mkdir(parents=True)
        digest = "a" * 64
        (self.root / "AMDGPU/Expected.lean").write_text(
            f'def Test.expected (program : String) : Prop := program = "{digest}"\n'
        )
        path.write_text(
            f'import AMDGPU.Expected\ntheorem Test.result : Test.expected "{digest}" := rfl\n'
        )
        check = contracts.Check("AMDGPU/Expected.lean", "Test.expected", "Test.result")
        rule = contracts.Contract(self.entry, {"fixture": check}, digest)
        verify.audit_module(rule, self.root)
        with self.assertRaisesRegex(RuntimeError, "[Tt]ype mismatch"):
            verify.audit_module(replace(rule, capture_sha256="b" * 64), self.root)
        wrong = replace(check, statement_module=self.entry)
        with self.assertRaisesRegex(RuntimeError, "wrong declaration owner"):
            verify.audit_module(replace(rule, checks={"fixture": wrong}), self.root)

    @unittest.skipUnless(shutil.which("lean"), "requires the pinned Lean toolchain")
    def test_fixture_placeholder_is_fatal(self):
        spec = self.root / "VectorCopySpec.lean"
        original = (verify.CASES / spec.name).read_text()
        spec.write_text(original.replace("readEnabled masked n i src", "sorry"))
        with (
            patch.object(verify, "CASES", self.root),
            self.assertRaisesRegex(RuntimeError, "uses .*sorry"),
        ):
            verify.vector_copy("gfx950")

    @unittest.skipUnless(shutil.which("lean"), "requires the pinned Lean toolchain")
    def test_cases_reject_weakened_conclusions(self):
        # Change only the model in a temporary tree. The independent case
        # expectations and the real capture stay at their original paths.
        shutil.copyfile(ROOT / "lean-toolchain", self.root / "lean-toolchain")
        models = self.root / "lean/AMDGPU"
        vector = models / "Semantics/VectorCopy.lean"
        launch = models / "Frontend/Launch.lean"
        for path in (models / "Target.lean", vector, launch):
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path.relative_to(self.root), path)
        code = vector.read_text()
        vector.write_text(
            code[: code.index("theorem copyAndFrame")]
            + "theorem copyAndFrame (_n : Nat) (_s _d : Buffer) (_i : Nat) : True := True.intro\n"
            + code[code.index("theorem missingMask") :]
        )
        code = launch.read_text()
        launch.write_text(
            code[: code.index("theorem check_sound")]
            + "theorem check_sound (t : Target) (d : Descriptor) "
            + "(_h : check t d = true) : True := True.intro\nend AMDGPU.Launch\n"
        )
        with patch.object(verify, "ROOT", self.root):
            with self.assertRaisesRegex(
                RuntimeError, r"(?s)Type mismatch.*finish true"
            ):
                verify.vector_copy("gfx950")
            with self.assertRaisesRegex(
                RuntimeError, r"(?s)Type mismatch.*ExpectedLaunch"
            ):
                verify.launch_checks("gfx950")


if __name__ == "__main__":
    unittest.main()
