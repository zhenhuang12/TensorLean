"""Regression tests for the review findings. All fixtures live outside the repositories."""

import contextlib
import importlib.metadata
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
import capture
import contracts
import verify
from capture import SOURCE_TREES, python_tree

ROWS = {"pass": 0, "review": 0, "approved": 0, "open": 0}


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
                patch.dict(contracts.CONTRACTS, clear=True),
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

    def split_rule(self, **outcomes):
        module = "AMDGPU/Frontend/Launch.lean"
        checks = {
            name: contracts.Check(module, f"Test.S{i}", f"Test.t{i}", outcome)
            for i, (name, outcome) in enumerate(outcomes.items())
        }
        rule = contracts.Contract(self.entry, checks, "a" * 64)
        items = {
            name: {
                "statement": check.statement,
                "theorem": check.theorem,
                "outcome": check.outcome,
            }
            for name, check in checks.items()
        }
        return rule, {"certificate": self.entry, "declarations": items}

    def test_served_declaration_needs_refutation_and_domain(self):
        parts = {"thm": "served", "thm/exceeded": "disproved", "thm/domain": "proved"}
        rejected = [
            ({"thm": "served"}, "does not cover"),
            ({k: v for k, v in parts.items() if k != "thm/domain"}, "does not cover"),
            (parts | {"thm/exceeded": "proved"}, "must be disproved"),
            (parts | {"thm": "proved"}, "does not cover"),
        ]
        rule, record = self.split_rule(**parts)
        found = contracts.check_binding(rule, record, "goal", ["thm"], ROOT)
        self.assertEqual(found, {"Test.t0", "Test.t1", "Test.t2"})
        for outcomes, message in rejected:
            rule, record = self.split_rule(**outcomes)
            with (
                self.subTest(outcomes=outcomes),
                self.assertRaisesRegex(ValueError, message),
            ):
                contracts.check_binding(rule, record, "goal", ["thm"], ROOT)

    def test_restricted_declaration_claims_nothing_on_the_rest(self):
        rule, record = self.split_rule(thm="restricted")
        found = contracts.check_binding(rule, record, "goal", ["thm"], ROOT)
        self.assertEqual(found, {"Test.t0"})
        record["declarations"]["thm"]["outcome"] = "proved"
        with self.assertRaisesRegex(ValueError, "unapproved statement"):
            contracts.check_binding(rule, record, "goal", ["thm"], ROOT)
        for part, outcome in contracts.split_parts("thm").items():
            rule, record = self.split_rule(**{"thm": "restricted", part: outcome})
            with self.assertRaisesRegex(ValueError, "does not cover"):
                contracts.check_binding(rule, record, "goal", ["thm"], ROOT)
        rule, record = self.split_rule(thm="restricted")
        rule = replace(rule, module="AMDGPU/Frontend/Launch.lean", capture_sha256=None)
        record["certificate"] = rule.module
        with self.assertRaisesRegex(ValueError, "invalid or duplicate"):
            contracts.check_binding(rule, record, "lean", ["thm"], ROOT)

    def test_evidence_states_how_many_code_objects_are_registered(self):
        folder = "AMDGPU/gfx950/AITER/_bwd_preprocess"
        rule, record = self.split_rule(thm="restricted")
        launch = dict.fromkeys(contracts.LAUNCH_FIELDS, "recorded")
        launch |= {"symbol": "kernel", "code_object_sha256": "b" * 64}
        rule = replace(
            rule,
            module=f"{folder}/first/Goal.lean",
            code_object_sha256="b" * 64,
            descriptor=(0, 8),
            places=((0, 0),),
            configs=((64, 2, 2, 8),),
            archive="capture.zip",
            ttir_sha256="d" * 64,
            archive_sha256="c" * 64,
            launches=(tuple(launch.values()),),
        )
        record |= {
            "certificate": rule.module,
            "sources": [self.source],
            "program": {"symbol": "kernel", "descriptor": [0, 8], "places": [[0, 0]]},
            "launches": [launch],
        }
        key = ("gfx950", self.source)
        count = {folder: {"registered": 1, "required": 232}}
        rejected = [
            {},
            {folder: {"registered": 232, "required": 232}},
            {folder: {"registered": 1, "required": 1}},
            count | {"AMDGPU/gfx942/AITER/_bwd_preprocess": count[folder]},
        ]
        with patch.dict(contracts.CONTRACTS, {key: rule}):
            arguments = (*key, "goal", ["thm"], ROOT)
            contracts.check_contract(record | {"code_objects": count}, *arguments)
            for stated in rejected:
                with (
                    self.subTest(stated=stated),
                    self.assertRaisesRegex(ValueError, "code_objects must be"),
                ):
                    contracts.check_contract(
                        record | {"code_objects": stated}, *arguments
                    )
        for field in (
            "configs",
            "ttir_sha256",
            "archive",
            "archive_sha256",
            "launches",
        ):
            with (
                self.subTest(field=field),
                self.assertRaisesRegex(ValueError, "contract must"),
            ):
                contracts.check_binding(
                    replace(rule, **{field: None}), record, "goal", ["thm"], ROOT
                )
        # A second contract for the same certificate does not add a code object.
        self.assertEqual(contracts.code_objects([rule, rule]), count)

    def test_code_objects_are_those_of_the_proof_repo(self):
        folder = "AMDGPU/gfx950/AITER/_bwd_preprocess"
        prefix = folder.replace("/", ".")
        path = self.root / folder / "all_served/AllServed.lean"
        rule = contracts.Contract(f"{folder}/first/Goal.lean", {})
        with patch.dict(contracts.CODE_OBJECTS, {folder: 2}):
            with self.assertRaisesRegex(ValueError, "missing list"):
                contracts.check_code_objects(self.root, [rule])
            path.parent.mkdir(parents=True)
            for names, message in (
                (["first.Served"], "lists 1 code objects"),
                (["first.Served", "first.Goal"], "lists 1 code objects"),
                (["first.Goal", "second.Goal", "third.Goal"], "lists 3 code objects"),
                (["second.Goal", "third.Goal"], "does not list"),
            ):
                path.write_text("".join(f"import {prefix}.{n}\n" for n in names))
                with (
                    self.subTest(names=names),
                    self.assertRaisesRegex(ValueError, message),
                ):
                    contracts.check_code_objects(self.root, [rule])
            path.write_text(
                f"import {prefix}.first.Served\nimport {prefix}.second.Goal\n"
            )
            contracts.check_code_objects(self.root, [rule])

    def test_hardware_must_match_configuration_and_all_launches(self):
        archive = verify.DOCS / "evidence/fa2-delta-gfx950.zip"
        with ZipFile(archive) as fixture:
            data = json.loads(fixture.read("capture.json"))
        data["source_trees"] = SOURCE_TREES[data["revision"]]
        rule = contracts.Contract(self.entry, {}, contracts.capture_digest(data))
        layers = {k: data[k] for k in ("repository", "revision", "entry", "backend")}
        record = {"launches": [{**layers, **r} for r in data["launches"]]}
        for method in ("legacy", "source-match"):
            data["revision_method"] = method
            with self.assertRaisesRegex(ValueError, "verified AITER"):
                verify.match_capture(rule, record, data)
        data.update(revision_method="git-head", verified_revision=data["revision"])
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

    def test_blocked_certificate_inventory(self):
        (self.root / "evidence").mkdir()
        (self.root / "coverage.tsv").write_text(
            "kind\tsource\tgfx950\n" + f"goal\t{self.source}\tblocked@draft.json\n"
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
            path.unlink()
            with self.assertRaisesRegex(ValueError, "missing AMD entries"):
                verify.verify_certificates(self.root, "gfx950", None)

    def test_revision_requires_installation_evidence(self):
        revision = next(iter(SOURCE_TREES))
        package = self.root / "aiter"
        with patch.object(importlib.metadata, "distribution") as distribution:
            dist = distribution.return_value
            dist.locate_file.return_value = package
            dist.read_text.return_value = None
            self.assertEqual(capture.revision_method(package, revision), "source-match")
            dist.read_text.return_value = json.dumps(
                {
                    "url": "https://github.com/ROCm/aiter.git",
                    "vcs_info": {"vcs": "git", "commit_id": revision},
                }
            )
            self.assertEqual(capture.revision_method(package, revision), "pep610")
            with self.assertRaisesRegex(ValueError, "installation metadata"):
                capture.revision_method(package, "0" * 40)
            dist.locate_file.return_value = self.root / "another-install"
            self.assertEqual(capture.revision_method(package, revision), "source-match")

    def test_git_revision_rejects_modified_checkout(self):
        package = self.root / "aiter"
        package.mkdir()
        source = package / "__init__.py"
        source.write_text("# original")
        git = [
            "git",
            "-C",
            self.root,
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.org",
        ]
        subprocess.run([*git, "init", "-q"], check=True)
        subprocess.run([*git, "add", "aiter"], check=True)
        subprocess.run([*git, "commit", "-qm", "fixture"], check=True)
        head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
        self.assertEqual(capture.revision_method(package, head), "git-head")
        with self.assertRaisesRegex(ValueError, "unexpected AITER checkout"):
            capture.revision_method(package, "0" * 40)
        source.write_text("# modified")
        with self.assertRaises(subprocess.CalledProcessError):
            capture.revision_method(package, head)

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

    def test_offline_rejects_unfinished_work_after_replay(self):
        for count, pending in [(1, []), (0, [self.entry])]:
            inventory = {
                "baseline": {},
                "targets": {"gfx950": {"rows": ROWS | {"open": count}}},
            }
            out = self.root / f"offline-{count}"
            with (
                self.subTest(open_rows=count, pending=pending),
                patch.object(verify, "run", return_value=json.dumps(inventory)),
                patch.object(verify, "vector_copy", return_value={}),
                patch.object(verify, "launch_checks", return_value={}),
                patch.object(verify, "identities", return_value={}),
                patch.object(
                    verify,
                    "verify_certificates",
                    return_value={"pending": pending, "audits": {}},
                ),
                patch.object(
                    sys,
                    "argv",
                    [
                        "verify.py",
                        "--target",
                        "gfx950",
                        "--offline",
                        "--output",
                        str(out),
                    ],
                ),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                self.assertEqual(verify.main(), 1)
            report = json.loads((out / "report.json").read_text())
            self.assertEqual(report["status"], "failed")
            self.assertFalse(report["signed_off"])
            self.assertEqual(report["pending"], pending)
            self.assertIn("open rows" if count else "unresolved", report["error"])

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

    def make_lean_package(self, lean):
        (lean / "AMDGPU").mkdir(parents=True)
        shutil.copyfile(ROOT / "lean-toolchain", lean / "lean-toolchain")
        (lean / "lakefile.toml").write_text(
            'name = "Test"\n[[lean_lib]]\nname = "AMDGPU"\nglobs = ["AMDGPU.+"]\n'
        )

    @unittest.skipUnless(shutil.which("lake"), "requires the pinned Lean toolchain")
    def test_replay_passed_checks_theorems_with_open_rows(self):
        lean = self.root / "lean"
        module = "AMDGPU/Target.lean"
        self.make_lean_package(lean)
        (lean / module).write_text(
            "def Test.expected : Prop := 2 + 2 = 4\n"
            "theorem Test.result : Test.expected := rfl\n"
        )
        (self.root / "evidence").mkdir()
        (self.root / "evidence/row.json").write_text("{}")
        draft = self.root / self.entry
        draft.parent.mkdir(parents=True)
        draft.touch()

        def inventory(target, proofs, report):
            report["coverage"] = {"rows": ROWS | {state: 1, "open": 1}}

        for theorem, mode, expected, state in [
            ("Test.missing", "--replay-passed", 1, "pass"),
            ("Test.missing", "--replay-passed", 1, "review"),
            ("Test.result", "--replay-passed", 0, "pass"),
            ("Test.result", "--replay-passed", 0, "review"),
            ("Test.result", "--replay-passed", 0, "approved"),
            ("Test.result", "--offline", 1, "pass"),
        ]:
            (self.root / "coverage.tsv").write_text(
                f"kind\tsource\tgfx950\nlean\tcore\t{state}@row.json\n"
                f"goal\t{self.source}\ttodo\n"
            )
            out = self.root / (theorem + mode + state)
            check = contracts.Check(module, "Test.expected", theorem)
            rule = contracts.Contract(module, {"fixture": check})
            args = [
                "verify.py",
                "--target",
                "gfx950",
                mode,
                "--proofs",
                str(self.root),
                "--output",
                str(out),
            ]
            with (
                self.subTest(theorem=theorem, mode=mode, state=state),
                patch.dict(contracts.CONTRACTS, {("gfx950", "core"): rule}),
                patch.object(verify, "ROOT", self.root),
                patch.object(verify, "DOCS", self.root),
                patch.object(verify, "check_inventory", inventory),
                patch.object(verify, "identities", return_value={}),
                patch.object(verify, "offline", return_value=[]),
                patch.object(sys, "argv", args),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                self.assertEqual(verify.main(), expected)
            report = json.loads((out / "report.json").read_text())
            self.assertFalse(report["signed_off"])
            if theorem == "Test.missing":
                self.assertIn(theorem, report["error"])
            else:
                self.assertEqual(report["pending"], [self.entry])
                axioms = report["audits"]["core"]["axioms"]
                self.assertEqual([a["theorem"] for a in axioms], [theorem])
                self.assertEqual(
                    list(report["kernel_replay"].values()), [["AMDGPU.Target"]]
                )
                self.assertEqual(report["certificates"], 0)

    @unittest.skipUnless(shutil.which("lake"), "requires the pinned Lean toolchain")
    def test_each_dispatch_needs_its_own_proof(self):
        package = self.root / "lean"
        self.make_lean_package(package)
        with ZipFile(verify.DOCS / "evidence/fa2-delta-gfx942.zip") as archive:
            archive.extractall(self.root)
        data = verify.check_capture(self.root, "gfx942")
        data.update(revision_method="git-head", verified_revision=data["revision"])
        data["source_trees"] = SOURCE_TREES[data["revision"]]
        config = data["launches"][1]["abi"]["launch_config"]
        self.assertEqual(config["num_warps"], 8)
        # The 4-warp case is a mutation of the archived sample, never hardware evidence.
        rules = []
        variants = {}
        origin = {
            key: data[key] for key in ("repository", "revision", "entry", "backend")
        }
        launches = [
            {
                **origin,
                "symbol": row["symbol"],
                "code_object_sha256": row["code_object_sha256"],
            }
            for row in data["launches"]
        ]
        for warps in (8, 4):
            config["num_warps"] = warps
            digest = contracts.capture_digest(data)
            entry = f"AMDGPU/gfx942/AITER/delta/w{warps}/Goal.lean"
            path = package / entry
            path.parent.mkdir(parents=True)
            path.write_text(
                "import AMDGPU.Expected\n"
                f'theorem Test.result{warps} : Test.expected "{digest}" := by unfold Test.expected; decide\n'
            )
            check = contracts.Check(
                "AMDGPU/Expected.lean", "Test.expected", f"Test.result{warps}"
            )
            rules.append(contracts.Contract(entry, {"delta": check}, digest))
            variants[digest] = {
                "certificate": entry,
                "declarations": {
                    "delta": {
                        "statement": check.statement,
                        "theorem": check.theorem,
                        "outcome": "proved",
                    }
                },
                "launches": launches,
            }
        self.assertEqual(len(variants), 2)
        expected = package / "AMDGPU/Expected.lean"
        expected.write_text(
            f'def Test.expected (s : String) : Prop := s = "{rules[0].capture_sha256}" ∨ s = "{rules[1].capture_sha256}"\n'
        )
        record = {"variants": variants}
        (self.root / "evidence").mkdir()
        (self.root / "evidence/row.json").write_text(json.dumps(record))
        (self.root / "coverage.tsv").write_text(
            f"kind\tsource\tgfx942\ngoal\t{self.source}\tpass@row.json\n"
        )
        with (
            patch.dict(contracts.CONTRACTS, {("gfx942", self.source): tuple(rules)}),
            patch.object(verify, "DOCS", self.root),
            patch.object(verify, "ROOT", self.root),
        ):
            contracts.check_contract(
                record, "gfx942", self.source, "goal", ["delta"], self.root
            )
            with self.assertRaisesRegex(ValueError, "incomplete dispatch"):
                contracts.check_contract(
                    {"variants": {}},
                    "gfx942",
                    self.source,
                    "goal",
                    ["delta"],
                    self.root,
                )
            for warps in (8, 4):
                config["num_warps"] = warps
                result = verify.verify_certificates(package, "gfx942", data, full=True)
                self.assertEqual(result["certificates"], 2)
                audits = result["audits"][self.source]["variants"]
                self.assertEqual(
                    [a["contract"]["capture_sha256"] for a in audits], list(variants)
                )
                for variant, audit in zip((8, 4), audits):
                    self.assertEqual(
                        audit["axioms"][0]["theorem"], f"Test.result{variant}"
                    )
            config["num_warps"] = 16
            with self.assertRaisesRegex(ValueError, "unregistered dispatch"):
                verify.verify_certificates(package, "gfx942", data, full=True)

    @unittest.skipUnless(shutil.which("lake"), "requires the pinned Lean toolchain")
    def test_real_lean_checks_owner_and_program(self):
        self.make_lean_package(self.root)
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
