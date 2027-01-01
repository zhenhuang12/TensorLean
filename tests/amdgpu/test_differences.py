"""Differences from PTX stay open until the user approves their exact scope.

Every approval in this file is a fixture in a temporary directory. None is a decision of the user.
"""

import json
import sys
import tempfile
import unittest
from dataclasses import replace
from datetime import datetime, timedelta, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts/lint"))
import contracts
from differences import Differences

GOAL = "proofs/FA3/flash_fwd_combine_kernel/fixture/Goal.lean"
OTHER = "proofs/FA3/flash_fwd_combine_kernel/other/Goal.lean"
SCOPE = "AMDGPU/Fixture.lean"
STATEMENT = "AMDGPU/Statement.lean"


class DifferenceTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory(dir="/tmp")
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.scope = {
            "title": "Fixture",
            "modules": [SCOPE],
            "scopes": {
                "first": {
                    "targets": ["gfx950"],
                    "goals": [GOAL],
                    "included": "n <= 128",
                    "excluded": "n > 128",
                },
                "second": {
                    "targets": ["gfx942"],
                    "goals": [GOAL],
                    "included": "n <= 64",
                    "excluded": "n > 64",
                },
            },
        }
        self.write("docs/amdgpu/differences/split.md", "The page the user reads.\n")
        self.write("specs/AMDGPU/Fixture.lean", "import AMDGPU.Domain\n")
        self.write("lean/Spec/Softmax.lean", "def softmax := 1\n")
        self.write("specs/AMDGPU/Domain.lean", "import Spec.Softmax\n")
        self.write("specs/AMDGPU/Statement.lean", "import AMDGPU.Fixture\n")
        self.write_scope()
        check = contracts.Check(STATEMENT, "Test.Expected", "Test.result")
        parts = {
            "thm": replace(check, outcome="served"),
            "thm/exceeded": replace(check, outcome="disproved"),
            "thm/domain": check,
        }
        self.equal = contracts.Contract("Goal.lean", {"thm": check}, differences=())
        self.served = contracts.Contract("Goal.lean", parts, differences=("split",))
        self.differences = Differences(self.root)

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def write_scope(self):
        self.write("docs/amdgpu/differences/split.json", json.dumps(self.scope))

    def approve(self, **changes):
        record = {
            "difference": "split",
            "scopes": ["first"],
            "quote": "fixture words",
            "date": "2027-01-01",
            "scope_sha256": self.differences.digest("split"),
        }
        text = json.dumps(record | changes)
        self.write("docs/amdgpu/approvals/split.json", text)

    def check(self, state, rule, target="gfx950", goal=GOAL):
        self.differences.check_row(state, "goal", target, goal, (rule,))

    def rejects(self, message, *args, **kwargs):
        with self.assertRaisesRegex(ValueError, message):
            self.check(*args, **kwargs)

    def test_row_states(self):
        self.check("pass", self.equal, goal=OTHER)
        self.check("review", self.served)
        self.rejects("need the approval of the user", "pass", self.served)
        self.rejects("has not approved this difference", "approved", self.served)
        self.rejects("no difference to approve", "review", self.equal, goal=OTHER)
        self.rejects("no difference to approve", "approved", self.equal, goal=OTHER)

    def test_contract_must_state_differences(self):
        silent = replace(self.served, differences=None)
        empty = replace(self.served, differences=())
        for state in ("pass", "review", "approved"):
            with self.subTest(state=state):
                self.rejects("must state its differences", state, silent)
                self.rejects("served result is a difference", state, empty)
        self.rejects(
            "must state its differences", "pass", replace(self.equal, differences=None)
        )

    def test_one_served_variant_marks_the_row(self):
        with self.assertRaisesRegex(ValueError, "need the approval"):
            self.differences.check_row(
                "pass", "goal", "gfx950", GOAL, (self.equal, self.served)
            )

    def test_goal_of_a_scope_must_list_the_class(self):
        for state in ("pass", "review", "approved"):
            self.rejects("must list split", state, self.equal)
        self.write("docs/amdgpu/differences/other.md", "Another page.\n")
        self.write("docs/amdgpu/differences/other.json", json.dumps(self.scope))
        self.approve()
        self.rejects("must list other", "approved", self.served)

    def test_differences_without_a_page_block_the_row(self):
        reasons = {"fixed lengths": {"targets": ["gfx950"], "goals": [GOAL, OTHER]}}
        self.write("docs/amdgpu/differences/unwritten.json", json.dumps(reasons))
        self.approve()
        self.check("review", self.served)
        self.rejects("without a page", "approved", self.served)
        self.rejects("without a page", "pass", self.equal, goal=OTHER)

    def test_approval_covers_only_its_scope(self):
        self.approve()
        self.check("approved", self.served)
        self.rejects("need the approval", "pass", self.served)
        self.rejects("not approved scope second", "approved", self.served, "gfx942")
        self.rejects("outside the scopes", "approved", self.served, goal=OTHER)
        self.rejects("outside the scopes", "review", self.served, goal=OTHER)

    def test_approval_expires_with_every_part_of_the_scope(self):
        def narrow():
            self.scope["scopes"]["first"]["included"] = "n <= 8"
            self.write_scope()

        changes = {
            "definition": narrow,
            "page": lambda: self.write("docs/amdgpu/differences/split.md", "New."),
            "module": lambda: self.write(
                "specs/AMDGPU/Fixture.lean", "import AMDGPU.Domain\n-- edit\n"
            ),
            "definition of lean/": lambda: self.write(
                "lean/Spec/Softmax.lean", "def softmax := 2\n"
            ),
            "import": lambda: self.write(
                "specs/AMDGPU/Domain.lean", "def Domain := False\n"
            ),
        }
        for name, change in changes.items():
            with self.subTest(part=name):
                self.approve()
                self.check("approved", self.served)
                change()
                self.rejects("expired", "approved", self.served)
                self.check("review", self.served)
                with self.assertRaisesRegex(ValueError, "expired"):
                    self.differences.check_all()

    def test_proofs_do_not_expire_an_approval(self):
        self.approve()
        self.write(
            "specs/AMDGPU/Statement.lean", "import AMDGPU.Fixture\n-- more proofs\n"
        )
        self.check("approved", self.served)

    def test_statement_must_import_the_scope(self):
        self.approve()
        self.write("specs/AMDGPU/Statement.lean", "import AMDGPU.Domain\n")
        for state in ("review", "approved"):
            self.rejects("does not import the scope", state, self.served)

    def test_reject_incomplete_approvals(self):
        tomorrow = datetime.now(timezone.utc).date() + timedelta(days=1)
        for changes, message in [
            ({"quote": " "}, "words of the user"),
            ({"difference": "other"}, "needs the class"),
            ({"date": "soon"}, "invalid date"),
            ({"date": None}, "invalid date"),
            ({"date": tomorrow.isoformat()}, "in the future"),
            ({"scopes": []}, "scopes"),
            ({"scopes": ["third"]}, "unknown or missing scopes"),
            ({"scope_sha256": "0" * 64}, "expired"),
            ({"approved_by": "agent"}, "exactly the fields"),
        ]:
            with self.subTest(changes=changes):
                self.approve(**changes)
                self.rejects(message, "approved", self.served)

    def test_reject_approval_without_class(self):
        self.write("docs/amdgpu/approvals/other.json", "{}")
        with self.assertRaisesRegex(ValueError, "no such difference"):
            self.differences.check_all()

    def test_reject_overlapping_scopes(self):
        self.scope["scopes"]["second"]["targets"] = ["gfx950"]
        self.write_scope()
        self.rejects("repeats a goal", "review", self.served)

    def test_reject_incomplete_definitions(self):
        page = self.root / "docs/amdgpu/differences/split.md"
        page.unlink()
        self.rejects("missing page", "review", self.served)
        page.write_text("Page.")
        self.scope["modules"] = []
        self.write_scope()
        self.rejects("needs a title and the modules", "review", self.served)
        self.scope["modules"] = ["AMDGPU/Missing.lean"]
        self.write_scope()
        with self.assertRaisesRegex(ValueError, "no module"):
            self.differences.check_all()
        del self.scope["scopes"]["first"]["excluded"]
        self.write_scope()
        self.rejects("needs exactly", "review", self.served)

    def test_state_listing_shows_the_words(self):
        self.assertIn("awaiting the user", self.differences.check_all()[0])
        self.approve()
        self.assertIn("fixture words", self.differences.check_all()[0])


if __name__ == "__main__":
    unittest.main()
