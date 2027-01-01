"""Differences from PTX stay open until the user approves their exact scope.

Every approval in this file is a fixture in a temporary directory. None is a decision of the user.
"""

import json
import shutil
import sys
import tempfile
import unittest
from dataclasses import replace
from datetime import datetime, timedelta, timezone
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts/lint"))
import contracts
from differences import Differences, is_symbol
from instructions import INSTRUCTION_DIFFERENCES
from required import GOALS, ROWS, group_sources, required_differences

GOAL = "proofs/FA3/flash_fwd_combine_kernel/fixture/Goal.lean"
OTHER = "proofs/FA3/flash_fwd_combine_kernel/other/Goal.lean"
SCOPE = "AMDGPU/Fixture.lean"
STATEMENT = "AMDGPU/Statement.lean"
KERNEL = "AITER/attn_fwd"
ROUTE = "CK/FmhaFwdKernel"
CK_SYMBOL = "_ZN7ck_tile6kentryINS_6gfx9_tELi2ENS_13FmhaFwdKernelINS_4PipeEEEE"


def certificate(kernel=KERNEL, target="gfx950", instance="fixture"):
    return f"AMDGPU/{target}/{kernel}/{instance}/Goal.lean"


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
                    "kernels": [KERNEL],
                    "included": "n <= 128",
                    "excluded": "n > 128",
                },
                "second": {
                    "targets": ["gfx942"],
                    "goals": [GOAL],
                    "kernels": [KERNEL],
                    "included": "n <= 64",
                    "excluded": "n > 64",
                },
            },
        }
        self.write(
            "docs/amdgpu/evidence/isa-kernels.tsv",
            "target\tcode_object\tsymbol\n"
            + "".join(
                f"{target}\t{number}\t{symbol}\n"
                for target in ("gfx950", "gfx942")
                for number, symbol in enumerate(("attn_fwd", CK_SYMBOL))
            ),
        )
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
        self.equal = contracts.Contract(certificate(), {"thm": check}, differences=())
        self.served = contracts.Contract(certificate(), parts, differences=("split",))
        both = {"gfx950", "gfx942"}
        self.required = {
            ("gfx950", KERNEL, GOAL): {"split"},
            ("gfx942", KERNEL, GOAL): {"split"},
            ("gfx950", KERNEL, OTHER): set(),
        }
        self.targets = {KERNEL: both, ROUTE: both}
        self.differences = Differences(self.root, self.required, self.targets)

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

    def check(self, state, *rules, target="gfx950", goal=GOAL):
        self.differences.check_row(state, "goal", target, goal, rules)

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

    def test_row_without_a_kernel(self):
        """An instruction names its row, lists the classes of it, and one of its statements has to import the scope."""
        fields = ("targets", "included", "excluded")
        part = {key: self.scope["scopes"]["first"][key] for key in fields} | {"rows": ["bar"]}
        self.write("docs/amdgpu/differences/late.md", "The page of the row.\n")
        late = self.scope | {"scopes": {"bar": part}}
        self.write("docs/amdgpu/differences/late.json", json.dumps(late))
        self.write("specs/AMDGPU/Apart.lean", "def Apart := True\n")
        apart = contracts.Check("AMDGPU/Apart.lean", "Test.Apart", "Test.apart")
        checks = self.equal.checks | {"apart": apart}
        rule = contracts.Contract("AMDGPU/Row.lean", checks, differences=("late",))

        def check(state, rule, row="bar"):
            self.differences.check_row(state, "instr", "gfx950", row, (rule,))

        def rejects(message, *arguments):
            with self.assertRaisesRegex(ValueError, message):
                check(*arguments)

        self.check_all_rejects(r"has \['late'\] beyond")
        self.required["gfx950", "", "bar"] = {"late"}
        self.differences.check_all()
        check("review", rule)
        rejects("need the approval", "pass", rule)
        rejects("has not approved", "approved", rule)
        rejects("must list", "pass", replace(rule, differences=()))
        rejects("must list", "pass", replace(rule, differences=None))
        rejects("outside the scopes", "review", rule, "ret")
        check("pass", replace(rule, differences=()), "ret")
        rejects("does not import the scope", "review", replace(rule, checks={"apart": apart}))
        late["scopes"]["bar"]["kernels"] = [KERNEL]
        self.write("docs/amdgpu/differences/late.json", json.dumps(late))
        self.check_all_rejects("needs exactly")

    def test_restricted_is_never_a_pass(self):
        checks = {"thm": replace(self.equal.checks["thm"], outcome="restricted")}
        restricted = replace(self.served, checks=checks)
        self.check("review", restricted)
        self.rejects("need the approval", "pass", restricted)
        self.rejects("has not approved this difference", "approved", restricted)
        self.approve()
        self.check("approved", restricted)
        self.rejects("need the approval", "pass", restricted)
        for state in ("pass", "review", "approved"):
            silent = replace(restricted, differences=())
            self.rejects("restricted result is a difference", state, silent, goal=OTHER)

    def test_row_without_every_code_object_stays_in_review(self):
        other = replace(self.served, module=certificate(instance="other"))
        plain = replace(self.equal, module=certificate(instance="other"))
        self.approve()
        with patch.dict(contracts.CODE_OBJECTS, {f"AMDGPU/gfx950/{KERNEL}": 2}):
            self.check("review", self.served)
            self.rejects("1 of 2 code objects", "approved", self.served)
            self.rejects("1 of 2 code objects", "approved", self.served, self.served)
            self.rejects("1 of 2 code objects", "pass", self.equal, goal=OTHER)
            self.check("approved", self.served, other)
            self.check("pass", self.equal, plain, goal=OTHER)

    def test_row_without_a_kernel(self):
        """An instruction names its row, lists the classes of it, and one of its statements has to import the scope."""
        fields = ("targets", "included", "excluded")
        part = {key: self.scope["scopes"]["first"][key] for key in fields} | {"rows": ["bar"]}
        self.write("docs/amdgpu/differences/late.md", "The page of the row.\n")
        late = self.scope | {"scopes": {"bar": part}}
        self.write("docs/amdgpu/differences/late.json", json.dumps(late))
        self.write("specs/AMDGPU/Apart.lean", "def Apart := True\n")
        apart = contracts.Check("AMDGPU/Apart.lean", "Test.Apart", "Test.apart")
        checks = self.equal.checks | {"apart": apart}
        rule = contracts.Contract("AMDGPU/Row.lean", checks, differences=("late",))

        def check(state, rule, row="bar"):
            self.differences.check_row(state, "instr", "gfx950", row, (rule,))

        def rejects(message, *arguments):
            with self.assertRaisesRegex(ValueError, message):
                check(*arguments)

        self.check_all_rejects(r"has \['late'\] beyond")
        self.required["gfx950", "", "bar"] = {"late"}
        self.differences.check_all()
        check("review", rule)
        rejects("need the approval", "pass", rule)
        rejects("has not approved", "approved", rule)
        rejects("must list", "pass", replace(rule, differences=()))
        rejects("must list", "pass", replace(rule, differences=None))
        rejects("outside the scopes", "review", rule, "ret")
        check("pass", replace(rule, differences=()), "ret")
        rejects("does not import the scope", "review", replace(rule, checks={"apart": apart}))
        late["scopes"]["bar"]["kernels"] = [KERNEL]
        self.write("docs/amdgpu/differences/late.json", json.dumps(late))
        self.check_all_rejects("needs exactly")

    def write_unwritten(self, kernel=KERNEL):
        part = {"targets": ["gfx950"], "goals": [GOAL, OTHER], "kernels": [kernel]}
        reasons = {"lengths": {"reason": "fixed lengths", "scopes": [part]}}
        self.write("docs/amdgpu/differences/unwritten.json", json.dumps(reasons))
        for goal in (GOAL, OTHER):
            self.required.setdefault(("gfx950", kernel, goal), set()).add("?lengths")

    def check_all_rejects(self, message):
        with self.assertRaisesRegex(ValueError, message):
            self.differences.check_all()

    def second_route(self):
        """Another kernel serves the same goal and has a class of its own."""
        part = self.scope["scopes"]["first"] | {"kernels": [ROUTE]}
        data = self.scope | {"scopes": {"first": part}}
        self.write("docs/amdgpu/differences/route.md", "The page of the route.\n")
        self.write("docs/amdgpu/differences/route.json", json.dumps(data))
        self.required["gfx950", ROUTE, GOAL] = {"route"}
        return replace(self.served, module=certificate(ROUTE), differences=("route",))

    def test_every_variant_lists_its_classes(self):
        other = replace(self.served, module=certificate(instance="other"))
        self.check("review", self.served, other)
        self.rejects("need the approval", "pass", self.served, other)
        self.approve()
        self.check("approved", self.served, other)
        for state in ("review", "approved"):
            self.rejects("must list", state, self.served, self.equal)
            self.rejects("must list", state, self.equal, self.served)

    def test_each_route_lists_its_own_classes(self):
        route = self.second_route()
        self.check("review", self.served)
        self.check("review", route)
        self.check("review", self.served, route)
        self.approve()
        self.check("approved", self.served)
        self.rejects("has not approved", "approved", self.served, route)
        both = ("split", "route")
        for rule in (self.served, route):
            for state in ("review", "approved"):
                self.rejects("outside the scopes", state, replace(rule, differences=both))
            swapped = tuple(set(both) - set(rule.differences))
            self.rejects("must list", "review", replace(rule, differences=swapped))

    def test_contract_for_a_kernel_without_an_entry(self):
        route = replace(self.served, module=certificate(ROUTE))
        empty = replace(self.equal, module=certificate(ROUTE))
        wrong = replace(self.equal, module=certificate("AITER/attn_fwdd"))
        for rule in (route, empty, wrong):
            for state in ("pass", "review", "approved"):
                self.rejects("no entry", state, rule)
        self.rejects("no entry", "review", self.served, empty)
        self.rejects("no entry", "pass", empty, goal=OTHER)
        self.rejects("no entry", "pass", self.equal, goal="proofs/New/Goal.lean")

    def test_entry_with_a_misspelled_kernel(self):
        for name in ("AITER/attn_fwdd", "AITERR/attn_fwd", "attn_fwd", "CK/attn_fwd", "CK/kentry", "CK/"):
            with self.subTest(name=name):
                self.scope["scopes"]["first"]["kernels"] = [KERNEL, name]
                self.write_scope()
                self.rejects("unknown official kernel", "review", self.served)
                self.check_all_rejects("unknown official kernel")
        self.targets["AITER/fp8"] = {"gfx942"}
        self.scope["scopes"]["first"]["kernels"] = [KERNEL, "AITER/fp8"]
        self.write_scope()
        self.check_all_rejects("no official code object")
        self.rejects("not built for", "review", self.served)

    def test_pages_record_exactly_the_required_differences(self):
        self.differences.check_all()
        self.required["gfx950", KERNEL, GOAL].add("?lengths")
        self.check_all_rejects(r"lacks \['\?lengths'\]")
        self.rejects("lacks", "review", self.served)
        self.write_unwritten()
        self.differences.check_all()
        self.scope["scopes"]["first"]["goals"] = [GOAL, OTHER]
        self.write_scope()
        self.check_all_rejects(r"has \['split'\] beyond")
        self.scope["scopes"]["first"] |= {"goals": [GOAL], "kernels": [ROUTE]}
        self.write_scope()
        self.check_all_rejects(r"lacks \['split'\]")

    def test_symbols_belong_to_their_provider(self):
        self.assertTrue(is_symbol(KERNEL, "attn_fwd"))
        self.assertTrue(is_symbol("AITER/fmha", "_ZN5aiter4fmhaE"))
        self.assertTrue(is_symbol(ROUTE, CK_SYMBOL))
        for name, symbol in (
            ("CK/attn_fwd", "attn_fwd"),
            ("AITER/FmhaFwdKernel", CK_SYMBOL),
            ("CK/kentry", CK_SYMBOL),
            ("CK/Pipe", CK_SYMBOL),
            ("AITER/fmha", "_ZN2ck4fmhaE"),
        ):
            self.assertFalse(is_symbol(name, symbol), name)

    def test_contract_module_must_be_a_certificate(self):
        for module in (
            "Goal.lean",
            "AMDGPU/gfx950/AITER/attn_fwd/Goal.lean",
            "AMDGPU/gfx950/AITER/attn_fwd/fixture/Internal/Goal.lean",
            "AMDGPU/gfx950/AITER/../fixture/Goal.lean",
            "AMDGPU/gfx950/AITER/attn_fwd/fixture/Proof.lean",
            certificate(target="gfx942"),
        ):
            for kind in ("goal", "disproof"):
                with self.subTest(module=module, kind=kind):
                    rule = replace(self.served, module=module)
                    with self.assertRaisesRegex(ValueError, "not a production"):
                        self.differences.check_row(
                            "review", kind, "gfx950", GOAL, (rule,)
                        )
        self.rejects("no contract", "pass")

    def test_goal_of_a_scope_must_list_the_class(self):
        for state in ("pass", "review", "approved"):
            self.rejects(r"must list \['split'\]", state, self.equal)
        self.write("docs/amdgpu/differences/other.md", "Another page.\n")
        self.write("docs/amdgpu/differences/other.json", json.dumps(self.scope))
        for target in ("gfx950", "gfx942"):
            self.required[target, KERNEL, GOAL].add("other")
        self.approve()
        self.rejects(r"must list \['other'\]", "approved", self.served)

    def test_differences_without_a_page_block_the_row(self):
        self.write_unwritten()
        self.approve()
        self.check("review", self.served)
        self.rejects("without a page", "approved", self.served)
        self.rejects("without a page", "pass", self.equal, goal=OTHER)
        for reasons in ({"lengths": {}}, {"lengths": {"reason": " ", "scopes": []}}):
            self.write("docs/amdgpu/differences/unwritten.json", json.dumps(reasons))
            self.rejects("needs exactly", "review", self.served)

    def test_unwritten_differences_of_another_kernel(self):
        self.write_unwritten(ROUTE)
        self.approve()
        self.check("approved", self.served)
        route = replace(self.equal, module=certificate(ROUTE))
        self.rejects("without a page", "pass", route, goal=OTHER)

    def test_approval_covers_only_its_scope(self):
        self.approve()
        self.check("approved", self.served)
        self.rejects("need the approval", "pass", self.served)
        other = replace(self.served, module=certificate(target="gfx942"))
        self.rejects("not approved scope second", "approved", other, target="gfx942")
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
        self.scope["scopes"]["second"]["kernels"] = [ROUTE]
        self.write_scope()
        self.required["gfx950", ROUTE, GOAL] = {"split"}
        del self.required["gfx942", KERNEL, GOAL]
        self.check("review", self.served)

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



class RequiredTableTests(unittest.TestCase):
    """The pages of this repository against `required.py`, after the edits that once hid a difference."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory(dir="/tmp")
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.pages = self.root / "docs/amdgpu/differences"
        shutil.copytree(ROOT / "docs/amdgpu/differences", self.pages)
        kernels = "docs/amdgpu/evidence/isa-kernels.tsv"
        (self.root / kernels).parent.mkdir()
        shutil.copy(ROOT / kernels, self.root / kernels)
        for package in ("specs", "lean"):
            (self.root / package).symlink_to(ROOT / package)
        self.differences = Differences(self.root)
        self.goal = group_sources("forward-even")[0]
        check = contracts.Check(STATEMENT, "Test.Expected", "Test.result")
        self.rule = contracts.Contract(certificate(), {"thm": check}, differences=())

    def rejects(self, message):
        """Both the whole check and the registration of an `attn_fwd` certificate fail."""
        with self.assertRaisesRegex(ValueError, message):
            self.differences.check_all()
        for state in ("pass", "review", "approved"):
            with self.assertRaisesRegex(ValueError, message):
                self.differences.check_row(state, "goal", "gfx950", self.goal, (self.rule,))

    def test_goals_are_rows_of_the_coverage_table(self):
        table = (ROOT / "docs/amdgpu/coverage.tsv").read_text()
        rows = {field for line in table.splitlines() for field in line.split("\t")}
        sources = [source for group in GOALS for source in group_sources(group)]
        self.assertEqual(len(sources), len(set(sources)))
        self.assertEqual({*sources, *ROWS} - rows, set())
        self.differences.check_all()

    def test_instruction_with_exact_values_in_ptx(self):
        """A float row is `review` with its class, and never `pass`. The statement is one that imports the scope."""
        instr = "AMDGPU/Lowering/Instr"
        names = ("IdealWordExpected", "ideal_word_expected")
        check = contracts.Check(f"{instr}/IdealSpec.lean", *(f"AMDGPU.Lowering.Rows.{name}" for name in names))
        rule = contracts.Contract(f"{instr}/Registered.lean", {names[0]: check}, differences=("exact-values",))
        apart = {names[0]: replace(check, statement_module=f"{instr}/IntegerRowsSpec.lean")}

        def check_row(state, rule, row="ffma"):
            self.differences.check_row(state, "instr", "gfx942", row, (rule,))

        check_row("review", rule)
        for message, *arguments in (
            ("need the approval", "pass", rule),
            ("has not approved", "approved", rule),
            ("must list", "review", replace(rule, differences=None)),
            ("must list", "pass", replace(rule, differences=())),
            ("does not import the scope", "review", replace(rule, checks=apart)),
            ("outside the scopes", "review", rule, "mov"),
        ):
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                check_row(*arguments)
        for row, classes in INSTRUCTION_DIFFERENCES.items():
            self.assertEqual(set(classes), set(ROWS[row].split()))

    def test_every_route_states_its_ranges(self):
        """Every kernel takes 48-bit addresses, so a goal without that class has its ranges still unwritten."""
        disproof = "?dq-convert-gfx942-wait"
        for (target, kernel, source), classes in required_differences().items():
            if source.endswith("BugDisproof.lean") or disproof in classes:
                continue
            with self.subTest(target=target, kernel=kernel, source=source):
                unwritten = any(name.startswith("?") and name.endswith("-range") for name in classes)
                self.assertTrue("address-space" in classes or unwritten)

    def test_overview_has_one_row_per_entry(self):
        overview = (self.pages / "README.md").read_text()
        entries = {
            f"[{name}]({name}.md)": json.loads((self.pages / f"{name}.json").read_text())["scopes"].values()
            for name in self.differences.names()
        }
        unwritten = json.loads((self.pages / "unwritten.json").read_text())
        entries |= {f"`{name}`": entry["scopes"] for name, entry in unwritten.items()}
        for name, scopes in entries.items():
            with self.subTest(name=name):
                goals = {goal for scope in scopes for goal in scope.get("goals", scope.get("rows"))}
                self.assertEqual(overview.count(f"| {name} | {len(goals)} |"), 1)

    def test_kernel_renamed_to_another_official_kernel(self):
        path = self.pages / "forward-fixed-shape.json"
        text = path.read_text()
        for name, message in (
            ("CK/FmhaFwdKernel", "lacks"),
            ("AITER/fmha_bwd_hd128_odo_bf16", "lacks"),
            ("AITER/fmha_fwd_hd128_fp8", "lacks"),
            ("CK/attn_fwd", "unknown official kernel"),
            ("CK/kentry", "unknown official kernel"),
        ):
            with self.subTest(name=name):
                path.write_text(text.replace("AITER/attn_fwd", name))
                self.rejects(message)

    def test_unwritten_entry_deleted(self):
        path = self.pages / "unwritten.json"
        reasons = json.loads(path.read_text())
        for name in reasons:
            with self.subTest(name=name):
                rest = {key: value for key, value in reasons.items() if key != name}
                path.write_text(json.dumps(rest))
                self.rejects(rf"lacks .*{name}")
        path.unlink()
        self.rejects("lacks")

    def test_page_deleted(self):
        for name in self.differences.names():
            with self.subTest(name=name):
                moved = []
                for suffix in (".json", ".md"):
                    path = self.pages / f"{name}{suffix}"
                    moved.append((path, path.read_bytes()))
                    path.unlink()
                self.rejects(rf"lacks .*{name}")
                for path, content in moved:
                    path.write_bytes(content)
        shutil.rmtree(self.pages)
        self.rejects("lacks")


if __name__ == "__main__":
    unittest.main()
