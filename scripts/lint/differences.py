"""Differences from the PTX statements, and the user's approvals of them.

  differences.py            check every definition and approval, and print their state
  differences.py <class>    print the digest that an approval of this class must name

`docs/amdgpu/differences/<class>.json` defines the scope of a class and `<class>.md` explains it.
`docs/amdgpu/differences/unwritten.json` lists known differences without a page, by a short name. They block
`pass` and `approved`.
Both name the official kernels that they are about as `<provider>/<kernel>`, the folders of the certificates. A
contract is checked against the entries for its own kernel, so two routes to one goal keep their own differences.
`required.py` fixes which of them every kernel and goal must have. A missing or an additional one is an error.
A difference of a `lean` or `instr` row names the row in place of a goal and a kernel.
`docs/amdgpu/approvals/<class>.json` is written by the user only. This script can check that an approval
is complete and still fits the scope. It cannot check who wrote it, so it prints the recorded words and the commit.
"""

import hashlib
import json
import re
import subprocess
import sys
from datetime import date, datetime, timezone
from itertools import product
from pathlib import Path

from contracts import Check, check_complete, contracts_for
from required import kernel_targets, required_differences, row_differences

from lean import code_only

ROOT = Path(__file__).resolve().parents[2]
SCOPE_FIELDS = {"title", "modules", "scopes"}
ROW_FIELDS = {"targets", "goals", "kernels"}
PART_FIELDS = ROW_FIELDS | {"included", "excluded"}
TABLE_FIELDS = {"targets", "rows", "included", "excluded"}
REASON_FIELDS = {"reason", "scopes"}
APPROVAL_FIELDS = {"difference", "scopes", "quote", "date", "scope_sha256"}

CERTIFICATE = re.compile(
    r"AMDGPU/(?P<target>gfx\w+)/(?P<kernel>\w+/\w+)/[\w-]+/(Goal|BugDisproof)\.lean"
)
# Official kernels of `required.py` without a capture in docs/amdgpu/evidence/isa-kernels.tsv. The symbols are those of
# the code objects in hsa/ of ROCm/aiter.
UNCAPTURED = {
    ("gfx942", "AITER/fmha_bwd_hd128_bf16_a32_rtna"),
    ("gfx942", "AITER/fmha_bwd_hd128_bf16_a32_rtna_psskddv_group"),
    ("gfx950", "AITER/fmha_bwd_hd128_bf16_causal_br_a32_psskddv"),
    ("gfx942", "AITER/fmha_fwd_hd128_fp8"),
    ("gfx950", "AITER/fmha_fwd_hd128_fp8_gfx950"),
    ("gfx942", "AITER/fmha_fwd_hd128_fp8_group"),
    ("gfx950", "AITER/fmha_fwd_hd128_fp8_group_gfx950"),
}


def is_text(value):
    return isinstance(value, str) and bool(value.strip())


def is_names(value):
    return (
        isinstance(value, list)
        and bool(value)
        and all(map(is_text, value))
        and len(set(value)) == len(value)
    )


def read_object(path, fields):
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        raise ValueError(f"{path}: {error}") from error
    if not isinstance(data, dict) or data.keys() != fields:
        raise ValueError(f"{path}: expected exactly the fields {sorted(fields)}")
    return data


def certified_kernel(module, target):
    """The `<provider>/<kernel>` of a production certificate."""
    match = CERTIFICATE.fullmatch(module)
    if not match or match["target"] != target:
        raise ValueError(f"{module}: not a production certificate for {target}")
    return match["kernel"]


def is_symbol(name, symbol):
    """Whether a code object symbol is that of `<provider>/<kernel>`."""
    provider, _, kernel = name.partition("/")
    mangled = f"{len(kernel)}{kernel}"
    if provider == "AITER":
        return symbol in {kernel, f"_ZN5aiter{mangled}E"}
    entry = rf"_ZN7ck_tile6kentryI(NS_\d+gfx\w+?_tE)?Li\dENS_{mangled}I"
    return provider == "CK" and re.match(entry, symbol) is not None


class Differences:
    def __init__(self, root=ROOT, required=None, targets=None):
        """Tests pass their own `required` table and the targets of its kernels."""
        self.root = root
        if required is None:
            required = required_differences() | row_differences()
        self.required = required
        self.targets = kernel_targets() if targets is None else targets
        self.folder = root / "docs/amdgpu/differences"
        self.approvals = root / "docs/amdgpu/approvals"

    def names(self):
        names = {path.stem for path in self.folder.glob("*.json")}
        return sorted(names - {"unwritten"})

    def rows(self, path, part):
        """The (target, kernel, source) of a scope. A kernel counts only on the targets that it is built for.
        A row of the coverage table that is not a goal has no kernel."""
        if "rows" in part:
            return {(target, "", row) for target, row in product(part["targets"], part["rows"])}
        for name in part["kernels"]:
            if name not in self.targets:
                raise ValueError(f"{path}: unknown official kernel {name}")
            if not self.targets[name] & set(part["targets"]):
                raise ValueError(f"{path}: {name} is not built for {part['targets']}")
        return {
            (target, name, source)
            for target, name, source in product(
                part["targets"], part["kernels"], part["goals"]
            )
            if target in self.targets[name]
        }

    def check_targets(self):
        """Every kernel of `required.py` is in a captured or listed official code object for its target."""
        table = self.root / "docs/amdgpu/evidence/isa-kernels.tsv"
        captured = [
            line.split("\t")
            for line in table.read_text(encoding="utf-8").splitlines()[1:]
        ]
        for name, targets in self.targets.items():
            for target in targets:
                if (target, name) not in UNCAPTURED and not any(
                    row[0] == target and is_symbol(name, row[2]) for row in captured
                ):
                    raise ValueError(
                        f"{table}: no official code object of {name} for {target}"
                    )

    def reasons(self):
        """The known differences that no page explains yet."""
        path = self.folder / "unwritten.json"
        if not path.is_file():
            return {}
        reasons = json.loads(path.read_text(encoding="utf-8"))
        for name, reason in reasons.items():
            if reason.keys() != REASON_FIELDS or not is_text(reason["reason"]):
                raise ValueError(
                    f"{path}: {name} needs exactly {sorted(REASON_FIELDS)}"
                )
            for part in reason["scopes"]:
                if part.keys() != ROW_FIELDS or not all(map(is_names, part.values())):
                    raise ValueError(
                        f"{path}: {name} needs exactly {sorted(ROW_FIELDS)}"
                    )
        return reasons

    def recorded(self):
        """What `required.py` fixes, as the pages and `unwritten.json` have it."""
        found = {}
        for name in self.names():
            for part in self.scope(name)["scopes"].values():
                for row in self.rows(self.folder / f"{name}.json", part):
                    found.setdefault(row, set()).add(name)
        for name, reason in self.reasons().items():
            for part in reason["scopes"]:
                for row in self.rows(self.folder / "unwritten.json", part):
                    found.setdefault(row, set()).add(f"?{name}")
        return found

    def check_required(self):
        """The pages and `unwritten.json` record exactly the differences of `required.py`."""
        found = self.recorded()
        for row in sorted(found.keys() | self.required.keys()):
            target, kernel, source = row
            recorded, required = found.get(row, set()), self.required.get(row, set())
            if recorded != required:
                raise ValueError(
                    f"{source}: {kernel} for {target} lacks {sorted(required - recorded)} "
                    f"and has {sorted(recorded - required)} beyond required.py"
                )

    def scope(self, name):
        path = self.folder / f"{name}.json"
        data = read_object(path, SCOPE_FIELDS)
        page = path.with_suffix(".md")
        if not page.is_file() or not page.read_text(encoding="utf-8").strip():
            raise ValueError(f"{path}: missing page {page.name}")
        scopes = data["scopes"]
        if not is_text(data["title"]) or not is_names(data["modules"]):
            raise ValueError(f"{path}: needs a title and the modules that define it")
        if not isinstance(scopes, dict) or not scopes:
            raise ValueError(f"{path}: no scopes")
        seen = set()
        for key, part in scopes.items():
            fields = PART_FIELDS
            if isinstance(part, dict) and "rows" in part:
                fields = TABLE_FIELDS
            if not isinstance(part, dict) or part.keys() != fields:
                raise ValueError(f"{path}: {key} needs exactly {sorted(fields)}")
            if not is_text(part["included"]) or not is_text(part["excluded"]):
                raise ValueError(f"{path}: {key} does not state both parts")
            if not all(is_names(part[field]) for field in fields - {"included", "excluded"}):
                raise ValueError(f"{path}: {key} has no targets, goals or kernels")
            rows = self.rows(path, part)
            if seen & rows:
                raise ValueError(
                    f"{path}: {key} repeats a goal and kernel of another scope"
                )
            seen |= rows
        return data

    def find(self, module):
        paths = (self.root / package / module for package in ("specs", "lean"))
        return next(
            (path for path in paths if path.suffix == ".lean" and path.is_file()), None
        )

    def closure(self, modules):
        """These modules of specs/ and everything they import from specs/ and lean/."""
        found, waiting = {}, list(modules)
        while waiting:
            module = waiting.pop()
            if module in found:
                continue
            path = self.find(module)
            if ".." in Path(module).parts or path is None:
                raise ValueError(f"no module {module}")
            found[module] = path.read_bytes()
            for imported in re.findall(
                r"^\s*(?:public\s+)?import\s+(?:all\s+)?(\S+)",
                code_only(found[module].decode()),
                re.MULTILINE,
            ):
                relative = imported.replace(".", "/") + ".lean"
                if self.find(relative):
                    waiting.append(relative)
        return found

    def digest(self, name):
        """Identify the definition, the page the user reads, and the Lean definitions of the scope."""
        parts = {f"{name}.json": json.dumps(self.scope(name), sort_keys=True).encode()}
        parts[f"{name}.md"] = (self.folder / f"{name}.md").read_bytes()
        parts.update(self.closure(self.scope(name)["modules"]))
        hashes = {key: hashlib.sha256(part).hexdigest() for key, part in parts.items()}
        return hashlib.sha256(json.dumps(hashes, sort_keys=True).encode()).hexdigest()

    def approval(self, name):
        """The user's approval of a class, or an error that says why it does not hold."""
        path = self.approvals / f"{name}.json"
        if not path.is_file():
            raise ValueError(f"{name}: the user has not approved this difference")
        data = read_object(path, APPROVAL_FIELDS)
        if data["difference"] != name or not is_text(data["quote"]):
            raise ValueError(f"{path}: needs the class and the words of the user")
        try:
            day = date.fromisoformat(data["date"])
        except (TypeError, ValueError) as error:
            raise ValueError(f"{path}: invalid date") from error
        if day > datetime.now(timezone.utc).date():
            raise ValueError(f"{path}: the date is in the future")
        if (
            not is_names(data["scopes"])
            or set(data["scopes"]) - self.scope(name)["scopes"].keys()
        ):
            raise ValueError(f"{path}: unknown or missing scopes")
        if data["scope_sha256"] != self.digest(name):
            raise ValueError(
                f"{path}: expired, the scope changed after the approval. Use review@ for its rows"
            )
        return data

    def check_row(self, state, kind, target, source, rules=None):
        """A row with a difference is `review` or, once the user approved its scope, `approved`."""
        rules = contracts_for(target, source) if rules is None else rules
        production = kind in {"goal", "disproof"}
        if production and not rules:
            raise ValueError(f"{source}: no contract for {target}")
        for rule in rules:
            self.check_rule(state, production, target, source, rule)
        if state != "review":
            check_complete(rules)
        if state != "pass" and not any(rule.differences for rule in rules):
            raise ValueError(f"{source}: no difference to approve")

    def check_rule(self, state, production, target, source, rule):
        """One contract lists exactly the classes whose scopes name its kernel."""
        if production and rule.differences is None:
            raise ValueError(
                f"{source}: the contract must state its differences from PTX"
            )
        names = set(rule.differences or ())
        checks = [check for check in rule.checks.values() if isinstance(check, Check)]
        partial = {check.outcome for check in checks} & {"served", "restricted"}
        if partial and not names:
            raise ValueError(
                f"{source}: a {partial.pop()} result is a difference from PTX"
            )

        scopes, unwritten = {}, []
        kernel = certified_kernel(rule.module, target) if production else ""
        row = (target, kernel, source)
        if production and row not in self.required:
            raise ValueError(
                f"{source}: required.py has no entry for {kernel} on {target}"
            )
        if row in self.required or names:
            self.check_required()
            scopes = {
                name: key
                for name in self.names()
                for key, part in self.scope(name)["scopes"].items()
                if row in self.rows(name, part)
            }
            unwritten = sorted(
                name for name in self.required.get(row, ()) if name.startswith("?")
            )
        if scopes.keys() - names:
            raise ValueError(
                f"{source}: the contract for {kernel or source} must list {sorted(scopes.keys() - names)}"
            )
        if names - scopes.keys():
            raise ValueError(
                f"{source}: {kernel or source} for {target} is outside the scopes of {sorted(names - scopes.keys())}"
            )
        if unwritten and state in {"pass", "approved"}:
            raise ValueError(f"{source}: differences without a page: {unwritten}")
        if state == "pass" and names:
            raise ValueError(f"{source}: {sorted(names)} need the approval of the user")
        for name, key in sorted(scopes.items()):
            modules = set(self.scope(name)["modules"])
            apart = [
                check.statement
                for check in checks
                if modules - self.closure([check.statement_module]).keys()
            ]
            # A goal has one statement in several parts. The statements of other rows each have a subject of their own.
            if apart and (production or len(apart) == len(checks)):
                raise ValueError(
                    f"{source}: {apart[0]} does not import the scope of {name}"
                )
            if state == "approved" and key not in self.approval(name)["scopes"]:
                raise ValueError(
                    f"{source}: the user has not approved scope {key} of {name}"
                )

    def commit(self, path):
        """The commit that last changed a file. It names an author, which is no proof of who wrote the words."""
        log = subprocess.run(
            ["git", "-C", self.root, "log", "-1", "--format=%h by %an", "--", path],
            check=False,
            capture_output=True,
            text=True,
        )
        return log.stdout.strip() or "not committed"

    def check_all(self):
        """Describe every class. An approval without a class, or one that no longer holds, is an error."""
        names = self.names()
        self.check_targets()
        self.check_required()
        for path in sorted(self.approvals.glob("*")):
            if path.suffix != ".json" or path.stem not in names:
                raise ValueError(f"{path}: no such difference")
        result = []
        for name in names:
            digest = self.digest(name)
            if not (self.approvals / f"{name}.json").is_file():
                result.append(f"difference {name}: awaiting the user, scope {digest}")
                continue
            record = self.approval(name)
            result.append(
                f"difference {name}: scopes {record['scopes']} approved {record['date']}, "
                f"{self.commit(self.approvals / f'{name}.json')}: {record['quote']}"
            )
        for name, reason in self.reasons().items():
            result.append(f"difference {name}: no page yet, {reason['reason']}")
        return result


if __name__ == "__main__":
    try:
        if len(sys.argv) > 1:
            print(Differences().digest(sys.argv[1]))
        else:
            print("\n".join(Differences().check_all()))
    except ValueError as error:
        raise SystemExit(str(error)) from error
