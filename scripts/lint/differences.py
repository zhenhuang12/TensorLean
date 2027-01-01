"""Differences from the PTX statements, and the user's approvals of them.

  differences.py            check every definition and approval, and print their state
  differences.py <class>    print the digest that an approval of this class must name

`docs/amdgpu/differences/<class>.json` defines the scope of a class and `<class>.md` explains it.
`docs/amdgpu/differences/unwritten.json` lists known differences without a page, by reason. They block
`pass` and `approved`.
`docs/amdgpu/approvals/<class>.json` is written by the user only. This script can check that an approval
is complete and still fits the scope. It cannot check who wrote it, so it prints the recorded words and the commit.
"""

import hashlib
import json
import re
import subprocess
import sys
from datetime import date, datetime, timezone
from pathlib import Path

from contracts import Check, contracts_for

from lean import code_only

ROOT = Path(__file__).resolve().parents[2]
SCOPE_FIELDS = {"title", "modules", "scopes"}
PART_FIELDS = {"targets", "goals", "included", "excluded"}
APPROVAL_FIELDS = {"difference", "scopes", "quote", "date", "scope_sha256"}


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


class Differences:
    def __init__(self, root=ROOT):
        self.root = root
        self.folder = root / "docs/amdgpu/differences"
        self.approvals = root / "docs/amdgpu/approvals"

    def names(self):
        names = {path.stem for path in self.folder.glob("*.json")}
        return sorted(names - {"unwritten"})

    def covers(self, name, target, source):
        return any(
            target in part["targets"] and source in part["goals"]
            for part in self.scope(name)["scopes"].values()
        )

    def unwritten(self, target, source):
        """The known differences of a row that no page explains yet."""
        path = self.folder / "unwritten.json"
        if not path.is_file():
            return []
        reasons = json.loads(path.read_text(encoding="utf-8"))
        for reason, part in reasons.items():
            if (
                part.keys() != {"targets", "goals"}
                or not is_names(part["targets"])
                or not is_names(part["goals"])
            ):
                raise ValueError(f"{path}: {reason} needs targets and goals")
        return [
            reason
            for reason, part in reasons.items()
            if target in part["targets"] and source in part["goals"]
        ]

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
            if not isinstance(part, dict) or part.keys() != PART_FIELDS:
                raise ValueError(f"{path}: {key} needs exactly {sorted(PART_FIELDS)}")
            if not is_text(part["included"]) or not is_text(part["excluded"]):
                raise ValueError(f"{path}: {key} does not state both parts")
            if not is_names(part["targets"]) or not is_names(part["goals"]):
                raise ValueError(f"{path}: {key} has no targets or goals")
            rows = {
                (target, goal) for target in part["targets"] for goal in part["goals"]
            }
            if seen & rows:
                raise ValueError(f"{path}: {key} repeats a goal of another scope")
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
        if kind in {"goal", "disproof"} and any(
            rule.differences is None for rule in rules
        ):
            raise ValueError(
                f"{source}: the contract must state its differences from PTX"
            )
        names = {name for rule in rules for name in rule.differences or ()}
        for rule in rules:
            outcomes = {
                check.outcome
                for check in rule.checks.values()
                if isinstance(check, Check)
            }
            if "served" in outcomes and not rule.differences:
                raise ValueError(f"{source}: a served result is a difference from PTX")
        for name in self.names():
            if self.covers(name, target, source) and name not in names:
                raise ValueError(f"{source}: the contract must list {name}")
        unwritten = self.unwritten(target, source)
        if unwritten and state in {"pass", "approved"}:
            raise ValueError(f"{source}: differences without a page: {unwritten}")
        if state == "pass":
            if names:
                raise ValueError(
                    f"{source}: {sorted(names)} need the approval of the user"
                )
            return
        if not names:
            raise ValueError(f"{source}: no difference to approve")
        for name in sorted(names):
            parts = self.scope(name)["scopes"]
            keys = [
                key
                for key, part in parts.items()
                if target in part["targets"] and source in part["goals"]
            ]
            if not keys:
                raise ValueError(f"{source}: outside the scopes of {name} for {target}")
            for check in (
                check
                for rule in rules
                if name in (rule.differences or ())
                for check in rule.checks.values()
                if isinstance(check, Check)
            ):
                imported = self.closure([check.statement_module]).keys()
                if set(self.scope(name)["modules"]) - imported:
                    raise ValueError(
                        f"{source}: {check.statement} does not import the scope of {name}"
                    )
            if state == "approved" and keys[0] not in self.approval(name)["scopes"]:
                raise ValueError(
                    f"{source}: the user has not approved scope {keys[0]} of {name}"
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
        return result


if __name__ == "__main__":
    try:
        if len(sys.argv) > 1:
            print(Differences().digest(sys.argv[1]))
        else:
            print("\n".join(Differences().check_all()))
    except ValueError as error:
        raise SystemExit(str(error)) from error
