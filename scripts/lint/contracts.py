"""Independent sign-off contracts. Evidence may reference but never define a contract."""

import hashlib
import json
import re
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Check:
    statement_module: str
    statement: str
    theorem: str
    outcome: str = "proved"


@dataclass(frozen=True)
class Skip:
    reason: str
    official_reference: str


@dataclass(frozen=True)
class Contract:
    # Production entries use paths relative to the proof repo. Other checks
    # are owned by the main repo, relative to lean/ or specs/.
    module: str
    checks: dict[str, Check | Skip]
    capture_sha256: str | None = None


# Keyed by (target, PTX source). Register only independently reviewed AMD
# statements. Neither the vector fixture nor a launch check proves a whole row.
# Autotuned kernels may have multiple independently proved dispatches.
CONTRACTS: dict[tuple[str, str], Contract | tuple[Contract, ...]] = {}


def contracts_for(target, source):
    registered = CONTRACTS.get((target, source), ())
    return (registered,) if isinstance(registered, Contract) else registered


def proof_records(record, target, source):
    """Pair every reviewed contract with its evidence, never select by evidence alone."""
    rules = contracts_for(target, source)
    if not rules:
        raise ValueError(f"no independent checks registered for {target} {source}")
    if len(rules) == 1 and "variants" not in record:
        return [(rules[0], record)]
    variants = record.get("variants")
    digests = {rule.capture_sha256 for rule in rules}
    if (
        None in digests
        or len(digests) != len(rules)
        or not isinstance(variants, dict)
        or variants.keys() != digests
        or any(not isinstance(item, dict) for item in variants.values())
        or any(key in record for key in ("certificate", "declarations", "launches"))
    ):
        raise ValueError(f"invalid or incomplete dispatch variants for {source}")
    return [(rule, variants[rule.capture_sha256]) for rule in rules]


def capture_digest(data):
    fields = (
        "target",
        "target_id",
        "repository",
        "revision",
        "source_sha256",
        "source_trees",
        "entry",
        "backend",
        "shape_bshd",
        "seed",
        "dtype",
        "check",
        "rtol",
        "atol",
        "launches",
    )
    identity = {key: data[key] for key in fields}
    return hashlib.sha256(
        json.dumps(identity, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def check_contract(record, target, source, kind, names, root):
    bindings = proof_records(record, target, source)
    primary = bindings[0][0]
    seen = set()
    for contract, evidence in bindings:
        if not contract.checks:
            raise ValueError(f"no independent checks registered for {target} {source}")
        theorems = check_binding(contract, evidence, kind, names, root)
        if seen.intersection(theorems):
            raise ValueError("duplicate proof binding across dispatch variants")
        seen.update(theorems)
        for name, check in contract.checks.items():
            first = primary.checks[name]
            if isinstance(check, Skip) or isinstance(first, Skip):
                if check != first:
                    raise ValueError(f"inconsistent skip across variants for {name}")
            elif (
                check.statement_module != first.statement_module
                or check.statement != first.statement
                or check.outcome != first.outcome
            ):
                raise ValueError(f"inconsistent obligation across variants for {name}")
    return primary


def check_binding(contract, record, kind, names, root):
    production = kind in {"goal", "disproof"}
    if record.get("certificate") != contract.module:
        raise ValueError("certificate does not match the registered module")
    if production:
        if not re.fullmatch(r"[0-9a-f]{64}", contract.capture_sha256 or ""):
            raise ValueError(
                "production contract requires an exact program and launch binding"
            )
        if set(names) != contract.checks.keys():
            raise ValueError("contract does not cover the PTX declarations")
    elif contract.capture_sha256 or not main_module(root, contract.module):
        raise ValueError("invalid main-repo check module")
    items = record.get("declarations")
    if not isinstance(items, dict) or items.keys() != contract.checks.keys():
        raise ValueError("incomplete or unexpected declaration mapping")
    seen = set()
    for name, check in contract.checks.items():
        item = items[name]
        if isinstance(check, Skip):
            if not production or item != {
                "outcome": "skip",
                "reason": check.reason,
                "official_reference": check.official_reference,
            }:
                raise ValueError(f"unapproved skip for {name}")
            continue
        if not main_module(root, check.statement_module):
            raise ValueError("expected statement must belong to the main repo")
        if check.outcome not in {"proved", "disproved"} or check.theorem in seen:
            raise ValueError("invalid or duplicate proof binding")
        seen.add(check.theorem)
        if not isinstance(item, dict) or any(
            item.get(field) != getattr(check, field)
            for field in ("statement", "theorem", "outcome")
        ):
            raise ValueError(f"unapproved statement or theorem for {name}")
    if not seen:
        raise ValueError("a pass requires at least one checked theorem")
    return seen


def main_module(root, name):
    relative = Path(name)
    if relative.is_absolute() or ".." in relative.parts or relative.suffix != ".lean":
        return False
    return any((root / package / relative).is_file() for package in ("lean", "specs"))
