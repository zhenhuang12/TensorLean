"""Check the PTX baseline inventory and AMDGPU progress ledger offline."""

import argparse
import csv
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

from baseline import MAIN, PROOFS, check_inputs, worktree_files
from contracts import (
    Skip,
    check_code_objects,
    check_contract,
    code_objects,
    contracts_for,
    proof_records,
)
from differences import Differences
from layout import PROVIDERS, proof_error

from lean import code_only

targets = ["gfx950", "gfx942", "gfx1250"]
repo = Path(__file__).resolve().parents[2]
root = repo / "docs/amdgpu"
evidence = (root / "evidence").resolve()
support = (root / "library-support.md").read_text(encoding="utf-8").splitlines()
KINDS = ("lean", "instr", "specs", "lowered", "shared", "goal", "disproof")
# `review`: proved with a difference from PTX that awaits the user. `approved`: the user approved it.
PROVED = ("pass", "review", "approved")
STATES = ("todo", "blocked", "skip", *PROVED)
# `served` and `restricted` hold on a part of the PTX domain. Only `served` comes with a refutation on the rest.
OUTCOMES = ("proved", "disproved", "served", "restricted")

SHARED_FIELDS = {
    "target",
    "sources",
    "certificate",
    "declarations",
    "hardware",
    "hardware_rows",
}
PRODUCTION_FIELDS = SHARED_FIELDS | {
    "launches",
    "program",
    "variants",
    "code_objects",
}

# Instances without an official AMD implementation, reviewed one by one.
# docs/amdgpu/evidence/skips has the search behind each entry.
FP32_COMBINE = {
    "e749ff1123",
    "f366104e8e",
    "fc377616d1",
    "sm90_011099e26e",
    "sm90_03b18c70c8",
    "sm90_1041ea30e2",
    "sm90_1a15ad5bf8",
    "sm90_21b8042c24",
    "sm90_2bf9be86c6",
    "sm90_36bef9c8df",
    "sm90_4497d078d3",
    "sm90_4d13556109",
    "sm90_53f260899f",
    "sm90_6f43da42e4",
    "sm90_89022c9e69",
    "sm90_89328f2f51",
    "sm90_8ab1b525c7",
    "sm90_9eb69f6733",
}
FP8_ACCUMULATE = (
    "proofs/DeepGEMM/sm100_fp8_fp4_gemm_1d1d_impl/sm100_91663a94fc/",
    "proofs/DeepGEMM/sm100_fp8_fp4_gemm_1d1d_impl/sm100_d72bd7383c/",
    "proofs/DeepGEMM/sm90_fp8_gemm_1d1d_impl/sm90_58105840a4/",
    "proofs/DeepGEMM/sm90_fp8_gemm_1d2d_impl/badc1a3c53/",
)


def skip_reason(source, target):
    if target not in {"gfx950", "gfx942"}:
        return None
    if source.startswith("proofs/FA4/") or "/flash_attention_4/" in source:
        return "fa4"
    if "/prepare_varlen_num_blocks_kernel/" in source:
        return "fa3-scheduler"
    if "/flash_attention_3/" in source and "/flash_prepare_scheduler" in source:
        return "fa3-scheduler"
    path = source.split("/")
    if source.startswith("proofs/FA3/FlashAttnFwdCombine/") and path[3] in FP32_COMBINE:
        return "f3-combine-fp32"
    if source.startswith("proofs/FA3/FlashAttnFwdSm90/b1c44e7c77/"):
        return "f3-varlen-append"
    if target == "gfx942" and source.startswith(FP8_ACCUMULATE):
        return "dg-fp8-accumulate-gfx942"
    if "/smxx_layout" in source or source.startswith(
        (
            "proofs/DeepGEMM/pack_fp32_into_ue8m0/",
            "proofs/DeepGEMM/transpose_and_pack_fp32_into_ue8m0/",
            "proofs/DeepGEMM/transpose_fp32/",
        )
    ):
        return "dg-layout"
    return None


def exported_names(fork, relative):
    entry = fork / relative
    if not entry.is_file():
        raise SystemExit(f"missing PTX entry: {entry}")
    code = code_only(entry.read_text(encoding="utf-8"))
    names = re.findall(r"^\s*#check\s+@(\S+)", code, re.MULTILINE)
    if names:
        return names

    # Six DeepGEMM entries expose the declarations via the imported module.
    module = relative.parent / "Internal/Disproof/Disproof.lean"
    expected = ".".join(module.with_suffix("").parts)
    if relative.name != "BugDisproof.lean" or code.strip() != f"import {expected}":
        raise SystemExit(f"{entry}: no exported declarations")
    body = code_only((fork / module).read_text(encoding="utf-8"))
    namespace = re.search(r"^namespace (\S+)", body, re.MULTILINE)
    aliases = re.findall(r"^#print axioms (\S+)", body, re.MULTILINE)
    if not namespace or not aliases:
        raise SystemExit(f"{module}: missing re-exported declarations")
    return [f"{namespace[1]}.{alias}" for alias in aliases]


def check_device_report(path, name, target, cases):
    """The cited report is for this target, has no failure and ran the contract's cases."""
    if not isinstance(name, str) or Path(name).is_absolute() or ".." in name:
        raise SystemExit(f"{path}: hardware must name a report in the evidence folder")
    try:
        report = json.loads((evidence / name).read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        raise SystemExit(f"{path}: invalid device report {name}: {error}")
    if not isinstance(report, dict) or report.get("target") != target:
        raise SystemExit(f"{path}: device report {name} is not for {target}")
    if report.get("failures") != []:
        raise SystemExit(f"{path}: device report {name} does not state zero failures")
    ran = report.get("cases", {})
    for case in sorted(cases):
        if case not in ran or ran[case].get("failure_count") != 0:
            raise SystemExit(f"{path}: {name} has no passing case {case}")


def check_provenance(path, kind, source, target, fork, names):
    try:
        record = json.loads(path.read_text(encoding="utf-8"))
    except ValueError as error:
        raise SystemExit(f"{path}: invalid JSON: {error}")
    if not isinstance(record, dict) or record.get("target") != target:
        raise SystemExit(f"{path}: expected evidence for {target}")
    if record.get("sources") != [source]:
        raise SystemExit(f"{path}: expected exactly the coverage key {source}")
    # A field that nothing checks could claim a result the replay never saw.
    production = kind in {"goal", "disproof"}
    unknown = record.keys() - (PRODUCTION_FIELDS if production else SHARED_FIELDS)
    if unknown:
        raise SystemExit(f"{path}: unchecked evidence fields {sorted(unknown)}")
    rules = contracts_for(target, source)
    for field, cases in (
        ("hardware", {case for rule in rules for case in rule.device_cases}),
        ("hardware_rows", {case for rule in rules for case in rule.row_cases}),
    ):
        if cases or field in record:
            check_device_report(path, record.get(field), target, cases)
    try:
        check_contract(record, target, source, kind, names, repo)
    except ValueError as error:
        raise SystemExit(f"{path}: {error}") from error
    if not production:
        return
    for _, variant in proof_records(record, target, source):
        check_production(path, variant, kind, target, fork, names, source)
    try:
        check_code_objects(fork, rules)
    except ValueError as error:
        raise SystemExit(f"{path}: {error}") from error


def check_production(path, record, kind, target, fork, names, source):
    declarations = record.get("declarations")
    if not isinstance(declarations, dict):
        raise SystemExit(f"{path}: missing declaration mapping")
    for name in [*names, *(name for name in declarations if name not in names)]:
        item = declarations.get(name)
        if not isinstance(item, dict):
            raise SystemExit(f"{path}: missing declaration {name}")
        if item.get("outcome") == "skip":
            fields = ("reason", "official_reference")
        elif item.get("outcome") in OUTCOMES:
            fields = ("theorem", "statement", "axioms_log")
        else:
            raise SystemExit(f"{path}: unknown result for {name}")
        for field in fields:
            if not isinstance(item.get(field), str) or not item[field].strip():
                raise SystemExit(f"{path}: missing {field} for {name}")
    if all(declarations[name]["outcome"] == "skip" for name in names):
        raise SystemExit(f"{path}: no applicable declarations for {source}")
    certificate = record.get("certificate")
    if not isinstance(certificate, str):
        raise SystemExit(f"{path}: missing AMD certificate")
    relative = Path(certificate)
    expected = {"Goal.lean"} if kind == "goal" else {"Goal.lean", "BugDisproof.lean"}
    if (
        proof_error(relative)
        or relative.parts[:2] != ("AMDGPU", target)
        or ".." in relative.parts
        or relative.name not in expected
    ):
        raise SystemExit(f"{path}: invalid certificate path {certificate}")
    entry = (fork / relative).resolve()
    if (
        fork.resolve() / "AMDGPU" / target not in entry.parents
        or not entry.is_file()
        or not entry.stat().st_size
    ):
        raise SystemExit(f"{path}: missing or misdirected certificate {certificate}")
    launches = record.get("launches")
    if not isinstance(launches, list) or not launches:
        raise SystemExit(f"{path}: missing production launches")
    for launch in launches:
        if (
            not isinstance(launch, dict)
            or not isinstance(launch.get("repository"), str)
            or launch["repository"] not in PROVIDERS[relative.parts[2]]
        ):
            raise SystemExit(f"{path}: unknown production provider")
        for key in ("entry", "backend", "symbol", "dispatch_log"):
            if not isinstance(launch.get(key), str) or not launch[key].strip():
                raise SystemExit(f"{path}: missing launch field {key}")
        for key, length in (("revision", 40), ("code_object_sha256", 64)):
            value = launch.get(key)
            if not isinstance(value, str) or not re.fullmatch(
                f"[0-9a-f]{{{length}}}", value
            ):
                raise SystemExit(f"{path}: invalid {key}")


def check_status(kind, source, cell, target, line, fork, names):
    location = f"coverage.tsv:{line} {target}"
    if cell == "todo":
        return "todo"
    if target == "gfx1250":
        raise SystemExit(f"{location}: deferred target must stay todo")
    state, _, ref = cell.partition("@")
    if state == "skip":
        if (
            kind in {"lean", "instr"}
            or ref != skip_reason(source, target)
            or f"### {ref}" not in support
        ):
            raise SystemExit(f"{location}: invalid skip for {source}")
        return state
    path = (evidence / ref).resolve()
    if (
        state not in {"blocked", *PROVED}
        or Path(ref).is_absolute()
        or evidence not in path.parents
    ):
        raise SystemExit(f"{location}: invalid status or evidence reference")
    if not path.is_file() or not path.stat().st_size:
        raise SystemExit(f"{location}: missing evidence {ref}")
    if state in PROVED:
        check_provenance(path, kind, source, target, fork, names)
        try:
            differences.check_row(state, kind, target, source)
        except ValueError as error:
            raise SystemExit(f"{location}: {error}") from error
    return state


def compare(label, expected, actual):
    if expected != actual:
        missing = sorted(expected - actual)[:5]
        extra = sorted(actual - expected)[:5]
        raise SystemExit(
            f"{label} inventory mismatch: missing={missing}, extra={extra}"
        )


def totals(target, kinds):
    result = {s: sum(counts[target, k, s] for k in kinds) for s in STATES}
    result["total"] = sum(result.values())
    result["applicable"] = result["total"] - result["skip"]
    result["open"] = result["applicable"] - result["pass"] - result["approved"]
    return result


def write_matrix(target, entries):
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(
        [
            "target",
            "kind",
            "source",
            "obligation",
            "state",
            "outcome",
            "statement",
            "theorem",
            "module",
            "evidence",
            "capture_sha256",
            "code_objects",
        ]
    )
    for kind, source, cell, names, contract in entries:
        state, _, ref = cell.partition("@")
        checks = contract.checks if contract else {}
        objects = " ".join(
            f"{count['registered']}/{count['required']}"
            for count in code_objects(contracts_for(target, source)).values()
        )
        extra = [name for name in checks if name not in names]
        for name in [*names, *extra] or [""]:
            check = checks.get(name)
            outcome = statement = theorem = ""
            evidence = ref
            item_state = state
            if isinstance(check, Skip):
                if state in PROVED:
                    item_state = "skip"
                evidence = f"{check.reason} {check.official_reference}"
            elif check:
                statement = check.statement
                theorem = check.theorem
                if state in PROVED:
                    outcome = check.outcome
            writer.writerow(
                [
                    target,
                    kind,
                    source,
                    name,
                    item_state,
                    outcome,
                    statement,
                    theorem,
                    contract.module if contract else "",
                    evidence,
                    contract.capture_sha256 if contract else "",
                    objects,
                ]
            )


def check_sources(ledger):
    current = worktree_files(repo, "lean/*.lean", "specs/*.lean")
    ptx = {
        p for p in current if Path(p).parts[1].split(".")[0] not in {"Common", "AMDGPU"}
    }
    compare("lean/specs", ledger["lean"] | ledger["specs"], ptx)
    syntax = code_only(
        (repo / "lean/PtxSem/Semantics/Syntax.lean").read_text(encoding="utf-8")
    )
    body = syntax.partition("inductive Instr where")[2].partition(
        "structure Guard where"
    )[0]
    constructors = set(re.findall(r"^\s*\|\s+(\w+)", body, re.MULTILINE))
    compare("Instr", ledger["instr"], constructors)


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--proofs", type=Path, help="local TensorLean.proof checkout")
mode = parser.add_mutually_exclusive_group()
mode.add_argument(
    "--matrix",
    choices=targets,
    help="export each source obligation and its AMD evidence as TSV",
)
mode.add_argument(
    "--json",
    action="store_true",
    help="emit declared coverage by target, kind and exported PTX obligation",
)
mode.add_argument(
    "--list-exports",
    action="store_true",
    help="print source and PTX declaration names as TSV",
)
mode.add_argument(
    "--require-complete", choices=targets, help="fail on any open row for this target"
)
args = parser.parse_args()

fork = args.proofs or repo / "proofs"
if args.proofs is None and not (fork / ".git").exists():
    fork = Path.home() / "TensorLean.proof"
if not (fork / ".git").exists():
    raise SystemExit("missing proof fork or initialized submodule")

differences = Differences(repo)
try:
    approvals = differences.check_all()
except ValueError as error:
    raise SystemExit(str(error)) from error

keys = []
exports = []
ledger = {}
proof_files = set()
instances = set()
counts = Counter()
outcomes = Counter()
incomplete = {target: {} for target in targets}
matrix = []
with (root / "coverage.tsv").open(encoding="utf-8", newline="") as stream:
    rows = csv.reader(stream, delimiter="\t")
    if next(rows, []) != ["kind", "source", *targets]:
        raise SystemExit("unexpected coverage header")
    for line, row in enumerate(rows, 2):
        if len(row) != 5:
            raise SystemExit(f"line {line}: invalid column count")
        kind, source, *cells = row
        ledger.setdefault(kind, set()).add(source)
        keys.append(f"{kind}\t{source}\n")
        names = []
        if source.startswith("proofs/"):
            path = Path(source).relative_to("proofs")
            proof_files.add(path)
            if kind in {"goal", "disproof"}:
                instances.add(path.parent)
                names = exported_names(fork, path)
                exports.extend(f"{source}\t{name}\n" for name in names)
        for target, cell in zip(targets, cells):
            state = check_status(kind, source, cell, target, line, fork, names)
            rules = contracts_for(target, source)
            if target == args.matrix:
                for contract in rules or (None,):
                    matrix.append((kind, source, cell, names, contract))
            counts[target, kind, state] += 1
            if state in PROVED:
                for folder, count in code_objects(rules).items():
                    if count["registered"] != count["required"]:
                        incomplete[target].setdefault(source, {})[folder] = count
            for name in names:
                export_state = state
                if state in PROVED and isinstance(rules[0].checks[name], Skip):
                    export_state = "skip"
                elif state in PROVED:
                    outcomes[target, rules[0].checks[name].outcome] += 1
                counts[target, "exports", export_state] += 1

digest = hashlib.sha256("".join(sorted(keys)).encode()).hexdigest()
if digest != "854fbf6f67681f32bde2d006765b9e3dfed4cabcb859d3aad0774655e3f9f1d6":
    raise SystemExit("baseline key mismatch")

export_digest = hashlib.sha256("".join(sorted(exports)).encode()).hexdigest()
if export_digest != "9fce22bf9a2fa6cd328d3b0fcd155308d13dce141c59fe89eb8434cf354b4ea6":
    raise SystemExit("PTX export mismatch: check #check and re-exported declarations")

check_sources(ledger)
base = PROOFS
try:
    check_inputs(repo, fork)
except (ValueError, OSError, subprocess.CalledProcessError) as error:
    raise SystemExit(f"baseline validation failed: {error}") from error
try:
    paths = subprocess.check_output(
        ["git", "-C", fork, "ls-tree", "-r", "--name-only", base], text=True
    ).splitlines()
except subprocess.CalledProcessError:
    raise SystemExit(f"cannot read pinned proof revision {base} in {fork}")
modules = {Path(p) for p in paths if p.endswith(".lean")}
inputs = {p for p in paths if p.endswith((".lean", ".ptx"))}
current = worktree_files(fork, "*.lean", "*.ptx")
compare(
    "PTX proof checkout",
    inputs,
    {p for p in current if p != "AMDGPU.lean" and not p.startswith("AMDGPU/")},
)
unassigned = {p for p in modules - proof_files if Path(*p.parts[:3]) not in instances}
if len(modules) != 6349 or len(instances) != 186 or proof_files - modules or unassigned:
    raise SystemExit(f"proof inventory mismatch: {proof_files - modules}, {unassigned}")
if args.matrix:
    write_matrix(args.matrix, matrix)
    raise SystemExit(0)
if args.list_exports:
    print("source\tdeclaration")
    print("".join(sorted(exports)), end="")
    raise SystemExit(0)
summary = {
    target: {
        "deferred": target == "gfx1250",
        "rows": totals(target, KINDS),
        "exports": totals(target, ["exports"]),
        "kinds": {kind: totals(target, [kind]) for kind in KINDS},
        "outcomes": {name: outcomes[target, name] for name in OUTCOMES},
        "incomplete_rows": incomplete[target],
    }
    for target in targets
}
if args.json:
    print(
        json.dumps(
            {
                "scope": "declared coverage",
                "baseline": {"main": MAIN, "proofs": PROOFS},
                "ptx_modules": len(modules),
                "targets": summary,
            },
            indent=2,
        )
    )
    raise SystemExit(0)
print(
    f"{fork}: {len(modules)} PTX Lean files, {len(instances)} instance directories, {len(exports)} exports"
)
print("\n".join(approvals))
for target in targets:
    if args.require_complete and target != args.require_complete:
        continue
    if summary[target]["deferred"]:
        print(f"{target}: deferred")
        continue
    for kind in KINDS:
        print(target, kind, " ".join(f"{s}={counts[target, kind, s]}" for s in STATES))
    for key in ("rows", "exports"):
        data = summary[target][key]
        print(
            f"{target} declared {key}: {data['pass']}/{data['applicable']} applicable, "
            f"{data['review']} awaiting the user's approval, {data['approved']} approved differences, "
            f"{data['skip']} skip, {data['open']} open"
        )
    print(
        f"{target} exports by outcome:",
        " ".join(f"{name}={outcomes[target, name]}" for name in OUTCOMES),
    )
    for source, folders in incomplete[target].items():
        for folder, count in folders.items():
            print(
                f"{target} incomplete {source}: {count['registered']} of {count['required']} "
                f"code objects of {folder} registered"
            )
if args.require_complete:
    pending = summary[args.require_complete]["rows"]["open"]
    if pending:
        raise SystemExit(f"{args.require_complete}: {pending} open rows")
