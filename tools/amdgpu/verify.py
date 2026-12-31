"""Run a local proof fixture, the AMD offline gate, or a real AITER capture."""

import argparse
import csv
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
from dataclasses import asdict
from pathlib import Path
from zipfile import BadZipFile, ZipFile

from capture import (
    FA2_LAUNCHES,
    MACH,
    SOURCE_TREES,
    SOURCES,
    capture,
    inspect_kernel,
    sha256,
)

ROOT = Path(__file__).resolve().parents[2]
LINT = ROOT / "scripts/lint"
sys.path.insert(0, str(LINT))
from baseline import identities
from contracts import Skip, capture_digest, proof_records
from isa import InstructionIndex

DOCS = ROOT / "docs/amdgpu"
CASES = ROOT / "tests/amdgpu"
TRUSTED = {"propext", "Quot.sound", "Classical.choice"}
ARCHIVES = {
    "gfx950": "d69d743413be90dccb94646029aeba89096fe3483b2a4cf3af7fbfdc1190a8d1",
    "gfx942": "6cef392dc070a5717068f9b465d9cf86c37e5ab2b82cc8b9a98adcc689779168",
}
LEGACY_MANIFESTS = {
    "gfx950": "548f9369deb44ba4b740249ddafe489304935490778c1c1e52f160162d085d9d",
    "gfx942": "33c7ae225701d0a377f2746b6a26db0852f5b0c0ac1bc2c089e0e0086bbb5129",
}


def run(command, cwd=ROOT, env=None):
    result = subprocess.run(
        command,
        cwd=cwd,
        env=env,
        text=True,
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if result.returncode:
        raise RuntimeError(
            f"{command[0]} exited {result.returncode}: {result.stdout[-2000:]}"
        )
    return result.stdout


def audit(output, names):
    for name in names:
        if f"'{name}' does not depend on any axioms" in output:
            continue
        match = re.search(
            rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", output
        )
        if not match:
            raise ValueError(f"no axiom report for {name}")
        unexpected = {item.strip() for item in match[1].split(",")} - TRUSTED
        if unexpected:
            raise ValueError(f"{name} has unexpected axioms: {sorted(unexpected)}")


def compile_fixture(temp, module):
    version = run(["lean", "--version"])
    if "version 4.34.1," not in version:
        raise ValueError(f"unexpected Lean version: {version.strip()}")
    env = dict(os.environ, LEAN_PATH=temp)
    for name in ("AMDGPU/Target", module):
        obj = Path(temp) / (name + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run(
            [
                "lean",
                "-DwarningAsError=true",
                "-DautoImplicit=false",
                "-o",
                obj,
                name + ".lean",
            ],
            ROOT / "lean",
            env,
        )
    return env, version.strip()


def vector_copy(target):
    names = [
        "readEnabled",
        "bounded",
        "singleWriter",
        "covered",
        "copyAndFrame",
        "missingMask",
    ]
    spec = CASES / "VectorCopySpec.lean"
    header = "import AMDGPU.Semantics.VectorCopy\nopen AMDGPU AMDGPU.VectorCopy\n"
    with tempfile.TemporaryDirectory(prefix="tensorlean-case-", dir="/tmp") as temp:
        env, version = compile_fixture(temp, "AMDGPU/Semantics/VectorCopy")
        check = Path(temp) / "Audit.lean"
        check.write_text(
            spec.read_text()
            + "\n"
            + f"example (n : Nat) : InBounds .{target} true n := bounded _ n\n"
            + f"example : ¬ InBounds .{target} false 1 := missingMask _\n"
            + "".join(f"#print axioms AMDGPU.VectorCopy.{n}\n" for n in names)
        )
        output = run(["lean", "-DwarningAsError=true", check], ROOT, env)
        audit(output, [f"AMDGPU.VectorCopy.{n}" for n in names])
        check.write_text(
            header + f"example : InBounds .{target} false 1 := bounded .{target} 1\n"
        )
        rejected = subprocess.run(
            ["lean", check],
            cwd=ROOT,
            env=env,
            text=True,
            check=False,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if not rejected.returncode or "type mismatch" not in rejected.stdout.lower():
            raise ValueError(f"unexpected mutation result: {rejected.stdout[-800:]}")
    return {
        "scope": "vector-copy",
        "source": "synthetic wave64 model",
        "expectations": str(spec.relative_to(ROOT)),
        "expectations_sha256": sha256(spec),
        "target": target,
        "lean": version.strip(),
        "axioms": output.strip(),
        "missing_mask_mutation": "rejected",
    }


def check_capture(directory, target):
    data = json.loads((directory / "capture.json").read_text())
    if data["target"] != target or data["target_id"].split(":")[0] != target:
        raise ValueError("capture target mismatch")
    source_folder, interface, backward = SOURCES[data["revision"]]
    entry = (
        "aiter.ops.triton._triton_kernels."
        + source_folder.replace("/", ".")
        + ".interface_v2"
    )
    if (
        data["repository"] != "ROCm/aiter"
        or data["backend"] != "triton"
        or data["entry"] != entry
        or data["source_sha256"] != {"interface_v2.py": interface, "bwd.py": backward}
    ):
        raise ValueError("unrecognized AITER source or entry")
    if [row["symbol"] for row in data["launches"]] != FA2_LAUNCHES:
        raise ValueError("missing or unexpected FA2 dispatch")
    if (
        data["shape_bshd"] != [1, 128, 2, 128]
        or data["dtype"] != "bf16"
        or data["seed"] != 913
        or data["check"] != "FA2 Delta only"
        or data["atol"] != 1e-5
        or data["rtol"] != 1e-5
    ):
        raise ValueError("unexpected FA2 Delta sample configuration")
    isa = InstructionIndex(target)
    for row in data["launches"]:
        digest = row["code_object_sha256"]
        if not re.fullmatch("[a-f0-9]{64}", digest):
            raise ValueError("invalid code object digest")
        folder = directory / digest
        row["abi"] = inspect_kernel(folder, row, target, isa)
        for filename in ("kernel.amdgcn", "kernel.ttir"):
            if not (folder / filename).stat().st_size:
                raise ValueError(f"empty {filename}")
    if (
        data.get("source_trees") != SOURCE_TREES[data["revision"]]
        and sha256(directory / "capture.json") != LEGACY_MANIFESTS[target]
    ):
        raise ValueError("missing or modified AITER source trees")
    method = data.setdefault("revision_method", "legacy")
    if method not in {"legacy", "source-match", "git-head", "pep610"}:
        raise ValueError("unknown AITER revision method")
    verified = data["revision"] if method in {"git-head", "pep610"} else None
    if data.get("verified_revision") != verified:
        raise ValueError("inconsistent AITER revision evidence")
    return data


def launch_checks(target, directory=None):
    with tempfile.TemporaryDirectory(prefix="tensorlean-launch-", dir="/tmp") as temp:
        if directory is None:
            archive = DOCS / "evidence" / f"fa2-delta-{target}.zip"
            if sha256(archive) != ARCHIVES[target]:
                raise ValueError(f"{archive}: wrong capture digest")
            with ZipFile(archive) as source:
                source.extractall(temp)
            directory = Path(temp)
            identity = {"capture_sha256": ARCHIVES[target]}
        else:
            identity = {"manifest_sha256": sha256(directory / "capture.json")}
        data = check_capture(directory, target)
        env, version = compile_fixture(temp, "AMDGPU/Frontend/Launch")
        spec = CASES / "LaunchSpec.lean"
        declarations = [spec.read_text()]
        names = []
        for i, launch in enumerate(data["launches"]):
            abi = launch["abi"]
            args = ", ".join(f"⟨{offset}, {size}⟩" for offset, size in abi["args"])
            fields = [
                launch["elf_flags"],
                abi["wavefront_size"],
                abi["descriptor_pc"],
                abi["entry_offset"],
                abi["entry_pc"],
                abi["code_bytes"],
                abi["kernarg_bytes"],
            ]
            values = ", ".join(str(n) for n in fields)
            name = f"launch_{i}"
            names.append(name)
            other = "gfx942" if target == "gfx950" else "gfx950"
            declarations.extend(
                [
                    f"def d{i} : Descriptor := ⟨{values}, [{args}]⟩",
                    f"theorem {name} : ExpectedLaunch .{target} d{i} := check_sound .{target} d{i} (by decide)",
                    f"example : check .{other} d{i} = false := by decide",
                    f"example : check .{target} {{d{i} with wave := 32}} = false := by decide",
                    f"example : check .{target} {{d{i} with entryPC := 0}} = false := by decide",
                    f"example : check .{target} {{d{i} with kernargBytes := 0}} = false := by decide",
                    f"example : check .{target} {{d{i} with args := [⟨0, 8⟩, ⟨4, 8⟩]}} = false := by decide",
                    f"#print axioms {name}",
                ]
            )
        check = Path(temp) / "LaunchAudit.lean"
        check.write_text("\n".join(declarations) + "\n")
        result = run(["lean", "-DwarningAsError=true", check], ROOT, env)
        audit(result, names)
        return {
            "scope": "FA2 launch ABI",
            "source": {
                key: data[key]
                for key in (
                    "repository",
                    "revision",
                    "revision_method",
                    "entry",
                    "device",
                    "target_id",
                    "utc",
                    "shape_bshd",
                    "dtype",
                    "seed",
                )
            },
            "expectations": str(spec.relative_to(ROOT)),
            "expectations_sha256": sha256(spec),
            "rejected_mutations": [
                "target",
                "wave",
                "entryPC",
                "kernargBytes",
                "overlapping args",
            ],
            "lean": version,
            "axioms": result.strip(),
            **identity,
            "launches": data["launches"],
        }


def module_name(path):
    return ".".join(Path(path).with_suffix("").parts)


def audit_module(contract, cwd):
    # Use only names in the reviewed main-repo contract. Never interpolate
    # evidence fields into the generated Lean source.
    module = module_name(contract.module)
    checks = [c for c in contract.checks.values() if not isinstance(c, Skip)]
    declarations = [f"import {module}", "import Lean", "open Lean"]
    for check in checks:
        statement_module = module_name(check.statement_module)
        declarations.extend(
            [
                "run_cmd do",
                "  let env ← getEnv",
                f"  let thm := ``{check.theorem}",
                f"  let stmt := ``{check.statement}",
                '  unless (← getConstInfo thm).isTheorem do throwError "expected theorem"',
                "  for (n, owner) in [(thm, `"
                + module
                + "), (stmt, `"
                + statement_module
                + ")] do",
                '    let some idx := env.getModuleIdxFor? n | throwError "missing declaration owner"',
                '    unless env.header.moduleNames[idx.toNat]! == owner do throwError "wrong declaration owner"',
            ]
        )
        statement = check.statement
        if contract.capture_sha256:
            statement += f' "{contract.capture_sha256}"'
        declarations.append(f"example : {statement} := @{check.theorem}")
        declarations.append(f"#print axioms {check.theorem}")
    run(["lake", "build", "+" + module], cwd)
    with tempfile.TemporaryDirectory(prefix="tensorlean-audit-", dir="/tmp") as temp:
        script = Path(temp) / "Audit.lean"
        script.write_text("\n".join(declarations) + "\n")
        result = run(["lake", "env", "lean", script], cwd)
        audit(result, [c.theorem for c in checks])
    return result


def require_verified_revision(data):
    if (
        data.get("revision_method") not in {"git-head", "pep610"}
        or data.get("verified_revision") != data["revision"]
        or data.get("source_trees") != SOURCE_TREES[data["revision"]]
    ):
        raise ValueError("production requires a verified AITER installation revision")


def match_capture(contract, record, data):
    if not data or capture_digest(data) != contract.capture_sha256:
        raise ValueError("program or launch configuration differs from contract")
    require_verified_revision(data)
    keys = (
        "repository",
        "revision",
        "entry",
        "backend",
        "symbol",
        "code_object_sha256",
    )
    expected = [tuple(row[k] for k in keys) for row in record["launches"]]
    actual = [tuple({**data, **row}[k] for k in keys) for row in data["launches"]]
    if expected != actual:
        raise ValueError("incomplete or mismatched production launches")


def audit_bindings(bindings, package, theorems):
    """Replay every registered variant, including those not chosen by this run."""
    audits = []
    for contract, _ in bindings:
        for check in contract.checks.values():
            if isinstance(check, Skip):
                continue
            if check.theorem in theorems:
                raise ValueError(f"duplicate proof binding: {check.theorem}")
            theorems.add(check.theorem)
        audits.append(
            {
                "contract": asdict(contract),
                "axioms": audit_module(contract, package),
            }
        )
    return audits[0] if len(audits) == 1 else {"variants": audits}


def verify_certificates(proofs, target, hardware, full=False, *, report=None):
    completed = set()
    blocked = set()
    reports = {} if report is None else report.setdefault("audits", {})
    packages = set()
    theorems = set()
    digest = capture_digest(hardware) if full and hardware else None
    with (DOCS / "coverage.tsv").open() as ledger:
        for row in csv.DictReader(ledger, delimiter="\t"):
            state, _, ref = row[target].partition("@")
            source = row["source"]
            production = row["kind"] in {"goal", "disproof"}
            path = DOCS / "evidence" / ref
            if state == "blocked" and production and path.suffix == ".json":
                record = json.loads(path.read_text())
                if record.get("certificate"):
                    if record.get("target") != target or source not in record.get(
                        "sources", []
                    ):
                        raise ValueError(f"invalid pending registration: {source}")
                    blocked.add(Path(record["certificate"]))
            if state != "pass":
                continue
            record = json.loads(path.read_text())
            bindings = proof_records(record, target, source)
            if production:
                cwd = proofs
                completed.update(Path(rule.module) for rule, _ in bindings)
                if full:
                    by_digest = {
                        rule.capture_sha256: (rule, item) for rule, item in bindings
                    }
                    if digest not in by_digest:
                        raise ValueError(f"{source}: unregistered dispatch {digest}")
                    match_capture(*by_digest[digest], hardware)
            else:
                module = bindings[0][0].module
                cwd = ROOT / ("lean" if (ROOT / "lean" / module).is_file() else "specs")
            reports[source] = audit_bindings(bindings, cwd, theorems)
            packages.add(cwd)
    for package in sorted(packages):
        run(["lake", "env", "leanchecker", "AMDGPU"], package)
    actual = {
        p.relative_to(proofs)
        for p in (proofs / "AMDGPU" / target).rglob("*.lean")
        if p.name in {"Goal.lean", "BugDisproof.lean"}
    }
    missing = (completed | blocked) - actual
    if missing:
        raise ValueError(f"missing AMD entries: {missing}")
    pending = (actual - completed) | blocked
    if full and not completed:
        raise ValueError(f"no registered production certificates for {target}")
    if full and pending:
        raise ValueError(f"unresolved production certificates: {pending}")
    return {
        "certificates": len(completed),
        "pending": sorted(map(str, pending)),
        "declarations": len(theorems),
        "audits": reports,
    }


def check_inventory(target, proofs, report):
    run([sys.executable, LINT / "isa.py"])
    run([sys.executable, LINT / "layout.py", "--proofs", proofs])
    inventory = json.loads(
        run([sys.executable, LINT / "coverage.py", "--proofs", proofs, "--json"])
    )
    report["baseline"] = inventory["baseline"]
    report["coverage"] = inventory["targets"][target]
    run([sys.executable, LINT / "lean.py", "--proofs", proofs])


def offline(target, full, report):
    if full:
        pending = report["coverage"]["rows"]["open"]
        if pending:
            raise ValueError(f"{target}: {pending} open rows")
        run(["lake", "-d", "lean", "build", "AMDGPUCore"])
        report["regression_tests"] = run(
            [sys.executable, "-m", "unittest", "discover", "-s", "tests/amdgpu"]
        )
    return [vector_copy(target), launch_checks(target)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", choices=MACH, required=True)
    parser.add_argument("--proofs", type=Path, default=ROOT / "proofs")
    parser.add_argument(
        "--capture-dir", type=Path, help="replay the launch ABI from a hardware run"
    )
    parser.add_argument(
        "--output", type=Path, help="new directory for the report and artifacts"
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--case", choices=["vector-copy", "fa2-launch"])
    mode.add_argument("--offline", action="store_true")
    mode.add_argument(
        "--replay-passed",
        action="store_true",
        help="audit all declared pass rows without signing off the target",
    )
    mode.add_argument("--hardware", action="store_true")
    mode.add_argument("--full", action="store_true")
    mode.add_argument("--check-capture", type=Path)
    args = parser.parse_args()
    if args.capture_dir and args.case != "fa2-launch":
        parser.error("--capture-dir requires --case fa2-launch")
    target = args.target
    proofs = args.proofs.resolve()
    if args.output:
        output = args.output.resolve()
        output.mkdir(parents=True, exist_ok=False)
    else:
        output = Path(tempfile.mkdtemp(prefix=f"tensorlean-{target}-", dir="/tmp"))
    print(f"Output: {output}", flush=True)
    report = {"target": target, "status": "failed", "signed_off": False}
    replay = args.replay_passed or args.offline or args.full
    try:
        if args.case:
            report.update(
                vector_copy(target)
                if args.case == "vector-copy"
                else launch_checks(target, args.capture_dir)
            )
        elif args.check_capture:
            report["scope"] = "capture-integrity"
            report["capture"] = check_capture(args.check_capture, target)
        else:
            if replay:
                report["scope"] = "replay-passed" if args.replay_passed else "offline"
                if args.full:
                    report["scope"] = "full"
                check_inventory(target, proofs, report)
                if not args.replay_passed:
                    report["fixture"] = offline(target, args.full, report)
                report["inputs"] = identities(ROOT, proofs, clean=args.full)
            captures = None
            if args.hardware or args.full:
                if args.hardware:
                    report["scope"] = "FA2 Delta hardware sample"
                result = capture(target, output)
                (output / "capture.json").write_text(
                    json.dumps(result, indent=2) + "\n"
                )
                report["capture"] = check_capture(output, target)
                captures = report["capture"]
                if captures.get("source_trees") != SOURCE_TREES[captures["revision"]]:
                    raise ValueError(
                        "production capture requires verified source trees"
                    )
                report["program_sha256"] = capture_digest(captures)
                if args.full:
                    require_verified_revision(captures)
                    report["hardware_abi"] = launch_checks(target, output)
            if replay:
                report.update(
                    verify_certificates(
                        proofs, target, captures, args.full, report=report
                    )
                )
                if len(report["audits"]) != report["coverage"]["rows"]["pass"]:
                    raise ValueError("audit count differs from declared pass rows")
            if args.full:
                if len(report["audits"]) != report["coverage"]["rows"]["applicable"]:
                    raise ValueError("missing audits for applicable rows")
                run(
                    [
                        sys.executable,
                        ROOT / "tools/amdgpu/replay_ptx.py",
                        "--proofs",
                        proofs,
                        "--output",
                        output / "ptx",
                    ]
                )
                report["ptx"] = json.loads((output / "ptx/report.json").read_text())
                if report["ptx"]["status"] != "passed":
                    raise ValueError("incomplete PTX replay")
            if replay and identities(ROOT, proofs, clean=args.full) != report["inputs"]:
                raise ValueError("inputs changed during verification")
        if not args.replay_passed and report.get("pending"):
            raise ValueError(f"{target}: unresolved production certificates")
        if args.offline and report["coverage"]["rows"]["open"]:
            raise ValueError(
                f"{target}: {report['coverage']['rows']['open']} open rows"
            )
        if args.offline and not report["certificates"]:
            raise ValueError(f"no registered production certificates for {target}")
        report["status"] = "passed"
        report["signed_off"] = args.full
    except (
        AssertionError,
        BadZipFile,
        OSError,
        ValueError,
        TypeError,
        RuntimeError,
        LookupError,
        ImportError,
        struct.error,
        subprocess.CalledProcessError,
    ) as error:
        report["error"] = f"{type(error).__name__}: {error}"
    finally:
        (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        print(
            json.dumps(
                {
                    k: report[k]
                    for k in ("target", "scope", "status", "signed_off", "error")
                    if k in report
                },
                ensure_ascii=False,
            )
        )
    return int(report["status"] == "failed")


if __name__ == "__main__":
    sys.exit(main())
