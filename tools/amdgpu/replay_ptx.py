"""Replay the original PTX libraries and every proof module, reusing Lake's cache."""

import argparse
import csv
import json
import os
import subprocess
import sys
import tempfile
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts/lint"))
from baseline import identities

TRUSTED = {"propext", "Quot.sound", "Classical.choice"}


def read_exports(path):
    exports = defaultdict(list)
    with path.open() as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            entry = Path(row["source"]).relative_to("proofs")
            exports[entry].append(row["declaration"])
    return exports


def audit_entry(entry, names, output, step, proofs):
    # Use a fresh environment per entry so a second import cannot supply a
    # declaration that the first entry ceased to export.
    module = ".".join(entry.with_suffix("").parts)
    script = output / f"{module}.lean"
    identifiers = ", ".join("``" + name for name in names)
    script.write_text(
        f"import {module}\n"
        "import Lean\n"
        "open Lean\n"
        "set_option pp.fullNames true\n"
        "set_option pp.universes true\n"
        "set_option pp.proofs true\n"
        "run_cmd Lean.Elab.Command.liftTermElabM do\n"
        f"  for n in #[{identifiers}] do\n"
        "    let ci ← getConstInfo n\n"
        "    let ty ← Lean.Meta.ppExpr ci.type\n"
        "    let axioms ← collectAxioms n\n"
        '    let record := Json.mkObj [("name", toJson n.toString), ("type", toJson ty.pretty),\n'
        '      ("axioms", toJson (axioms.map (·.toString)))]\n'
        '    IO.println ("PTX_EXPORT " ++ record.compress)\n'
    )
    log = step(module, ["lake", "env", "lean", script], proofs)
    records = [
        json.loads(line.removeprefix("PTX_EXPORT "))
        for line in log.read_text().splitlines()
        if line.startswith("PTX_EXPORT ")
    ]
    if len(records) != len(names):
        raise RuntimeError(f"missing PTX declaration reports in {log}")

    def clean(s):
        return s.replace("«", "").replace("»", "")

    with (output / "declarations.jsonl").open("a") as stream:
        for name, record in zip(names, records):
            if clean(record["name"]) != clean(name) or not record["type"]:
                raise RuntimeError(f"wrong declaration in {log}: {name}")
            record.update(source=f"proofs/{entry}", declaration=name)
            print(json.dumps(record, ensure_ascii=False), file=stream)
            extra = set(record["axioms"]) - TRUSTED
            if extra:
                raise RuntimeError(f"{name} has unexpected axioms: {sorted(extra)}")


def replay(proofs, output):
    if (proofs.parent / "lean").resolve() != (ROOT / "lean").resolve():
        raise ValueError(
            "use a local checkout with the proof fork at <TensorLean>/proofs"
        )
    progress = output / "progress.jsonl"
    if output.exists() and any(output.iterdir()):
        raise ValueError(f"choose an empty output directory, {output} is not empty")
    output.mkdir(parents=True, exist_ok=True)
    print(f"Progress: {progress}", flush=True)
    env = dict(os.environ, MATHLIB_NO_CACHE_ON_UPDATE="1")

    def step(name, command, cwd=ROOT):
        log = output / f"{name}.log"
        print(name, flush=True)
        with log.open("w") as stream:
            result = subprocess.run(
                command,
                cwd=cwd,
                env=env,
                stdout=stream,
                stderr=subprocess.STDOUT,
                check=False,
            )
        with progress.open("a") as stream:
            record = {
                "utc": datetime.now(timezone.utc).isoformat(),
                "step": name,
                "command": command,
                "cwd": str(cwd),
                "exit_code": result.returncode,
            }
            print(json.dumps(record, default=str), file=stream)
        if result.returncode:
            raise RuntimeError(f"{name} failed with {result.returncode}, see {log}")
        return log

    inventory = step(
        "inventory",
        [
            sys.executable,
            ROOT / "scripts/lint/coverage.py",
            "--proofs",
            proofs,
            "--list-exports",
        ],
    )
    exports = read_exports(inventory)
    baseline = identities(ROOT, proofs)
    (output / "inputs.json").write_text(json.dumps(baseline, indent=2) + "\n")
    step("lean", ["lake", "-d", "lean", "build"])
    step("specs", ["lake", "-d", "specs", "build"])
    step("static", [sys.executable, "tools/verify.py"], proofs)
    files = sorted(
        file.relative_to(proofs)
        for library in ("FA2", "FA3", "FA4", "DeepGEMM", "Lowered")
        for file in (proofs / library).rglob("*.lean")
    )
    entries = [p for p in files if p.name in {"BugDisproof.lean", "Goal.lean"}]
    if len(entries) != 202 or len(files) != 6349 or set(exports) != set(entries):
        raise ValueError("unexpected PTX entry or module count")
    # The pinned Lake globs include non-existent root modules. Use explicit names.
    for start in range(0, len(files), 64):
        modules = [
            "+" + ".".join(p.with_suffix("").parts) for p in files[start : start + 64]
        ]
        step(f"modules-{start:04d}", ["lake", "build", *modules], proofs)
    step("entries", [sys.executable, "tools/verify.py", "--build"], proofs)
    for entry in entries:
        audit_entry(entry, exports[entry], output, step, proofs)
    if baseline != identities(ROOT, proofs):
        raise RuntimeError("checkout changed during replay")
    summary = {
        **baseline,
        "modules": len(files),
        "entries": len(entries),
        "exports": sum(map(len, exports.values())),
        "status": "passed",
    }
    (output / "report.json").write_text(json.dumps(summary, indent=2) + "\n")
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proofs", type=Path, default=ROOT / "proofs")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    directory = args.output or Path(
        tempfile.mkdtemp(prefix="tensorlean-ptx-", dir="/tmp")
    )
    print(json.dumps(replay(args.proofs.resolve(), directory.resolve())))
