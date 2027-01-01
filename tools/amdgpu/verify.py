"""Run a local proof fixture, the AMD offline gate, or a real AITER capture."""

import argparse
import ast
import csv
import functools
import hashlib
import json
import os
import re
import shutil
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
    check_elf,
    embedded_metadata,
    inspect_kernel,
    kernel_symbols,
    python_tree,
    revision_method,
    sha256,
)

ROOT = Path(__file__).resolve().parents[2]
LINT = ROOT / "scripts/lint"
sys.path.insert(0, str(LINT))
from baseline import identities
from contracts import (
    LAUNCH_FIELDS,
    Skip,
    capture_digest,
    check_config,
    check_launches,
    check_program,
    proof_records,
)
from isa import InstructionIndex

from lean import code_only, imported_modules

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


def run(command, cwd=ROOT, env=None, *, stderr=subprocess.STDOUT):
    result = subprocess.run(
        command,
        cwd=cwd,
        env=env,
        text=True,
        check=False,
        stdout=subprocess.PIPE,
        stderr=stderr,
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
    data["launch_configs"] = {}
    for row in data["launches"]:
        digest = row["code_object_sha256"]
        if not re.fullmatch("[a-f0-9]{64}", digest):
            raise ValueError("invalid code object digest")
        folder = directory / digest
        row["abi"] = inspect_kernel(folder, row, target, isa)
        for filename in ("kernel.amdgcn", "kernel.ttir"):
            if not (folder / filename).stat().st_size:
                raise ValueError(f"empty {filename}")
        if row["symbol"] == "_bwd_preprocess":
            data["launch_configs"][row["symbol"]] = launch_config(folder)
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


# A source location of MLIR as Triton prints it. Each form stays within one line.
LOCATION = (
    r'loc\((?:unknown|#loc\d*|"[^"\n]*":\d+:\d+|"[^"\n]*"\(#loc\d*\)'
    r"|callsite\(#loc\d* at #loc\d*\))\)"
)


def plain_ttir(folder):
    """The Triton module of a kernel without its lines of comment and its source locations.

    Everything else stays, also a comment behind an operation, so that no operation can hide from the digest.
    """
    path = folder / "kernel.ttir"
    if not path.is_file():
        raise ValueError(f"{folder}: no kernel.ttir to read PRE_BLOCK from")
    text = path.read_text()
    if "\\" in text:
        raise ValueError(f"{path}: escapes are not supported")
    lines = []
    for line in text.split("\n"):
        if re.fullmatch(rf"#loc\d* = {LOCATION}|\s*//.*|\s*", line):
            continue
        # A string is matched first and kept, so nothing inside it counts as a location.
        lines.append(
            re.sub(rf'("[^"]*")| {LOCATION}', lambda m: m.group(1) or "", line)
        )
    return "\n".join(lines)


def launch_config(folder):
    """PRE_BLOCK, waves_per_eu, num_stages and num_warps that `_bwd_preprocess` was compiled with, and a digest.

    The launch file has all but PRE_BLOCK, which is the length of the row range `offs_m` in the source. The digest
    is that of `plain_ttir`. The contract compares it, so the range is the one that the reviewed module uses.
    """
    settings = json.loads((folder / "kernel.json").read_text())
    names = ("num_ctas", "waves_per_eu", "num_stages", "num_warps")
    unusual = [name for name in names if type(settings[name]) is not int]
    if unusual:
        raise ValueError(f"{folder}: {unusual} must be integers")
    if settings["num_ctas"] != 1:
        raise ValueError(f"{folder}: num_ctas is {settings['num_ctas']}, expected 1")
    module = plain_ttir(folder)
    blocks = re.findall(
        r"%offs_m\w* = tt\.make_range \{end = (\d+) : i32, start = 0 : i32\}", module
    )
    if len(blocks) != 1:
        raise ValueError(f"{folder}: expected one row range in kernel.ttir")
    config = (int(blocks[0]), *(settings[name] for name in names[1:]))
    return config, hashlib.sha256(module.encode()).hexdigest()


def check_locations(ttir, symbol, read):
    """Compare the source locations in a kernel's TTIR with the source `read` returns.

    The kernel must be the function defined at its location, and each named value must
    lie in a function that uses the name. Returns how many named values were compared.
    """
    places = {
        key: (path, int(line))
        for key, path, line in re.findall(
            r'^(#loc\d*) = loc\("([^"]+)":(\d+):\d+\)$', ttir, re.MULTILINE
        )
    }
    functions = {}

    def around(path, line):
        if path not in functions:
            functions[path] = [
                node
                for node in ast.walk(ast.parse(read(path)))
                if isinstance(node, ast.FunctionDef)
            ]
        return [f for f in functions[path] if f.lineno <= line <= f.end_lineno]

    path, line = places["#loc"]
    if [f.name for f in around(path, line) if f.lineno == line] != [symbol]:
        raise ValueError(f"{symbol} is not defined at {Path(path).name}:{line}")
    named = re.findall(r'^#loc\d+ = loc\("([^"]+)"\((#loc\d*)\)\)$', ttir, re.MULTILINE)
    compared = 0
    for name, key in named:
        if key not in places or "aiter/ops/" not in places[key][0]:
            continue
        path, line = places[key]
        used = {
            getattr(node, "id", getattr(node, "arg", None))
            for function in around(path, line)
            for node in ast.walk(function)
        }
        if name not in used:
            raise ValueError(f"{name} does not occur around {Path(path).name}:{line}")
        compared += 1
    if not compared:
        raise ValueError(f"no named source locations for {symbol}")
    return compared


def check_source(directory, data, source):
    """Check the archived AITER source against the revision and against the TTIR.

    `source` is a checkout or an unpacked archive. Without its git repository, the
    revision rests on the pinned blob identifiers in SOURCE_TREES.
    """
    folder = SOURCES[data["revision"]][0]
    kernels = source / "aiter/ops/triton/_triton_kernels" / folder
    found = {name: sha256(kernels / name) for name in data["source_sha256"]}
    if found != data["source_sha256"]:
        raise ValueError("archived source differs from the captured source")
    trees = {
        "attention": python_tree(kernels),
        "utils": python_tree(source / "aiter/ops/triton/utils"),
    }
    if trees != SOURCE_TREES[data["revision"]]:
        raise ValueError("archived source trees differ from the revision")
    method = "pinned blob identifiers"
    if (source / ".git").exists():
        method = revision_method(source / "aiter", data["revision"])

    def read(path):
        # The capture ran in another directory, so only the path in the package counts.
        return (source / path[path.index("aiter/ops/") :]).read_text()

    compared = {
        row["symbol"]: check_locations(
            (directory / row["code_object_sha256"] / "kernel.ttir").read_text(),
            row["symbol"],
            read,
        )
        for row in data["launches"]
    }
    return {
        "source_sha256": found,
        "source_trees": trees,
        "revision": method,
        "named_locations": compared,
    }


def launch_descriptor(directory, launch):
    """The 64-byte kernel descriptor of a launch as one little-endian number."""
    binary = (directory / launch["code_object_sha256"] / "kernel.hsaco").read_bytes()
    _, (_, descriptor) = kernel_symbols(binary, launch["symbol"])
    return int.from_bytes(descriptor, "little")


# Name and lowest bit in the descriptor of each mode the semantics fix.
DESCRIPTOR_MODES = [
    ("TG_SPLIT", 352 + 16),
    ("FLOAT_ROUND_MODE_32", 384 + 12),
    ("FLOAT_ROUND_MODE_16_64", 384 + 14),
    ("FLOAT_DENORM_MODE_32", 384 + 16),
    ("FLOAT_DENORM_MODE_16_64", 384 + 18),
    ("ENABLE_DX10_CLAMP", 384 + 21),
    ("ENABLE_IEEE_MODE", 384 + 23),
    ("FP16_OVFL", 384 + 26),
]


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
            descriptor = launch_descriptor(directory, launch)
            args = ", ".join(f"⟨{offset}, {size}⟩" for offset, size in abi["args"])
            fields = [
                launch["elf_flags"],
                abi["wavefront_size"],
                abi["descriptor_pc"],
                abi["entry_offset"],
                abi["entry_pc"],
                abi["code_bytes"],
                abi["kernarg_bytes"],
                descriptor,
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
            # Flipping the lowest bit of a mode field gives a value that is not covered, and
            # clearing the VGPR count leaves ACCUM_OFFSET past the allocation.
            wrong = {field: descriptor ^ 1 << low for field, low in DESCRIPTOR_MODES}
            wrong["VGPR count"] = descriptor & ~(63 << 384)
            declarations.extend(
                f"example : check .{target} {{d{i} with bits := {bits}}} = false := by decide -- {field}"
                for field, bits in wrong.items()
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
                "VGPR count",
                *[field for field, _ in DESCRIPTOR_MODES],
            ],
            "lean": version,
            "axioms": result.strip(),
            **identity,
            "launches": data["launches"],
        }


def module_name(path):
    return ".".join(Path(path).with_suffix("").parts)


def local_modules(entry, packages):
    """Map every repository module that the entry imports to its only owner."""
    owners = {}
    pending = [entry]
    while pending:
        module = pending.pop()
        if module in owners:
            continue
        path = Path(*module.split(".")).with_suffix(".lean")
        found = [package for package in packages if (package / path).is_file()]
        if len(found) > 1:
            raise ValueError(
                f"module {module} is defined by several packages: {list(map(str, found))}"
            )
        if not found:
            root = module.split(".")[0]
            if module == entry or any(
                (package / root).is_dir() or (package / f"{root}.lean").is_file()
                for package in packages
            ):
                raise ValueError(f"missing module {module}")
            continue
        owners[module] = found[0]
        pending.extend(imported_modules(code_only((found[0] / path).read_text())))
    return owners


def compiled(package):
    return package / ".lake/build/lib/lean"


REBUILT = set()


def remove_builds(owners):
    """Force one rebuild from source per run, since Lake trusts its own records."""
    for module, package in owners.items() - REBUILT:
        output = compiled(package) / Path(*module.split("."))
        for file in output.parent.glob(output.name + ".*"):
            file.unlink()
    REBUILT.update(owners.items())


@functools.cache
def lean_path(cwd):
    """The module search path of a package, which stays the same during a run."""
    return run(["lake", "env", "printenv", "LEAN_PATH"], cwd).strip().split(":")


def link_or_copy(source, target):
    """Avoid copying large files. No build runs while the audit folder exists."""
    try:
        os.link(source, target)
    except OSError:
        shutil.copyfile(source, target)


def collect_modules(owners, temp, packages, cwd):
    """Collect the compiled modules under one search path entry.

    Lean resolves a module in the first entry that contains its root directory,
    so AMDGPU modules of three packages need a common directory. Only the given
    modules are included, as hard links because leanchecker resolves symbolic
    ones. Any other repository module fails to import.
    """
    for module, package in owners.items():
        path = Path(*module.split("."))
        source = compiled(package) / path
        if not source.with_name(source.name + ".olean").is_file():
            raise ValueError(f"missing compiled module {module} in {package}")
        target = temp / path
        target.parent.mkdir(parents=True, exist_ok=True)
        for file in source.parent.glob(source.name + ".*"):
            link_or_copy(file, target.parent / file.name)
    local = {compiled(package).resolve() for package in packages}
    search = lean_path(cwd)
    dependencies = [entry for entry in search if Path(entry).resolve() not in local]
    return ":".join([str(temp), *dependencies])


# Runs outside the certificate's environment, so its syntax and initializers
# stay inactive. Without extensions collectAxioms walks every proof term.
AUDIT = """import Lean
open Lean

/-- A number written as hexadecimal digits, because JSON numbers are read digit by digit. -/
def hexNumber (digits : String) : Except String Nat :=
  digits.foldl (init := .ok 0) fun value digit => do
    let some next := "0123456789abcdef".toList.idxOf? digit | throw "invalid file content"
    return (← value) <<< 4 ||| next

def programValue (values : Json) (name : Name) (type : Expr) : Except String Expr := do
  if type == mkConst ``String then
    return toExpr (← values.getObjValAs? String "capture_sha256")
  let key := name.toString
  if type == toTypeExpr Nat then return toExpr (← values.getObjValAs? Nat key)
  if type == toTypeExpr (List Nat) then return toExpr (← values.getObjValAs? (List Nat) key)
  if type == toTypeExpr (List (Nat × Nat)) then
    return toExpr (← values.getObjValAs? (List (Nat × Nat)) key)
  if type == mkConst `AMDGPU.Frontend.File then
    let file ← values.getObjVal? key
    let bits ← hexNumber (← file.getObjValAs? String "bits")
    return mkApp2 (mkConst `AMDGPU.Frontend.File.mk)
      (mkRawNatLit (← file.getObjValAs? Nat "size")) (mkRawNatLit bits)
  if type == mkConst `AMDGPU.Target then
    return mkConst (`AMDGPU.Target ++ (← values.getObjValAs? Name key))
  throw s!"unsupported type {type}"

def auditCheck (env : Environment) (values : Json) (module : Name) (check : Json) : IO Unit := do
  let get (key : String) := IO.ofExcept (check.getObjValAs? Name key)
  let thm ← get "theorem"
  let stmt ← get "statement"
  for (name, owner) in [(thm, module), (stmt, ← get "module")] do
    let some index := env.getModuleIdxFor? name | throw <| .userError s!"unknown constant {name}"
    unless env.header.moduleNames[index.toNat]! == owner do
      throw <| .userError s!"wrong declaration owner for {name}"
  let some (.thmInfo proof) := env.find? thm | throw <| .userError s!"expected theorem {thm}"
  let some (.defnInfo definition) := env.find? stmt
    | throw <| .userError s!"expected definition {stmt}"
  unless proof.levelParams.isEmpty && definition.levelParams.isEmpty do
    throw <| .userError s!"unexpected universe parameters of {thm} or {stmt}"
  let mut type := definition.type
  let mut body := definition.value
  let mut parameters : Array (Name × Expr) := #[]
  while type.isForall do
    let name := type.bindingName!
    match programValue values name type.bindingDomain! with
    | .ok value => parameters := parameters.push (name, value)
    | .error message =>
      throw <| .userError s!"cannot bind parameter {name} of {stmt} to the captured program: {message}"
    -- A statement that names the captured program and then ignores it proves nothing about it.
    if let .lam _ _ inner _ := body then
      unless inner.hasLooseBVar 0 do
        throw <| .userError s!"{stmt} does not use its parameter {name}"
      body := inner
    else throw <| .userError s!"{stmt} hides its parameter {name}"
    type := type.bindingBody!
  unless type == mkSort .zero do throw <| .userError s!"{stmt} is not a proposition"
  let actual := proof.type.getAppArgs
  if proof.type.isAppOf stmt && actual.size == parameters.size then
    for (name, value) in parameters, argument in actual do
      unless Kernel.isDefEqGuarded env {} argument value do
        throw <| .userError s!"type mismatch: {name} in {thm} differs from the captured program"
  let expected := mkAppN (mkConst stmt) (parameters.map (·.2))
  let declaration := Declaration.thmDecl {
    name := `registeredStatement, levelParams := [], type := expected, value := mkConst thm }
  if let .error _ := env.addDeclCore 0 0 declaration none then
    throw <| .userError s!"type mismatch: {thm} does not prove the registered {stmt}"
  let core : CoreM (Array Name) := collectAxioms thm
  let (axioms, _) ← core.toIO { fileName := "", fileMap := default } { env }
  IO.println <| (Json.mkObj [("theorem", toJson thm), ("axioms", toJson axioms),
    ("parameters", toJson (parameters.map (·.1)))]).compress

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let request ← IO.ofExcept <| Json.parse (← IO.FS.readFile args.head!)
  let module ← IO.ofExcept <| request.getObjValAs? Name "module"
  let values ← IO.ofExcept <| request.getObjVal? "values"
  let checks ← IO.ofExcept <| request.getObjValAs? (Array Json) "checks"
  let env ← importModules #[{ module }] {}
  for check in checks do auditCheck env values module check
"""


def check_axioms(output, theorems):
    records = [json.loads(line) for line in output.splitlines()]
    if [record["theorem"] for record in records] != theorems:
        raise ValueError("incomplete axiom report")
    for record in records:
        unexpected = set(record["axioms"]) - TRUSTED
        if unexpected:
            raise ValueError(
                f"{record['theorem']} has unexpected axioms: {sorted(unexpected)}"
            )
    return records


def audit_module(contract, cwd, values=None):
    """Check the registered statements against the compiled certificate.

    Only names in the reviewed main-repo contract select declarations. The
    values were read from the captured code object, or are the contract digest.
    """
    module = module_name(contract.module)
    packages = list(dict.fromkeys((ROOT / "lean", ROOT / "specs", cwd)))
    owners = local_modules(module, packages)
    checks = [c for c in contract.checks.values() if not isinstance(c, Skip)]
    if values is None:
        values = (
            {"capture_sha256": contract.capture_sha256}
            if contract.capture_sha256
            else {}
        )
    request = {
        "module": module,
        "values": values,
        "checks": [
            {
                "theorem": check.theorem,
                "statement": check.statement,
                "module": module_name(check.statement_module),
            }
            for check in checks
        ],
    }
    remove_builds(owners)
    run(["lake", "build", "+" + module], cwd)
    with tempfile.TemporaryDirectory(prefix="tensorlean-audit-", dir="/tmp") as name:
        temp = Path(name)
        search = collect_modules(owners, temp / "modules", packages, cwd)
        (temp / "Audit.lean").write_text(AUDIT)
        (temp / "request.json").write_text(json.dumps(request))
        output = run(
            ["lean", "--run", temp / "Audit.lean", temp / "request.json"],
            cwd,
            dict(os.environ, LEAN_PATH=search),
        )
    records = check_axioms(output, [check.theorem for check in checks])
    if contract.capture_sha256:
        bound = [set(record["parameters"]) for record in records]
        # The domain of a split declaration does not mention the program.
        about_domain = {
            check.theorem
            for name, check in contract.checks.items()
            if name.endswith("/domain")
        }
        for check, names in zip(checks, bound, strict=True):
            if check.theorem in about_domain:
                continue
            if "capture_sha256" in values:
                valid = bool(names)
            else:
                valid = {"words", "descriptor"} <= names or "file" in names
            if not valid:
                raise ValueError(
                    f"{check.statement} does not bind the captured program"
                )
            if contract.places and "places" not in names:
                raise ValueError(
                    f"{check.statement} does not name the variants and configs"
                )
    return records, owners


def replay_modules(owners, cwd):
    """Recheck the needed core, spec and certificate modules with the kernel."""
    packages = list(dict.fromkeys((ROOT / "lean", ROOT / "specs", cwd)))
    with tempfile.TemporaryDirectory(prefix="tensorlean-replay-", dir="/tmp") as temp:
        search = collect_modules(owners, Path(temp), packages, cwd)
        command = ["env", f"LEAN_PATH={search}", "leanchecker", "-v", *sorted(owners)]
        output = run(["lake", "env", *command], cwd)
    checked = set(re.findall(r"^replaying (\S+)$", output, re.MULTILINE))
    if checked != owners.keys():
        raise ValueError(f"modules not replayed: {sorted(owners.keys() - checked)}")
    return sorted(checked)


def file_bytes(binary, address, size):
    """Read a loaded range through the program headers, as the loader does."""
    table = struct.unpack_from("<Q", binary, 32)[0]
    stride, count = struct.unpack_from("<HH", binary, 54)
    if stride != 56:
        raise ValueError("invalid ELF program headers")
    for index in range(count):
        kind, _, offset, base, _, length = struct.unpack_from(
            "<IIQQQQ", binary, table + index * stride
        )
        if kind == 1 and base <= address and address + size <= base + length:
            start = offset + address - base
            return binary[start : start + size]
    raise ValueError(f"no loaded segment contains {address:#x}")


def executable_code(binary, pc):
    """Return .text, which must be the only code and start at the kernel."""
    table = struct.unpack_from("<Q", binary, 40)[0]
    stride, count = struct.unpack_from("<HH", binary, 58)
    sections = list(
        struct.iter_unpack("<IIQQQQIIQQ", binary[table : table + stride * count])
    )
    if any(section[1] in {4, 9} for section in sections):  # SHT_RELA, SHT_REL
        raise ValueError("relocations could change the captured program")
    code = [section for section in sections if section[2] & 4]
    if len(code) != 1 or code[0][3] != pc or not code[0][5] or code[0][5] % 4:
        raise ValueError("expected one code section that starts at the kernel")
    offset, size = code[0][4:6]
    return binary[offset : offset + size]


def read_program(folder, symbol, target):
    """Read what a launch executes from the HSACO and its Triton launch file.

    AITER's assembly has no launch file and function symbols without a size. Its
    metadata fixes the workgroup, and its host code asks for no dynamic LDS.

    `uses.json` lists the (variant, config) pairs of BwdPreprocessSelect.lean that
    compile to this object. It becomes the value `places` of the statements.
    """
    binary = (folder / "kernel.hsaco").read_bytes()
    check_elf(binary, target)
    launch_file = folder / "kernel.json"
    assembly = not launch_file.exists()
    (pc, _), (descriptor_pc, descriptor) = kernel_symbols(
        binary, symbol, unsized=assembly
    )
    code = executable_code(binary, pc)
    if (
        file_bytes(binary, pc, len(code)) != code
        or file_bytes(binary, descriptor_pc, 64) != descriptor
    ):
        raise ValueError("ELF sections and loaded segments differ")
    entry_offset = struct.unpack_from("<q", descriptor, 16)[0]
    if descriptor_pc + entry_offset != pc:
        raise ValueError("descriptor entry point mismatch")
    note = embedded_metadata(binary)

    def field(name):
        found = re.findall(
            rf"^\s*(?:- )?{re.escape(name)}:\s+(\S+)\s*$", note, re.MULTILINE
        )
        if len(found) != 1:
            raise ValueError(f"expected one {name} in the AMDHSA metadata")
        return found[0]

    arguments = re.findall(
        r"\.offset:\s+(\d+)\s+\.size:\s+(\d+)\s+\.value_kind:\s+(\S+)", note
    )
    if len(arguments) != note.count(".value_kind:"):
        raise ValueError("incomplete kernarg metadata")
    workgroup = int(field(".max_flat_workgroup_size"))
    group_bytes = int(field(".group_segment_fixed_size"))
    if assembly:
        config = {"num_warps": workgroup // 64, "shared": group_bytes}
    else:
        config = json.loads(launch_file.read_text())
    program = {
        "symbol": symbol,
        "target": target,
        "text_sha256": hashlib.sha256(code).hexdigest(),
        "descriptor": list(struct.unpack("<16I", descriptor)),
        "kernargs": [[int(offset), int(size)] for offset, size, _ in arguments],
        "kernarg_kinds": [kind for _, _, kind in arguments],
        "kernarg_bytes": int(field(".kernarg_segment_size")),
        "group_bytes": group_bytes,
        "private_bytes": int(field(".private_segment_fixed_size")),
        "wavefront_size": int(field(".wavefront_size")),
        "num_warps": config["num_warps"],
        "shared": config["shared"],
    }
    uses = folder / "uses.json"
    if uses.exists():
        program["places"] = json.loads(uses.read_text())
    if (
        field(".symbol") != symbol + ".kd"
        # The assembly leaves this entry out. The ELF flags name its target.
        or (not assembly or "amdhsa.target:" in note)
        and field("amdhsa.target") != "amdgcn-amd-amdhsa--" + target
        or program["wavefront_size"] != 64
        or program["num_warps"] * 64 != workgroup
        or program["descriptor"][:2] != [group_bytes, program["private_bytes"]]
        # The assembly sets no KERNARG_SIZE. Only the metadata gives it.
        or program["descriptor"][2] != (0 if assembly else program["kernarg_bytes"])
    ):
        raise ValueError(f"inconsistent launch metadata for {symbol}")
    return program, list(struct.unpack(f"<{len(code) // 4}I", code))


def program_digest(program):
    """Identify a program by content. Whole code objects differ between builds."""
    text = json.dumps(program, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def bound_program(contract, record, proofs):
    """Match the captured code object to the contract and return its values.

    The evidence describes the program for the reader. The contract digest, which
    belongs to the main repo, decides whether that program is the reviewed one.
    """
    expected = record["program"]
    folder = proofs / Path(contract.module).parent
    target = Path(contract.module).parts[1]
    program, words = read_program(folder, expected["symbol"], target)
    binary = (folder / "kernel.hsaco").read_bytes()
    code_object = hashlib.sha256(binary).hexdigest()
    launched = [
        row["code_object_sha256"]
        for row in record["launches"]
        if row["symbol"] == program["symbol"]
    ]
    if launched != [code_object]:
        raise ValueError("kernel.hsaco is not the code object recorded in the evidence")
    changed = [
        key
        for key in sorted(program.keys() | expected.keys())
        if program.get(key) != expected.get(key)
    ]
    if changed:
        raise ValueError(f"captured program differs from the evidence: {changed}")
    if program_digest(program) != contract.capture_sha256:
        raise ValueError("captured program differs from the contract")
    check_program(contract, program, code_object)
    if contract.configs is not None:
        check_config(contract, *launch_config(folder))
    if contract.archive is not None:
        check_archive(contract, record, folder, target)
    # `File` in the Lean front end: the size and the bytes as one little-endian number.
    file = {"size": len(binary), "bits": binary[::-1].hex()}
    return {**program, "words": words, "file": file}


def check_archive(contract, record, folder, target):
    """Compare the archived capture with the contract, the evidence and the files of the certificate."""
    check_launches(contract, record)
    with tempfile.TemporaryDirectory(prefix="tensorlean-archive-", dir="/tmp") as name:
        directory = Path(name)
        if sha256(ROOT / contract.archive) != contract.archive_sha256:
            raise ValueError("archived capture differs from the contract")
        with ZipFile(ROOT / contract.archive) as archive:
            archive.extractall(directory)
        data = check_capture(directory, target)
        require_verified_revision(data)
        launches = tuple(
            tuple(
                {
                    **data,
                    **row,
                    "dispatch_log": f"{contract.archive} capture.json launches[{index}]",
                }[field]
                for field in LAUNCH_FIELDS
            )
            for index, row in enumerate(data["launches"])
        )
        if launches != contract.launches:
            raise ValueError("archived launches differ from the contract")
        check_config(contract, *data["launch_configs"][record["program"]["symbol"]])
        for file in ("kernel.hsaco", "kernel.json", "kernel.ttir"):
            archived = directory / contract.code_object_sha256 / file
            if (folder / file).read_bytes() != archived.read_bytes():
                raise ValueError(f"{file} differs from the archived capture")


def require_verified_revision(data):
    if (
        data.get("revision_method") not in {"git-head", "pep610"}
        or data.get("verified_revision") != data["revision"]
        or data.get("source_trees") != SOURCE_TREES[data["revision"]]
    ):
        raise ValueError("production requires a verified AITER installation revision")


def match_capture(contract, record, data):
    keys = ["repository", "revision", "entry", "backend", "symbol"]
    # A content-bound program has already been compared by select_dispatch.
    if "program" not in record:
        if not data or capture_digest(data) != contract.capture_sha256:
            raise ValueError("program or launch configuration differs from contract")
        keys.append("code_object_sha256")
    elif contract.configs is not None:
        check_config(contract, *data["launch_configs"][record["program"]["symbol"]])
    require_verified_revision(data)
    expected = [tuple(row[k] for k in keys) for row in record["launches"]]
    actual = [tuple({**data, **row}[k] for k in keys) for row in data["launches"]]
    if expected != actual:
        raise ValueError("incomplete or mismatched production launches")


def select_dispatch(bindings, source, data, programs):
    """Return the bindings of this run and reject any unregistered program.

    A run does not show which variants and configs compile to a program. `bound_program` compares those.
    """
    registered = {}
    for rule, item in bindings:
        digest = rule.capture_sha256
        if "program" in item:
            digest = program_digest({**item["program"], "places": None})
        registered.setdefault(digest, []).append((rule, item))
    symbols = {item["program"]["symbol"] for _, item in bindings if "program" in item}
    launched = {
        program_digest({**p, "places": None})
        for p in programs
        if p["symbol"] in symbols
    }
    if not symbols:
        launched = {capture_digest(data)} if data else set()
    if not launched or not launched <= registered.keys():
        raise ValueError(f"{source}: unregistered dispatch {sorted(launched)}")
    return [
        item
        for digest in registered
        if digest in launched
        for item in registered[digest]
    ]


def audit_bindings(bindings, package, theorems, modules):
    """Replay every registered variant, including those not chosen by this run."""
    audits = []
    for contract, record in bindings:
        for check in contract.checks.values():
            if isinstance(check, Skip):
                continue
            if check.theorem in theorems:
                raise ValueError(f"duplicate proof binding: {check.theorem}")
            theorems.add(check.theorem)
        audit = {"contract": asdict(contract)}
        values = None
        if "program" in record:
            values = bound_program(contract, record, package)
            audit["program"] = record["program"]
            audit["launches"] = record["launches"]
        audit["axioms"], owners = audit_module(contract, package, values)
        modules.update(owners)
        audits.append(audit)
    return audits[0] if len(audits) == 1 else {"variants": audits}


def verify_certificates(
    proofs, target, hardware, full=False, *, programs=(), report=None
):
    completed = set()
    blocked = set()
    reports = {} if report is None else report.setdefault("audits", {})
    packages = {}
    theorems = set()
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
            if state not in {"pass", "review", "approved"}:
                continue
            record = json.loads(path.read_text())
            bindings = proof_records(record, target, source)
            if production:
                cwd = proofs
                if (proofs.parent / "lean").resolve() != (ROOT / "lean").resolve():
                    raise ValueError(
                        "production certificates need the proof fork at <TensorLean>/proofs"
                    )
                completed.update(Path(rule.module) for rule, _ in bindings)
                if full:
                    for item in select_dispatch(bindings, source, hardware, programs):
                        match_capture(*item, hardware)
            else:
                module = bindings[0][0].module
                cwd = ROOT / ("lean" if (ROOT / "lean" / module).is_file() else "specs")
            modules = packages.setdefault(cwd, {})
            reports[source] = audit_bindings(bindings, cwd, theorems, modules)
    replayed = {
        str(package): replay_modules(modules, package)
        for package, modules in sorted(packages.items())
    }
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
        "kernel_replay": replayed,
    }


def check_inventory(target, proofs, report):
    run([sys.executable, LINT / "isa.py"])
    run([sys.executable, LINT / "layout.py", "--proofs", proofs])
    inventory = json.loads(
        # Warnings go to the terminal, so that only the inventory is parsed.
        run(
            [sys.executable, LINT / "coverage.py", "--proofs", proofs, "--json"],
            stderr=None,
        )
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
    parser.add_argument(
        "--source",
        type=Path,
        help="AITER checkout or archive to compare with --check-capture",
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--case", choices=["vector-copy", "fa2-launch"])
    mode.add_argument("--offline", action="store_true")
    mode.add_argument(
        "--replay-passed",
        action="store_true",
        help="audit all declared pass, review and approved rows without signing off the target",
    )
    mode.add_argument("--hardware", action="store_true")
    mode.add_argument("--full", action="store_true")
    mode.add_argument("--check-capture", type=Path)
    args = parser.parse_args()
    if args.capture_dir and args.case != "fa2-launch":
        parser.error("--capture-dir requires --case fa2-launch")
    if args.source and not args.check_capture:
        parser.error("--source requires --check-capture")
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
            if args.source:
                report["source"] = check_source(
                    args.check_capture, report["capture"], args.source.resolve()
                )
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
            programs = ()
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
                    programs = [
                        read_program(
                            output / row["code_object_sha256"], row["symbol"], target
                        )[0]
                        for row in captures["launches"]
                    ]
            if replay:
                report.update(
                    verify_certificates(
                        proofs,
                        target,
                        captures,
                        args.full,
                        programs=programs,
                        report=report,
                    )
                )
                rows = report["coverage"]["rows"]
                proved = rows["pass"] + rows["review"] + rows["approved"]
                if len(report["audits"]) != proved:
                    raise ValueError("audit count differs from declared proved rows")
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
