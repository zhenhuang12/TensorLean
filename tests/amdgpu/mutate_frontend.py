"""Weaken or falsify one step of the AMDGPU kernel reader at a time and build its proofs.

Each mutant changes one place in the reader of files, modes and registers. The implementation must still
compile, and a theorem about given files or values must fail, which `decide +kernel` evaluates. A failure of
other proofs is not enough, since the script of a proof about every file may fail although the statement
holds. A copy without a change must build.

    mutate_frontend.py --scratch /tmp/mutants --jobs 12 [name ...]

Build the front end first. Every copy starts from that build, and is removed after its run.
"""

import argparse
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FRONTEND = Path("AMDGPU/Frontend")
PROOFS = [
    "KernelBytesCases",
    "KernelUniqueCases",
    "KernelCases",
    "ContainerCases",
    "WrongContainerCases",
    "MemoryCases",
    "LoadCases",
    "ModeCases",
    "InModeCases",
    "DescriptorCases",
    "LaunchAbiCases",
    "AlignedAnchorsCases",
    "CapturedAlignedAnchorsCases",
    "PlacedAlignedCases",
    "WrongAlignedAnchorsCases",
]

# name: (module, text, replacement). The text occurs once in the module.
MUTANTS = {
    # locations of a compilation with some other instructions
    "aligned-words": (
        "Anchors",
        "match alignedDifference k.words other.words parts with",
        "match (none : Option Nat) with",
    ),
    "aligned-order": (
        "Anchors",
        "require (alignedFrom k.words.length other.words.length 0 0 parts)",
        "require true",
    ),
    "aligned-place": (
        "Anchors",
        "part.start + (start - part.other), part.start + (stop - part.other)",
        "start, stop",
    ),
    "aligned-range": (
        "Anchors",
        "let start := max range.start part.other\n",
        "let start := range.start\n",
    ),
    # sections
    "section-type": (
        "Elf",
        "s.kind == kind && flags.contains s.flags",
        "flags.contains s.flags",
    ),
    "section-flags": (
        "Elf",
        "s.kind == kind && flags.contains s.flags",
        "s.kind == kind",
    ),
    "section-unloaded-address": (
        "Elf",
        "require (s.isLoaded || s.address == 0)",
        "require true",
    ),
    "section-unknown": (
        "Elf",
        '| none => .error s!"byte {s.header}: section {s.name} is not supported"',
        "| none => .ok ()",
    ),
    "section-repeated": (
        "Elf",
        '  requireDistinct "section" (·.name) (·.header) found\n',
        "",
    ),
    "section-place": (
        "Elf",
        "require (offset == s.offset)",
        "require (offset == offset)",
    ),
    "section-zeroed": (
        "Elf",
        "require (isZeroed segments s.address s.size s.segmentFlags)",
        "require true",
    ),
    "section-overlap": ("Elf", "  requireApart 0 (sections.filter (·.isLoaded))\n", ""),
    # segments
    "segment-type": (
        "Elf",
        "require ((segmentForms.lookup result.kind).any (·.contains result.flags))",
        "require true",
    ),
    "segment-order": ("Elf", "  requireOrdered 0 (found.filter isLoad)\n", ""),
    "segment-flags": ("Elf", "require (s.flags == flags)", "require true"),
    "segment-dynamic": (
        "Elf",
        '  checkSegment segments 2 (← section_ sections ".dynamic")\n',
        "",
    ),
    "segment-note": (
        "Elf",
        '  checkSegment segments 4 (← section_ sections ".note")\n',
        "",
    ),
    # dynamic table
    "dynamic-value": (
        "Elf",
        '    file.expect (offset + 8) 8 value s!"dynamic entry of type {tag}"\n',
        "",
    ),
    "dynamic-tag": (
        "Elf",
        '| none => .error s!"byte {offset}: dynamic entry of type {tag}"',
        "| none => .ok tag",
    ),
    "dynamic-missing": (
        "Elf",
        "require (expected.all fun (tag, _) => tags.contains tag)",
        "require true",
    ),
    "dynamic-end": (
        "Elf",
        '  file.expect (table.offset + 16 * 6) 16 0 "end of the dynamic table"\n',
        "",
    ),
    "dynamic-table": ("Elf", "  file.checkDynamic sections\n", ""),
    # symbols
    "symbol-strings": (
        "Elf",
        "require (sections[table.link]? == some names)",
        "require true",
    ),
    "symbol-first": (
        "Elf",
        '  file.expect table.offset 24 0 s!"first entry of {table.name}"\n',
        "",
    ),
    "symbol-local-count": (
        "Elf",
        "require (table.info == (symbols.filter (·.binding == 0)).length + 1 &&",
        "require (true || table.info == (symbols.filter (·.binding == 0)).length + 1 &&",
    ),
    "symbol-form": ("Elf", "require (symbolForm owner s)", "require true"),
    "symbol-binding": (
        "Elf",
        "s.binding == 1 && match s.kind with",
        "match s.kind with",
    ),
    "symbol-kernel-section": (
        "Elf",
        'owner.name == ".text" && s.visibility == 3',
        "s.visibility == 3",
    ),
    "symbol-kernel-visibility": (
        "Elf",
        'owner.name == ".text" && s.visibility == 3',
        'owner.name == ".text"',
    ),
    "symbol-descriptor-section": (
        "Elf",
        'owner.name == ".rodata" && s.size == 64',
        "s.size == 64",
    ),
    "symbol-descriptor-size": (
        "Elf",
        'owner.name == ".rodata" && s.size == 64',
        'owner.name == ".rodata"',
    ),
    "symbol-variable-section": (
        "Elf",
        'owner.name == ".bss" && s.visibility == 0',
        "s.visibility == 0",
    ),
    "symbol-variable-visibility": (
        "Elf",
        'owner.name == ".bss" && s.visibility == 0',
        'owner.name == ".bss"',
    ),
    "symbol-hash-count": (
        "Elf",
        (
            '  file.expect ((← section_ sections ".hash").offset + 4) 4 '
            '(found.length + 1) "symbol count of .hash"\n'
        ),
        "",
    ),
    "symbol-repeated": (
        "Elf",
        '  requireDistinct "symbol" (·.name) (·.entry) found\n',
        "",
    ),
    "symbol-check": ("Elf", "  found.forM (checkSymbol sections)\n", ""),
    "symbol-overlap": ("Elf", "  requireSymbolsApart found\n", ""),
    "symbol-pairs": ("Elf", "  checkPairs found\n", ""),
    "symbol-static": (
        "Elf",
        (
            '  checkStatic found (← file.symbolsOf sections (← section_ sections ".symtab") '
            '".strtab")\n'
        ),
        "",
    ),
    "symbol-static-differs": (
        "Elf",
        "require ({ other with entry := s.entry } == s)",
        "require true",
    ),
    "symbol-static-extra": (
        "Elf",
        "require (s.binding == 0 || dynamic.any (·.name == s.name))",
        "require true",
    ),
    # metadata
    "metadata-address-space": (
        "Metadata",
        "require (addressSpace == addressSpaceOf kind)",
        "require true",
    ),
    "metadata-access": ("Metadata", '  requireAccess entries at_ ".access"\n', ""),
    "metadata-actual-access": (
        "Metadata",
        '  requireAccess entries at_ ".actual_access"\n',
        "",
    ),
    "metadata-argument-name": ("Metadata", 'require (name != some "")', "require true"),
    "metadata-argument-size": (
        "Metadata",
        "require (fixed.all (· == size))",
        "require true",
    ),
    "metadata-arguments": (
        "Metadata",
        (
            "require (Launch.checkArgs kernargBytes 0 "
            "(params.map fun p => ⟨p.offset, p.size⟩))"
        ),
        "require true",
    ),
    "metadata-kind": ("Metadata", 'require (kind == "normal")', "require true"),
    "metadata-symbol": (
        "Metadata",
        'require (symbol == name ++ ".kd")',
        "require true",
    ),
    "metadata-target": (
        "Metadata",
        "require (target == some id.name || target == some id.subarchName)",
        "require true",
    ),
    "metadata-key": ("Metadata", "require (known.contains key)", "require true"),
    "metadata-vendor": (
        "Metadata",
        ('  file.expect (owner.offset + 12) 8 0x555047444d41 "vendor of the note"\n'),
        "",
    ),
    # kernel
    "kernel-alignment": (
        "Kernel",
        "require (function.address % 256 == 0)",
        "require true",
    ),
    "kernel-entry": (
        "Kernel",
        "require (object.address + descriptor.entryOffset == function.address)",
        "require true",
    ),
    "kernel-described": (
        "Kernel",
        '  checkDescribed symbols all (← section_ sections ".note").offset\n',
        "",
    ),
    "kernel-group-size": (
        "Kernel",
        (
            'requireEqual "group segment size" start descriptor.groupBytes '
            "metadata.groupBytes"
        ),
        'requireEqual "group segment size" start metadata.groupBytes metadata.groupBytes',
    ),
    "kernel-private-size": (
        "Kernel",
        "descriptor.privateBytes metadata.privateBytes",
        "metadata.privateBytes metadata.privateBytes",
    ),
    "kernel-wave-size": (
        "Kernel",
        "id.target.lanes metadata.waveSize",
        "id.target.lanes id.target.lanes",
    ),
    "kernel-stack": (
        "Kernel",
        "require (descriptor.dynamicStack == metadata.dynamicStack)",
        "require true",
    ),
    "kernel-registers": (
        "Kernel",
        "require (metadata.sgprs ≤ descriptor.registers.sgprs &&",
        "require (true || metadata.sgprs ≤ descriptor.registers.sgprs &&",
    ),
    "kernel-code-end": (
        "Kernel",
        "address < s.address then min stop s.address",
        "address < s.address then max stop s.address",
    ),
    "kernel-code-offset": (
        "Kernel",
        "words := (← file.slice offset size).words",
        "words := (← file.slice (offset + 4) size).words",
    ),
    "kernel-address": (
        "Kernel",
        "address := function.address, offset, words",
        "address := object.address, offset, words",
    ),
    "kernel-name": (
        "Kernel",
        "return { name, id, descriptor,",
        "return { name := metadata.symbol, id, descriptor,",
    ),
    # memory and load
    "memory-zero": (
        "Memory",
        "file.field (s.offset + (address - s.address)) 1 else 0",
        "file.field (s.offset + (address - s.address)) 1 else 1",
    ),
    "memory-place": (
        "Memory",
        "s.offset + (address - s.address)",
        "s.offset + address",
    ),
    "memory-variable-size": (
        "Memory",
        "address := s.address, size := s.size",
        "address := s.address, size := s.address",
    ),
    "memory-descriptors": (
        "Memory",
        "s.kind == 1 && !File.isDescriptorName s.name",
        "s.kind == 1",
    ),
    # modes
    "mode-interface": ("LaunchAbi", "mode := d.mode", "mode := .standard"),
    "mode-ignored": (
        "DecodeMode",
        "match inMode vgprs mode instr with",
        "match inMode vgprs .standard instr with",
    ),
    "mode-binary64": ("DecodeMode", "require (field mode 6 2 == 3)", "require true"),
    "mode-rounding": ("DecodeMode", "require (field mode 0 4 == 0)", "require true"),
    "mode-ieee": (
        "DecodeMode",
        "require (field mode 8 2 == 3 || !needsIeee instr)",
        "require true",
    ),
    # producers other than Triton
    "kernarg-unspecified": (
        "Kernel",
        "require (descriptor.kernargBytes == 0 || descriptor.kernargBytes == metadata.kernargBytes)",
        "require (descriptor.kernargBytes == metadata.kernargBytes)",
    ),
    "kernarg-unchecked": (
        "Kernel",
        "require (descriptor.kernargBytes == 0 || descriptor.kernargBytes == metadata.kernargBytes)",
        "require true",
    ),
    "kernarg-interface": (
        "LaunchAbi",
        "kernargBytes := k.metadata.kernargBytes",
        "kernargBytes := d.kernargBytes",
    ),
    "target-subarch": (
        "Elf",
        '| .gfx950 => "amdgpu9.50"',
        '| .gfx950 => "amdgpu9.40"',
    ),
    "register-m0": (
        "Registers",
        "[vccReg, vccReg + 1, m0Reg, execReg, execReg + 1]",
        "[vccReg, vccReg + 1, execReg, execReg + 1]",
    ),
    "register-special": (
        "Registers",
        "[vccReg, vccReg + 1, m0Reg, execReg, execReg + 1]",
        "[vccReg, vccReg + 1, m0Reg, m0Reg + 1, execReg, execReg + 1]",
    ),
}


def changed(module: str, text: str, replacement: str) -> str:
    source = (ROOT / "lean" / FRONTEND / f"{module}.lean").read_text()
    if source.count(text) != 1:
        raise SystemExit(f"{module}.lean has {source.count(text)} places with: {text}")
    return source.replace(text, replacement)


def failed_modules(output: str) -> list[str]:
    found = re.findall(
        r"^✖ \[\d+/\d+\] Building AMDGPU\.Frontend\.(\S+)", output, re.MULTILINE
    )
    return sorted(set(found))


def fails_example(copy: Path, output: str) -> bool:
    """Whether a theorem fails that evaluates the reader on given files or values."""
    for path, line in re.findall(
        r"^error: (AMDGPU/\S+\.lean):(\d+):\d+", output, re.MULTILINE
    ):
        if path.startswith("AMDGPU/Frontend/Programs/"):
            return True
        source = (copy / path).read_text().splitlines()
        start = int(line) - 1
        while start > 0 and not source[start].startswith("theorem "):
            start -= 1
        stop = start + 1
        while stop < len(source) and not re.match(r"theorem |end |/--", source[stop]):
            stop += 1
        if any(
            re.search(r"decide \+kernel|decide_parts|decide_each", text)
            for text in source[start:stop]
        ):
            return True
    return False


def run(name: str, scratch: Path) -> tuple[bool, str]:
    copy = scratch / name
    shutil.rmtree(copy, ignore_errors=True)
    copy.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["cp", "-a", "--reflink=auto", ROOT / "lean", copy], check=True)
    if name != "unchanged":
        module, text, replacement = MUTANTS[name]
        (copy / FRONTEND / f"{module}.lean").write_text(
            changed(module, text, replacement)
        )
    targets = [f"AMDGPU.Frontend.{proof}" for proof in PROOFS]
    build = subprocess.run(
        ["lake", "build", *targets],
        cwd=copy,
        text=True,
        capture_output=True,
        check=False,
    )
    output = build.stdout + build.stderr
    (scratch / f"{name}.log").write_text(output)
    example = fails_example(copy, output)
    shutil.rmtree(copy)
    if name == "unchanged":
        return (
            build.returncode == 0,
            "builds" if build.returncode == 0 else "does not build",
        )
    failed = failed_modules(output)
    if build.returncode == 0:
        return False, "accepted"
    if not failed or any(
        not module.endswith("Cases") and not module.startswith("Programs.")
        for module in failed
    ):
        return False, f"no verdict, fails in {', '.join(failed) or 'no module'}"
    return example, "rejected by " + ", ".join(failed)


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("names", nargs="*", metavar="name")
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    unknown = set(args.names) - set(MUTANTS) - {"unchanged"}
    if unknown:
        parser.error(f"unknown mutants: {', '.join(sorted(unknown))}")
    for mutant in MUTANTS.values():
        changed(*mutant)
    names = args.names or ["unchanged", *MUTANTS]
    passed = 0
    with ThreadPoolExecutor(args.jobs) as pool:
        for name, (good, verdict) in zip(
            names, pool.map(lambda name: run(name, args.scratch), names)
        ):
            passed += good
            print(f"{'ok  ' if good else 'FAIL'} {name}: {verdict}", flush=True)
    print(f"{passed} of {len(names)} as expected")
    return passed != len(names)


if __name__ == "__main__":
    sys.exit(main())
