"""Check the source-level Lean import graph and AMD proof hygiene."""

import argparse
import re
import subprocess
from collections import deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PTX = {
    "PtxSem",
    "PtxSemSemantics",
    "Frontend",
    "Reconstruct",
    "ProofCore",
    "Lowered",
    "FA2",
    "FA3",
    "FA4",
    "DeepGEMM",
}
PROOF_ONLY = {"Check", "HB", "DLF", "DRF", "ErrorBound", "Alias", "Smt", "Auto"}
IMPORT = re.compile(r"(?<!\S)import\s+(?:all\s+)?([^\s;]+)")
PLACEHOLDER = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|Smt\.trust)\b")
AMD_FORBIDDEN = re.compile(r"\b(?:native_decide|unsafe|debug\.skipKernelTC)\b")
TOKEN = re.compile(r"""'(?:"|\\.)'|/-|--[^\n]*|"(?:\\.|[^"\\])*" """, re.VERBOSE)
BLOCK = re.compile(r"/-|-/")


def code_only(text):
    """Remove comments (including nested Lean doc comments) and strings."""
    pieces = []
    start = 0
    while match := TOKEN.search(text, start):
        pieces.append(text[start : match.start()])
        end = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                delimiter = BLOCK.search(text, end)
                if not delimiter:
                    raise SystemExit("unterminated Lean block comment")
                depth += 1 if delimiter[0] == "/-" else -1
                end = delimiter.end()
        pieces.append(" " + "\n" * text.count("\n", match.start(), end))
        start = end
    pieces.append(text[start:])
    return "".join(pieces)


def imported_modules(code):
    return [name.replace("«", "").replace("»", "") for name in IMPORT.findall(code)]


def read_modules(directory, graph, *patterns, fixture=False):
    paths = subprocess.check_output(
        [
            "git",
            "-C",
            directory,
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            *patterns,
        ],
        text=True,
    )
    for relative in paths.split("\0"):
        if not relative:
            continue
        path = directory / relative
        module = ".".join(Path(relative).with_suffix("").parts)
        if module in graph:
            raise SystemExit(f"{path}: duplicate Lean module {module}")
        code = code_only(path.read_text(encoding="utf-8"))
        graph[module] = imported_modules(code)
        match = PLACEHOLDER.search(code)
        if fixture or module.split(".")[0] in {"AMDGPU", "Common"}:
            match = match or AMD_FORBIDDEN.search(code)
        if match:
            line = code.count("\n", 0, match.start()) + 1
            raise SystemExit(f"{path}:{line}: forbidden {match[0]}")


def forbidden(origin, dependency):
    owner = origin.split(".")[0]
    dep = dependency.split(".")[0]
    if owner == "Common":
        return dep in PTX or dep == "AMDGPU"
    if owner != "AMDGPU":
        return dep == "AMDGPU"
    if dep in PTX:
        return True
    source_arch = re.match(r"AMDGPU\.gfx(\d+)\b", origin)
    dest_arch = re.match(r"AMDGPU\.(?:Target\.Gfx|gfx)(\d+)\b", dependency)
    if source_arch and dest_arch and source_arch[1] != dest_arch[1]:
        return True
    layer = ".".join(origin.split(".")[:2])
    if layer in {"AMDGPU.Semantics", "AMDGPU.Target"}:
        if dep in PROOF_ONLY:
            return True
        if dep == "AMDGPU":
            allowed = {"AMDGPU.Target", layer}
            if ".".join(dependency.split(".")[:2]) not in allowed:
                return True
    if layer == "AMDGPU.Target":
        source_target = origin.split(".")[2:3]
        dest_target = dependency.split(".")[2:3]
        return (
            source_target != dest_target
            and origin.startswith("AMDGPU.Target.Gfx")
            and dependency.startswith("AMDGPU.Target.Gfx")
        )
    return False


def check_imports(graph):
    for origin in graph:
        seen = {origin}
        queue = deque([(origin,)])
        while queue:
            chain = queue.popleft()
            for dependency in graph.get(chain[-1], []):
                if dependency in seen:
                    continue
                if forbidden(origin, dependency):
                    raise SystemExit(
                        "forbidden Lean import: " + " -> ".join((*chain, dependency))
                    )
                seen.add(dependency)
                queue.append((*chain, dependency))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--proofs", type=Path, help="also check AMD certificates in this checkout"
    )
    args = parser.parse_args()
    graph = {}
    read_modules(ROOT / "lean", graph, "*.lean")
    read_modules(ROOT / "specs", graph, "*.lean")
    # Fixtures can import both backends, but cannot bypass kernel checks.
    read_modules(ROOT / "tests/amdgpu", {}, "*.lean", fixture=True)
    if args.proofs:
        if not (args.proofs / ".git").exists():
            raise SystemExit(f"missing proof checkout: {args.proofs}")
        read_modules(args.proofs, graph, "AMDGPU.lean", "AMDGPU/*.lean")
    if not {"ProofCore", "PtxSemSemantics", "Spec", "Frontend"} <= graph.keys():
        raise SystemExit("missing PTX baseline modules")
    check_imports(graph)
    amd = sum(name.split(".")[0] == "AMDGPU" for name in graph)
    print(f"Lean import boundaries: {len(graph)} local modules, {amd} AMDGPU modules")


if __name__ == "__main__":
    main()
