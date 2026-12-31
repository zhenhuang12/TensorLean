"""Check new files in both worktrees against docs/amdgpu/architecture.md."""

import argparse
import re
from pathlib import Path

from baseline import MAIN, PROOFS, git, worktree_files

ROOT = Path(__file__).resolve().parents[2]
LAYERS = {"Target", "Frontend", "Semantics", "Lowering", "Symbolic", "Reconstruct"}
ARCHES = {"Gfx950", "Gfx942", "Gfx1250"}
PROVIDERS = {
    "AITER": {"ROCm/aiter"},
    "CK": {"ROCm/composable_kernel"},
    "FlashAttention": {"ROCm/flash-attention", "Dao-AILab/flash-attention"},
}
ENTRIES = {"Goal.lean", "BugDisproof.lean"}
CERTIFICATE = "AMDGPU/<gfx>/<provider>/<kernel>/<instance>/"


def proof_error(path):
    parts = path.parts
    if path == Path("AMDGPU.lean"):
        return None
    if not parts:
        return f"expected {CERTIFICATE}"
    if parts[0] != "AMDGPU":
        if (
            path.suffix in {".lean", ".hsaco", ".amdgcn", ".ttir"}
            or parts[0].lower() == "amdgpu"
        ):
            return f"expected {CERTIFICATE}"
        return None
    if len(parts) < 6 or ".." in parts or parts[1] not in {"gfx950", "gfx942"}:
        return f"expected {CERTIFICATE} for gfx950 or gfx942"
    if parts[2] not in PROVIDERS:
        return f"unknown provider, expected one of {sorted(PROVIDERS)}"
    if path.name in ENTRIES and len(parts) != 6:
        return f"put {path.name} directly in {CERTIFICATE}"
    return None


def main_error(path):
    parts = path.parts
    top = parts[0]
    if top in {"tests", "tools", "scripts"}:
        folder = "lint" if top == "scripts" else "amdgpu"
        if len(parts) < 3 or parts[1] != folder:
            return f"expected {top}/{folder}/"
        if path.suffix == ".lean" and top != "tests":
            return "Lean implementations belong in lean/ or specs/"
        return None
    if top not in {"lean", "specs"}:
        if path.suffix in {".lean", ".py", ".hip", ".cu"} or top.lower() == "amdgpu":
            return "expected lean/AMDGPU/, specs/AMDGPU/, tools/amdgpu/, tests/amdgpu/ or scripts/lint/"
        return None
    if path.suffix in {".py", ".sh"}:
        return (
            "put verification tools in tools/amdgpu/ and static checks in scripts/lint/"
        )
    if path.name in ENTRIES:
        return f"certificate entry belongs in the proof fork at {CERTIFICATE}"
    if top == "lean" and parts[1:2] == ("Common",):
        return None
    if parts[1:2] != ("AMDGPU",) or len(parts) < 3:
        return f"expected {top}/AMDGPU/" + (" or lean/Common/" if top == "lean" else "")
    if top == "specs":
        return None
    if len(parts) == 3:
        if path.name not in {f"{layer}.lean" for layer in LAYERS | {"ProofCore"}}:
            return "expected an AMDGPU layer module or ProofCore.lean"
    elif parts[2] not in LAYERS:
        return f"unknown AMDGPU layer, expected one of {sorted(LAYERS)}"
    for index, name in enumerate(path.with_suffix("").parts[3:], start=3):
        if re.fullmatch(r"gfx\d+.*", name, re.IGNORECASE) and (
            index != 3 or parts[2] != "Target" or name not in ARCHES
        ):
            return "target-specific rules belong in lean/AMDGPU/Target/Gfx950/, Gfx942/ or Gfx1250/"
        if name == "MetaTheory" and (index != 3 or parts[2] != "Symbolic"):
            return "expected lean/AMDGPU/Symbolic/MetaTheory/"
    return None


def check_tree(directory, base, rule):
    original = set(
        git(directory, "ls-tree", "-rz", "--name-only", base).decode().split("\0")
    )
    additions = worktree_files(directory) - original
    errors = []
    for name in sorted(additions):
        path = Path(name)
        issue = rule(path)
        file = directory / path
        if file.is_symlink() and file.resolve().parent != file.parent.resolve():
            issue = "file redirects outside its assigned directory"
        if issue:
            errors.append(f"{directory / path}: {issue}")
    if errors:
        raise SystemExit("\n".join(errors))
    return len(additions)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proofs", type=Path, default=ROOT / "proofs")
    args = parser.parse_args()
    if not (args.proofs / ".git").exists():
        raise SystemExit("pass --proofs with the certificate checkout")
    main_count = check_tree(ROOT, MAIN, main_error)
    proof_count = check_tree(args.proofs, PROOFS, proof_error)
    print(f"Layout OK: {main_count} main and {proof_count} proof additions")


if __name__ == "__main__":
    main()
