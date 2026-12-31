"""Run the same offline checks from either checkout and CI, one at a time."""

import argparse
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def check_index(directory):
    # During a commit pre-commit hides unstaged tracked changes, but leaves
    # untracked files visible. They cannot supply inputs missing from the index.
    paths = [".pre-commit-config.yaml"]
    if directory == ROOT:
        paths.extend(
            [
                "scripts/lint",
                "docs/amdgpu",
                "lean/AMDGPU",
                "lean/Common",
                "specs/AMDGPU",
                "tools/amdgpu",
                "tests/amdgpu",
            ]
        )
    else:
        paths.extend(["AMDGPU", "AMDGPU.lean"])
    untracked = subprocess.check_output(
        ["git", "ls-files", "--others", "--exclude-standard", "--", *paths],
        cwd=directory,
        text=True,
    ).splitlines()
    if untracked:
        raise SystemExit(
            "Untracked verification inputs outside the commit. "
            "Stage the intended files or move scratch files to /tmp:\n"
            + "\n".join(untracked)
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proofs", type=Path, default=os.getenv("TENSORLEAN_PROOFS"))
    args = parser.parse_args()
    proofs = args.proofs or ROOT / "proofs"
    if args.proofs is None and not (proofs / ".git").exists():
        proofs = Path.home() / "TensorLean.proof"
    proofs = proofs.resolve()
    if not (proofs / ".git").exists():
        parser.error(
            "initialize proofs/ or set TENSORLEAN_PROOFS to the certificate checkout"
        )
    if os.getenv("GIT_INDEX_FILE"):
        check_index(Path.cwd())

    # Git exports repository-local paths when calling a hook. A git -C in
    # the other checkout must not inherit the committing repo's index.
    env = os.environ.copy()
    for key in (
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_COMMON_DIR",
        "GIT_PREFIX",
    ):
        env.pop(key, None)
    print(f"TensorLean: {ROOT}\nTensorLean.proof: {proofs}", flush=True)
    for name in ("isa", "layout", "coverage", "lean"):
        command = [sys.executable, "-B", ROOT / "scripts/lint" / f"{name}.py"]
        if name != "isa":
            command.extend(["--proofs", proofs])
        print(f"Running {name}.py", flush=True)
        result = subprocess.run(command, cwd=ROOT, env=env, check=False)
        if result.returncode:
            return result.returncode
    return 0


if __name__ == "__main__":
    sys.exit(main())
