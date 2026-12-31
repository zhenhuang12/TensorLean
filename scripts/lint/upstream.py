"""Compare a fetched TensorLean main commit to the pinned public PTX release."""

import argparse
import subprocess
from pathlib import Path

from baseline import MAIN, PROOFS, git

ROOT = Path(__file__).resolve().parents[2]


def compare(repo, ref):
    head = (
        git(repo, "rev-parse", "--verify", "--end-of-options", ref + "^{commit}")
        .decode()
        .strip()
    )
    if subprocess.run(
        ["git", "-C", repo, "merge-base", "--is-ancestor", MAIN, head], check=False
    ).returncode:
        raise ValueError(f"{head} does not descend from the pinned main {MAIN}")
    changes = (
        git(repo, "diff", "--no-renames", "--name-status", "-z", MAIN, head)
        .decode()
        .split("\0")
    )
    print(f"main: {MAIN} -> {head}")
    gitlink = git(repo, "ls-tree", head, "proofs").decode().split()
    if gitlink[:2] != ["160000", "commit"]:
        raise ValueError("upstream proofs gitlink missing or replaced")
    print(f"proofs: {PROOFS} -> {gitlink[2]}")
    affected = gitlink[2] != PROOFS
    for status, path in zip(changes[::2], changes[1::2]):
        print(f"{status}\t{path}")
        # Only reviewed metadata is exempt. New or relocated code needs review.
        if path not in {"README.md", "LICENSE"}:
            affected = True
    return affected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--ref", default="refs/remotes/upstream/main")
    args = parser.parse_args()
    try:
        affected = compare(args.repo, args.ref)
    except (ValueError, subprocess.CalledProcessError) as error:
        parser.error(f"fetch upstream main and its history first: {error}")
    if affected:
        raise SystemExit(
            "Review PTX baseline changes and replay both versions before sign-off"
        )
    print("No PTX input or proof gitlink changes detected")


if __name__ == "__main__":
    main()
