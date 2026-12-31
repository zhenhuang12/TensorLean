"""Pinned PTX inputs and identities shared by inventory and replay."""

import hashlib
import subprocess
from pathlib import Path

MAIN = "9e03717f2bf3d7130065ffcc8865964287a5a218"
PROOFS = "948dc9e985b96bd908e6a716c627393b2a728504"
# The only change to the main Lake file is the separate AMDGPUCore lean_lib.
AMD_LAKE = "0cda19abc2f17c03d811c42a6990c35ae1b6abff7db6e3800fd106822a9705cb"
# Lake creates this untracked lock file from the two pinned sibling packages.
PROOF_MANIFEST = "fb0c7602573f531b11fb9cbb7b985f0ec392fcaf48b1601e85ca5ead54f691fc"


def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args])


def worktree_files(directory, *patterns):
    """Include untracked additions and subtract unstaged deletions."""

    def files(*options):
        output = git(directory, "ls-files", "-z", *options, "--", *patterns)
        return set(output.decode().split("\0")) - {""}

    return files("--cached", "--others", "--exclude-standard") - files("--deleted")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_inputs(root, proofs):
    # Check the working tree, including staged changes, against the pinned
    # commits, never merely against the candidate's HEAD.
    for directory, base, paths in (
        (
            root,
            MAIN,
            [
                "lean",
                "specs",
                "lean-toolchain",
                ":(exclude)lean/AMDGPU",
                ":(exclude)specs/AMDGPU",
                ":(exclude)lean/Common",
            ],
        ),
        (
            proofs,
            PROOFS,
            [
                "FA2",
                "FA3",
                "FA4",
                "DeepGEMM",
                "Lowered",
                "tools",
                "lean-toolchain",
                "lakefile.toml",
                "lakefile.lean",
            ],
        ),
    ):
        changed = set(
            git(directory, "diff", "--no-renames", "--name-only", base, "--", *paths)
            .decode()
            .splitlines()
        )
        changed.update(
            git(directory, "ls-files", "--others", "--exclude-standard", "--", *paths)
            .decode()
            .splitlines()
        )
        if (
            directory == root
            and "lean/lakefile.toml" in changed
            and digest(root / "lean/lakefile.toml") == AMD_LAKE
        ):
            changed.remove("lean/lakefile.toml")
        if changed:
            raise ValueError(
                f"PTX inputs differ from {base} in {directory}: {sorted(changed)[:5]}"
            )
    manifest = proofs / "lake-manifest.json"
    if manifest.exists() and digest(manifest) != PROOF_MANIFEST:
        raise ValueError("unexpected proof dependency manifest")


def snapshot(directory, *, proof=False):
    """Bind reports to a commit and the actual tracked and untracked changes."""
    status = git(
        directory,
        "status",
        "--porcelain",
        "-z",
        "--no-renames",
        "--untracked-files=all",
        "--ignore-submodules=all",
    )
    changes = [item.decode() for item in status.split(b"\0") if item]
    if (
        proof
        and "?? lake-manifest.json" in changes
        and digest(directory / "lake-manifest.json") == PROOF_MANIFEST
    ):
        changes.remove("?? lake-manifest.json")
    patch = hashlib.sha256(
        git(directory, "diff", "--binary", "--ignore-submodules=all", "HEAD")
    )
    for item in changes:
        if item.startswith("?? "):
            path = Path(directory, item[3:])
            patch.update(item.encode() + b"\0")
            patch.update(digest(path).encode())
    return {
        "head": git(directory, "rev-parse", "HEAD").decode().strip(),
        "changes": changes,
        "patch_sha256": patch.hexdigest(),
    }


def identities(root, proofs, *, clean=False):
    check_inputs(root, proofs)
    result = {
        "main": snapshot(root),
        "proofs": snapshot(proofs, proof=True),
        "gitlink": git(root, "rev-parse", "HEAD:proofs").decode().strip(),
    }
    if clean and (
        result["main"]["changes"]
        or result["proofs"]["changes"]
        or result["proofs"]["head"] != result["gitlink"]
    ):
        raise ValueError(
            "full sign-off requires clean checkouts at the recorded gitlink"
        )
    return result
