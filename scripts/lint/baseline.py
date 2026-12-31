"""Pinned PTX inputs and identities shared by inventory and replay."""

import hashlib
import re
import subprocess
from pathlib import Path

MAIN = "9e03717f2bf3d7130065ffcc8865964287a5a218"
PROOFS = "948dc9e985b96bd908e6a716c627393b2a728504"
LAYERS = {"Target", "Frontend", "Semantics", "Lowering", "Symbolic", "Reconstruct"}
CORE_MODULES = LAYERS | {"ProofCore"}
CERTIFICATE_TARGETS = {"gfx950", "gfx942"}
# Each package may append exactly one library with this shape to its pinned Lake file.
AMD_LIBRARY = re.compile(
    r"\n\[\[lean_lib\]\]\n"
    r'name = "(?P<name>\w+)"\n'
    r"(?:#[^\n]*\n)*"
    r'globs = \[(?P<globs>"[\w.+*]+"(?:, "[\w.+*]+")*)\]\n'
    r"(?:leanOptions = \{ autoImplicit = false \}\n)?"
)
AMD_GLOB = re.compile(r"AMDGPU\.(\w+)((?:\.\w+)*)(\.[+*])?")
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


def amd_globs(path, original, library):
    """Require the pinned bytes, optionally followed by one AMDGPU library.

    The addition opens its own lean_lib table, so it cannot change package
    options, dependencies or the PTX libraries.
    """
    current = path.read_bytes()
    if not current.startswith(original):
        raise ValueError(f"PTX Lake configuration changed: {path}")
    addition = current[len(original) :].decode()
    if not addition:
        return []
    match = AMD_LIBRARY.fullmatch(addition)
    if not match or match["name"] != library:
        raise ValueError(f"unexpected Lake configuration, expected {library}: {path}")
    return re.findall(r'"([^"]+)"', match["globs"])


def owns_glob(package, glob):
    """The core, spec and certificate packages own disjoint AMDGPU subtrees."""
    match = AMD_GLOB.fullmatch(glob)
    if not match:
        return False
    subtree = match[1]
    if package == "lean":
        return subtree in CORE_MODULES
    if package == "proofs":
        return subtree in CERTIFICATE_TARGETS
    return subtree not in CORE_MODULES and not re.match(
        r"gfx\d", subtree, re.IGNORECASE
    )


def glob_covers(glob, module):
    if glob.endswith(".+"):
        return module.startswith(glob[:-1])
    if glob.endswith(".*"):
        return module == glob[:-2] or module.startswith(glob[:-1])
    return module == glob


def check_lake(root, proofs):
    """Pin the PTX targets and check that Lake builds every AMDGPU module."""
    for package, folder, repository, base, library in (
        ("lean", root / "lean", root, MAIN, "AMDGPUCore"),
        ("specs", root / "specs", root, MAIN, "AMDGPUSpecs"),
        ("proofs", proofs, proofs, PROOFS, "AMDGPUProofs"),
    ):
        # Lake prefers lakefile.lean, which would bypass the checked file.
        if (folder / "lakefile.lean").exists():
            raise ValueError(f"unexpected Lake configuration: {folder}/lakefile.lean")
        path = folder / "lakefile.toml"
        original = git(repository, "show", f"{base}:{path.relative_to(repository)}")
        globs = amd_globs(path, original, library)
        for glob in globs:
            if not owns_glob(package, glob):
                raise ValueError(f"{library} cannot own {glob}: {path}")
        for name in worktree_files(folder, "AMDGPU/*.lean"):
            module = ".".join(Path(name).with_suffix("").parts)
            if not any(glob_covers(glob, module) for glob in globs):
                raise ValueError(f"no Lake target builds {module}: {path}")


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
                ":(exclude)lean/lakefile.toml",
                ":(exclude)specs/lakefile.toml",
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
        if changed:
            raise ValueError(
                f"PTX inputs differ from {base} in {directory}: {sorted(changed)[:5]}"
            )
    check_lake(root, proofs)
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
