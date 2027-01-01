"""Pack the captures of one target for permanent storage, and recheck an archive.

    capture_pack.py CAPTURE_DIR ARCHIVE.zip
    capture_pack.py --check ARCHIVE.zip [...]

An archive holds, for every case, capture.json (launch arguments, revision and
comparison), SHA256SUMS of the complete capture, and the metadata of each code
object. Every code object is stored once, under its digest. The disassembly and
the compiler IR are left out, their digests stay in SHA256SUMS. The same input
and zlib version give the same archive.

The check restores each case, disassembles its code objects again and applies
the checks of capture_paths.py, capture_variants.py or capture_native.py. It needs an LLVM that
supports the target. That of the capture image does, see ROCM_PATH.
"""

import argparse
import json
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

import capture_native
import capture_paths
import capture_variants
from capture import sha256

STORED = {"capture.json", "SHA256SUMS", "metadata.txt", "kernel.json"}
OMITTED = {"disassembly.txt", "kernel.amdgcn", "kernel.ttir", "kernel.ttgir"}
OBJECTS = "objects"
CODE_OBJECT = "kernel.hsaco"


def archive_members(source):
    """{name in the archive: file}. Refuse files that no rule covers."""
    members = {}
    for case in sorted(p.parent for p in source.glob("*/capture.json")):
        capture_paths.check_sums(case)
        for path in sorted(p for p in case.rglob("*") if p.is_file()):
            if path.name == CODE_OBJECT:
                members[f"{OBJECTS}/{path.parent.name}.hsaco"] = path
            elif path.name in STORED:
                members[str(path.relative_to(source))] = path
            elif path.name not in OMITTED:
                raise ValueError(f"unexpected file {path}")
    if not members:
        raise ValueError(f"no captures in {source}")
    return members


def pack(source, archive):
    members = archive_members(source)
    with zipfile.ZipFile(archive, "w") as output:
        for name in sorted(members):
            entry = zipfile.ZipInfo(name)  # dated 1980-01-01
            entry.compress_type = zipfile.ZIP_DEFLATED
            entry.external_attr = 0o644 << 16
            output.writestr(entry, members[name].read_bytes(), compresslevel=9)


def recorded_sums(case):
    lines = (case / "SHA256SUMS").read_text().splitlines()
    return {name: digest for digest, name in (x.split("  ", 1) for x in lines)}


def restore_case(case, objects, target):
    """Rebuild the complete directory, with disassembly from the local LLVM."""
    sums = recorded_sums(case)
    for name, digest in sums.items():
        path = case / name
        if path.name == CODE_OBJECT:
            shutil.copyfile(objects / f"{digest}.hsaco", path)
        if path.name in OMITTED:
            continue
        if sha256(path) != digest:
            raise ValueError(f"{name} differs from SHA256SUMS")
    present = {str(p.relative_to(case)) for p in case.rglob("*") if p.is_file()}
    if unlisted := present - set(sums) - {"SHA256SUMS"}:
        raise ValueError(f"not in SHA256SUMS: {sorted(unlisted)}")
    for path in case.glob(f"*/{CODE_OBJECT}"):
        text = capture_native.llvm("llvm-objdump", "-d", f"--mcpu={target}", str(path))
        (path.parent / "disassembly.txt").write_text(text)
    (case / "SHA256SUMS").unlink()
    capture_paths.write_sums(case)


def check_archive(archive):
    """Check every case of an archive and return their number."""
    with tempfile.TemporaryDirectory(prefix="capture-archive-") as folder:
        root = Path(folder)
        with zipfile.ZipFile(archive) as source:
            source.extractall(root)
        cases = sorted(p.parent for p in root.glob("*/capture.json"))
        used = set()
        for case in cases:
            data = json.loads((case / "capture.json").read_text())
            restore_case(case, root / OBJECTS, data["target"])
            if case.name.startswith(capture_variants.PREFIX):
                tool = capture_variants
            elif case.name in capture_paths.CASES:
                tool = capture_paths
            else:
                tool = capture_native
            if data["case"] != case.name:
                raise ValueError(f"{case.name} holds the case {data['case']}")
            tool.check_directory(case)
            used |= {p.parent.name for p in case.glob(f"*/{CODE_OBJECT}")}
        stored = {p.stem for p in (root / OBJECTS).iterdir()}
        if not cases or stored != used:
            raise ValueError("code objects and cases of the archive do not match")
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("paths", type=Path, nargs="+")
    args = parser.parse_args()
    if not args.check:
        if len(args.paths) != 2:
            parser.error("give the capture directory and the archive")
        pack(*args.paths)
        print(f"{sha256(args.paths[1])}  {args.paths[1]}")
        return False
    failed = False
    for archive in args.paths:
        try:
            print(f"passed {archive}: {check_archive(archive)} cases")
        except (
            OSError,
            KeyError,
            ValueError,
            zipfile.BadZipFile,
            subprocess.CalledProcessError,
        ) as error:
            failed = True
            print(f"failed {archive}: {error}")
    return failed


if __name__ == "__main__":
    sys.exit(main())
