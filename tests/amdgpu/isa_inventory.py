"""List the instruction forms of captured kernels and what the decoder makes of every kernel.

  isa_inventory.py captures-gfx950.zip captures-gfx942.zip --forms forms.tsv --kernels kernels.tsv

The archives come from `tools/amdgpu/capture_paths.py` and `capture_native.py`. A kernel is the code of the
symbol that a launch names, decoded in the MODE of its descriptor. `ROCM_PATH` selects an LLVM that knows the
targets.
"""

import argparse
import collections
import json
import pathlib
import re
import struct
import subprocess
import sys
import tempfile
import zipfile

import decode_isa

LINE = re.compile(r"^\s+(\S.*?)\s*// ([0-9A-F]+):((?: [0-9A-F]{8})+)")
MODIFIER = re.compile(
    r"\b(op_sel_hi|op_sel|neg_lo|neg_hi|quad_perm|row_ror|row_shl|row_shr|row_bcast|bound_ctrl|clamp|dst_sel"
    r"|src0_sel|src1_sel|cbsz|blgp|sc0|sc1|nt|lds|offen)\b(:[A-Z0-9_]+)?"
)


def tool(name, *arguments):
    program = decode_isa.LLVM / name
    return subprocess.run(
        [program, *arguments], capture_output=True, text=True, check=True
    ).stdout


def form(text):
    """The name of an instruction with its modifiers, without operands."""
    name, _, rest = text.partition(" ")
    found = sorted(
        {
            key + (value if key.endswith("_sel") else "")
            for key, value in MODIFIER.findall(rest)
        }
    )
    return " ".join([name, *found])


class CodeObject:
    def __init__(self, path):
        self.data = path.read_bytes()
        self.symbols, self.sections = {}, {}
        table = tool("llvm-readobj", "--elf-output-style=GNU", "-W", "-s", "-S", path)
        for line in table.splitlines():
            parts = line.split(None, 7)
            if len(parts) == 8 and parts[3] in ("FUNC", "OBJECT"):
                self.symbols[parts[7].strip()] = int(parts[1], 16), int(parts[2], 0)
            if section := re.search(r"\] (\.\w+)\s+\S+\s+(\S+)\s+(\S+)", line):
                self.sections[section[1]] = int(section[2], 16), int(section[3], 16)
        self.rows = []
        for line in tool("llvm-objdump", "-d", path).splitlines():
            if match := LINE.match(line):
                self.rows.append(
                    (int(match[2], 16), [int(word, 16) for word in match[3].split()], match[1])
                )  # fmt: skip

    def kernel(self, name):
        """The instructions of a kernel as (words, text)."""
        start, size = self.symbols[name]
        rows = [
            (words, text)
            for address, words, text in self.rows
            if start <= address < start + size
        ]
        if 4 * sum(len(words) for words, _ in rows) != size:
            raise ValueError(f"{name} has {size} bytes of code")
        return rows

    def mode(self, name):
        """The start of MODE, as `Mode.ofDescriptor` reads it from COMPUTE_PGM_RSRC1."""
        address, offset = self.sections[".rodata"]
        [rsrc1] = struct.unpack_from(
            "<I", self.data, self.symbols[f"{name}.kd"][0] - address + offset + 48
        )
        bits = [(12, 0xFF, 0), (21, 1, 8), (23, 1, 9), (26, 1, 23)]
        return sum((rsrc1 >> source & mask) << target for source, mask, target in bits)


def launches(directory):
    """The launched kernels as (target, digest, symbol) with the cases that launch them."""
    found = collections.defaultdict(set)
    for path in sorted(directory.rglob("capture.json")):
        capture = json.loads(path.read_text())
        for launch in capture["launches"]:
            name = launch.get("symbol") or launch.get("kernel") or launch["name"]
            found[capture["target"], launch["code_object_sha256"], name].add(capture["case"])  # fmt: skip
    return found


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawTextHelpFormatter
    )
    parser.add_argument("archives", nargs="+", type=pathlib.Path)
    parser.add_argument("--forms", type=pathlib.Path, required=True)
    parser.add_argument("--kernels", type=pathlib.Path, required=True)
    arguments = parser.parse_args()
    kernels = {}
    with tempfile.TemporaryDirectory(dir="/tmp") as temporary:
        directory = pathlib.Path(temporary)
        for archive in arguments.archives:
            with zipfile.ZipFile(archive) as file:
                file.extractall(directory / archive.stem)
        paths = {path.stem: path for path in directory.rglob("*.hsaco")}
        objects = {}
        for key in launches(directory):
            _, digest, name = key
            code = objects.setdefault(digest, CodeObject(paths[digest]))
            kernels[key] = code.kernel(name), code.mode(name)

    # Decode every encoding once, then every kernel as a whole.
    texts = {
        (target, tuple(words)): text
        for (target, _, _), (rows, _) in kernels.items() for words, text in rows
    }  # fmt: skip
    results = decode_isa.decode_cases(list(texts))
    rejected = {key for key, line in zip(texts, results, strict=True) if line.startswith("error")}  # fmt: skip
    lines = [
        f"{target} {mode:x} " + " ".join(f"{word:08x}" for words, _ in rows for word in words)
        for (target, _, _), (rows, mode) in kernels.items()
    ]  # fmt: skip
    verdicts = decode_isa.run_lean("modes", text="\n".join(lines) + "\n")[1]

    counts, users, refused = collections.Counter(), collections.defaultdict(set), set()
    for key, (rows, _) in kernels.items():
        for words, text in rows:
            entry = key[0], form(text)
            counts[entry] += 1
            users[entry].add(key)
            if (key[0], tuple(words)) in rejected:
                refused.add(entry)
    order = sorted(
        counts, key=lambda entry: (entry not in refused, -len(users[entry]), entry)
    )
    with arguments.forms.open("w") as file:
        file.write("target\tform\tcount\tkernels\tdecoded\n")
        for entry in order:
            file.write(f"{entry[0]}\t{entry[1]}\t{counts[entry]}\t{len(users[entry])}\t{'no' if entry in refused else 'yes'}\n")  # fmt: skip
    with arguments.kernels.open("w") as file:
        file.write("target\tcode_object\tsymbol\tmode\tinstructions\tresult\n")
        for (key, (rows, mode)), verdict in zip(kernels.items(), verdicts, strict=True):
            missing = verdict.partition("missing wait states: ")[2]
            result = "decoded" if missing == "[]" else f"wait states missing after {missing}" if missing else verdict  # fmt: skip
            file.write(
                f"{key[0]}\t{key[1]}\t{key[2]}\t{mode:#x}\t{len(rows)}\t{result}\n"
            )
    decoded = sum(verdict.endswith(": []") for verdict in verdicts)
    print(f"{len(kernels)} kernels, {sum(counts.values())} instructions, {len(texts)} encodings, "
          f"{len(rejected)} rejected, {decoded} kernels decode with their wait states")  # fmt: skip


if __name__ == "__main__":
    sys.exit(main())
