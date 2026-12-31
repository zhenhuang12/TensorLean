"""The expected instructions in Frontend/InstrForms.lean come from disassembly text alone.

`decode_isa_assembled.txt` holds the opcodes of `decode_isa_opcodes.s` and, for gfx950, also those of
`decode_isa_opcodes_gfx950.s`, as `llvm-mc --show-encoding` prints them. The rows for a target need an
LLVM that knows it, for gfx950 that of the capture image. Run this file with --write to make the Lean
file again after one of the text files changed.
"""

import pathlib
import re
import sys
import unittest

import decode_isa
from test_decode_isa import TARGETS, assemble_opcodes, llvm_problem, read_forms

LEAN = decode_isa.ROOT / "lean/AMDGPU/Frontend/InstrForms.lean"
HEADER = """import AMDGPU.Semantics.Instr

/-!
Encodings and the instructions they stand for. Made by `tests/amdgpu/test_instr_forms.py` from
disassembly text, without the decoder. `captured` has one instruction of each form in the captured
kernels, `assembled` has further opcodes, encoded by an LLVM that knows the target. Do not edit.
-/

namespace AMDGPU.Frontend.InstrForms

/-- A target, the words of one instruction, and the instruction. -/
abbrev Form := Target × List Nat × Instr
"""
ASSEMBLED = pathlib.Path(__file__).with_name("decode_isa_assembled.txt")
CHUNK = 50


def term(text, target):
    """The instruction in a disassembly line as a Lean term."""
    instr = decode_isa.expected(text, target).replace("AMDGPU.", "")
    return re.sub(r"(?<=[ ])-\d+", r"(\g<0>)", instr)


def lists(name, rows):
    """Definitions with at most CHUNK rows each, and one that joins them."""
    lines, parts = [], []
    for start in range(0, len(rows), CHUNK):
        parts.append(f"{name}{start // CHUNK}")
        lines.append(f"\ndef {parts[-1]} : List Form := [")
        entries = [
            f"  (.{target}, [{', '.join(f'0x{word:08x}' for word in words)}], "
            f"{term(text, target)})"
            for target, words, text in rows[start : start + CHUNK]
        ]
        lines += [",\n".join(entries) + "]"]
    lines.append(f"\ndef {name} : List (List Form) := [{', '.join(parts)}]")
    return "\n".join(lines) + "\n"


def lean_source():
    return (
        HEADER
        + lists("captured", read_forms())
        + lists("assembled", read_forms(ASSEMBLED))
        + "\nend AMDGPU.Frontend.InstrForms\n"
    )


class InstrFormsTests(unittest.TestCase):
    def test_lean_file_is_current(self):
        self.assertEqual(LEAN.read_text(), lean_source())

    def test_assembled_opcodes_are_current(self):
        rows = read_forms(ASSEMBLED)
        for target in TARGETS:
            with self.subTest(target=target):
                if problem := llvm_problem(target):
                    self.skipTest(problem)
                self.assertEqual(
                    [row for row in rows if row[0] == target], assemble_opcodes(target)
                )


if __name__ == "__main__":
    if sys.argv[1:] == ["--write"]:
        LEAN.write_text(lean_source())
    else:
        unittest.main()
