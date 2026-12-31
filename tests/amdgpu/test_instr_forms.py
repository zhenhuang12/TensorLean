"""The expected instructions in Frontend/InstrForms.lean come from disassembly text alone.

Run this file with --write to make the Lean file again after `decode_isa_forms.txt` or
`decode_isa_opcodes.s` changed.
"""

import re
import sys
import unittest

import decode_isa
from test_decode_isa import LLVM_MC, assemble_opcodes, read_forms

LEAN = decode_isa.ROOT / "lean/AMDGPU/Frontend/InstrForms.lean"
HEADER = """import AMDGPU.Semantics.Instr

/-!
Encodings and the instructions they stand for. Made by `tests/amdgpu/test_instr_forms.py` from
disassembly text, without the decoder. `captured` has one instruction of each form in the captured
kernels, `assembled` has opcodes outside them, encoded by LLVM. Do not edit.
-/

namespace AMDGPU.Frontend.InstrForms

/-- A target, the words of one instruction, and the instruction. -/
abbrev Form := Target × List Nat × Instr
"""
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
    opcodes = [
        (target, words, text)
        for target in ("gfx942", "gfx950")
        for _, words, text in assemble_opcodes()
    ]
    return (
        HEADER
        + lists("captured", read_forms())
        + lists("assembled", opcodes)
        + "\nend AMDGPU.Frontend.InstrForms\n"
    )


@unittest.skipUnless(LLVM_MC.exists(), "needs llvm-mc")
class InstrFormsTests(unittest.TestCase):
    def test_lean_file_is_current(self):
        self.assertEqual(LEAN.read_text(), lean_source())


if __name__ == "__main__":
    if sys.argv[1:] == ["--write"]:
        LEAN.write_text(lean_source())
    else:
        unittest.main()
