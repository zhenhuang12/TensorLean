"""Check the decoder on one instance of every instruction form in the captured kernels.

`decode_isa_forms.txt` comes from `decode_isa.py --forms` on the gfx950 and gfx942 captures. Every
single-bit change must be rejected or decode to another instruction, so no bit is ignored. On gfx942,
which the installed LLVM knows, an accepted change must also agree with its disassembly.
"""

import os
import pathlib
import re
import shutil
import subprocess
import unittest

import decode_isa

OPCODES = pathlib.Path(__file__).with_name("decode_isa_opcodes.s")
GFX950_OPCODES = OPCODES.with_name("decode_isa_opcodes_gfx950.s")
FORMS = pathlib.Path(__file__).with_name("decode_isa_forms.txt")
LLVM_MC = pathlib.Path(os.environ.get("ROCM_PATH", "/opt/rocm")) / "llvm/bin/llvm-mc"
NOP = 0xBF800000


def read_forms(path=FORMS):
    rows = []
    for line in path.read_text().splitlines():
        code, _, text = line.partition(" | ")
        target, *words = code.split()
        rows.append((target, [int(word, 16) for word in words], text))
    return rows


def known_targets():
    """The targets that the installed LLVM assembles. ROCM_PATH selects another one."""
    if not LLVM_MC.exists():
        return []
    processors = subprocess.run(
        [LLVM_MC, "-triple=amdgcn-amd-amdhsa", "-mcpu=help"],
        input="", capture_output=True, text=True, check=False,
    ).stderr  # fmt: skip
    return [target for target in ("gfx942", "gfx950") if f" {target} " in processors]


def assemble_opcodes(target):
    source = OPCODES.read_text()
    if target == "gfx950":
        source += GFX950_OPCODES.read_text()
    assembled = subprocess.run(
        [LLVM_MC, "-triple=amdgcn-amd-amdhsa", f"-mcpu={target}", "--show-encoding"],
        input=source, capture_output=True, text=True, check=True,
    ).stdout  # fmt: skip
    rows = []
    for line in assembled.splitlines():
        if match := re.match(r"\s*(.*?)\s*[;/]+ encoding: \[(.*)\]", line):
            octets = bytes(int(octet, 16) for octet in match[2].split(","))
            words = [
                int.from_bytes(octets[k : k + 4], "little")
                for k in range(0, len(octets), 4)
            ]
            rows.append((target, words, match[1]))
    return rows


def disassemble(target, codes):
    """Text by code bytes, for the codes LLVM decodes to one instruction of the same encoding."""

    def octets(words):
        return tuple(word >> 8 * k & 255 for word in words for k in range(4))

    lines = "\n".join(
        " ".join(f"{octet:#04x}" for octet in octets(words)) for words in codes
    )
    output = subprocess.run(
        [LLVM_MC, "-triple=amdgcn-amd-amdhsa", f"-mcpu={target}", "--disassemble", "--show-encoding"],
        input=lines, capture_output=True, text=True, check=False,
    ).stdout  # fmt: skip
    texts = {}
    for line in output.splitlines():
        if match := re.match(r"\s*(.*?)\s*[;/]+ encoding: \[(.*)\]", line):
            texts[tuple(int(octet, 16) for octet in match[2].split(","))] = match[1]
    return {
        tuple(words): texts[octets(words)] for words in codes if octets(words) in texts
    }


def cache_controls(text):
    """The bits SC0, SC1 and NT of loads and stores, which the memory model does not need. BUFFER_INV and
    BUFFER_WBL2, which differ in bit 18, have no meaning in it either."""
    if text.startswith(("buffer_inv", "buffer_wbl2")):
        return (14, 15, 18)
    if re.match(r"buffer_(load|store)", text):
        return (14, 15, 17)
    # SC1 of an atomic operation is its scope.
    if text.startswith("buffer_atomic"):
        return (15,)
    if re.match(r"(global|flat)_atomic", text):
        return (25,)
    return (16, 17, 25) if re.match(r"(global|flat)_(load|store)", text) else ()


@unittest.skipUnless(shutil.which("lake"), "needs Lean")
class DecodeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(
            ["lake", "build", "AMDGPU.Frontend.Decode", "AMDGPU.Semantics.WaitStates"],
            cwd=decode_isa.ROOT / "lean", check=True, capture_output=True,
        )  # fmt: skip
        cls.forms = read_forms()

    def expect(self, target, words, text, line):
        wanted = f"{len(words)} {decode_isa.expected(text, target)}"
        self.assertEqual(decode_isa.normal(line), decode_isa.normal(wanted), text)

    def test_captured_forms(self):
        lines = decode_isa.decode_cases(
            [(target, words) for target, words, _ in self.forms]
        )
        for (target, words, text), line in zip(self.forms, lines, strict=True):
            with self.subTest(target=target, text=text):
                self.expect(target, words, text, line)

    @unittest.skipUnless(LLVM_MC.exists(), "needs llvm-mc")
    def test_opcodes(self):
        """Opcodes outside the captured kernels, assembled by LLVM."""
        rows = [row for target in known_targets() for row in assemble_opcodes(target)]
        lines = decode_isa.decode_cases([(target, words) for target, words, _ in rows])
        for (target, words, text), line in zip(rows, lines, strict=True):
            with self.subTest(target=target, text=text):
                self.expect(target, words, text, line)

    def test_no_bit_is_ignored(self):
        forms = self.forms + [
            row for target in known_targets() for row in assemble_opcodes(target)
        ]
        originals = decode_isa.decode_cases(
            [(target, words) for target, words, _ in forms]
        )
        cases, sources = [], []
        for row, (target, words, text) in enumerate(forms):
            for bit in range(32 * len(words)):
                if bit in cache_controls(text):
                    continue
                # The decoder accepts nothing that raises EXP_CNT, so its field has no effect.
                if text.startswith("s_waitcnt") and bit in (4, 5, 6):
                    continue
                changed = list(words)
                changed[bit // 32] ^= 1 << bit % 32
                cases.append((target, changed))
                sources.append((row, bit))
        lines = decode_isa.decode_cases(cases)
        self.assertEqual(len(lines), len(cases))
        for (row, bit), line in zip(sources, lines, strict=True):
            self.assertNotEqual(line, originals[row], f"bit {bit} of {forms[row]}")
        if not LLVM_MC.exists():
            self.skipTest("needs llvm-mc for the comparison with LLVM")
        for known in known_targets():
            self.compare_changed(known, cases, lines)

    def compare_changed(self, known, cases, lines):
        """The changed codes that the decoder accepts have the meaning LLVM prints."""
        accepted = [
            (words, line)
            for (target, words), line in zip(cases, lines, strict=True)
            if target == known and not line.startswith("error") and "; " not in line
        ]
        texts = disassemble(known, [words for words, _ in accepted])
        # LLVM prints a literal that has an inline form with that shorter encoding, and "none" for the
        # waits that wait for nothing.
        missing = [words for words, _ in accepted if tuple(words) not in texts]
        self.assertLess(len(missing), 5, missing)
        for words, line in accepted:
            text = texts.get(tuple(words))
            if text:
                with self.subTest(text=text):
                    self.expect(known, words, text, line)

    def test_only_gfx950(self):
        names = ("v_bitop3_b32", "v_cvt_pk_bf16_f32", "v_permlane32_swap_b32",
                 "v_mfma_f32_32x32x16_bf16", "ds_read_b64_tr_b16")  # fmt: skip
        for name in names:
            words = next(
                words for _, words, text in self.forms if text.startswith(name)
            )
            with self.subTest(name=name):
                [line] = decode_isa.decode_cases([("gfx942", [NOP, NOP, *words])])
                self.assertIn("error: word 2:", line)
                self.assertIn("does not exist on gfx942", line)

        for opcode in (53, 84, 85):
            with self.subTest(opcode=opcode):
                words = [0xD3800008 | opcode << 16, 0x02020900]
                [line] = decode_isa.decode_cases([("gfx942", [NOP, NOP, *words])])
                self.assertIn("does not exist on gfx942", line)

    def test_rejections(self):
        cases = {
            "truncated instruction": [0xD1E00042],
            "SOPP opcode 127": [0xBFFF0000],
            "s_waitcnt with reserved bits": [0xBF8CC0FF],
            "s_waitcnt with reserved": [0xBF8C1000],
            "s_nop 16": [0xBF800010],
            "MUBUF flags": [0xE0502000, 0x80000000],
            "operands of a load into LDS": [0xE0511001, 0x80000000],
            "MUBUF opcode 21 into LDS": [0xE0551000, 0x80000000],
            "MUBUF reserved bits": [0xE0501000, 0x80200000],
            "SMEM flags": [0xC0030000, 0],
            "DS on GDS": [0xD86D0000, 0],
            "data operands of a DS load": [0xD86C0000, 0x00000100],
            "DS opcode 12": [0xD8180000, 0],
            "DPP bound control": [0x7E0802FA, 0xFF012802],
            "DPP bank or row mask": [0x7E0802FA, 0xF7092802],
            "SDWA on VOP2 opcode 1": [0x0207D8F9, 0x0605061E],
            "SDWA padding or output modifiers": [0x2607D8F9, 0x06050E1E],
            "SDWA sign extension": [0x0007D8F9, 0x060D061E],
            "hardware register 3": [0xBA000903, 0],
            "MODE bits 8 to 9": [0xBA000A01, 0],
            "value of a register write": [0xBA000901, 4],
            "literal wider than its 16-bit operand": [0x56854AFF, 0x3FB8AA3B],
            "VOP3 modifiers": [0xD1FF8000, 0],
            "MFMA broadcast controls": [0xD3E00100, 0x00000000],
            "constant as a binary16 operand": [0x7E0216F2],
            "encoding of": [0xC4000000, 0],
        }  # fmt: skip
        lines = decode_isa.decode_cases(
            [("gfx950", [NOP, NOP, *words]) for words in cases.values()]
        )
        for message, line in zip(cases, lines, strict=True):
            with self.subTest(message=message):
                self.assertRegex(line, "^error: word 2: ")
                self.assertIn(message, line)


if __name__ == "__main__":
    unittest.main()
