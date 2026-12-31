"""Encodings that the XML snapshot describes in a way that needs special care."""

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts/lint"))
from isa import InstructionIndex

# From the captured gfx950 kernel _gluon_fp8_mqa_logits_kernel, at 0x27e4.
WORDS = (0xD3AC0000, 0x0002A552, 0xD3AE0800, 0x02020110)
MNEMONIC = "v_mfma_scale_f32_32x32x64_f8f6f4"


def encode(words):
    return b"".join(word.to_bytes(4, "little") for word in words)


class ScaledMatrixTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.isa = InstructionIndex("gfx950")

    def test_both_halves_are_decoded(self):
        self.assertEqual(
            self.isa.resolve(MNEMONIC, encode(WORDS), 0),
            (MNEMONIC.upper(), "ENC_VOP3PX2", 46),
        )

    def test_wrong_prefix_opcode_or_length_is_rejected(self):
        first, second, third, fourth = WORDS
        for words in (
            (0xD3AD0000, second, third, fourth),
            (0xD3AE0000, second, third, fourth),
            (first, second, 0xD3AD0800, fourth),
            (first, second, 0xD32E0800, fourth),
            (first, second),
            (third, fourth),
        ):
            with self.assertRaisesRegex(ValueError, "missing or ambiguous"):
                self.isa.resolve(MNEMONIC, encode(words), 0)

    def test_mnemonic_must_match_the_opcode(self):
        with self.assertRaisesRegex(ValueError, "missing or ambiguous"):
            self.isa.resolve("v_mfma_scale_f32_16x16x128_f8f6f4", encode(WORDS), 0)


if __name__ == "__main__":
    unittest.main()
