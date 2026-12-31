import AMDGPU.Frontend.Mode
import Batteries.Data.Nat.Lemmas

/-! Fields of a 32-bit word inside a longer number, for the mode in a kernel descriptor. -/

namespace AMDGPU.Frontend

/-- A field of the word that starts at bit `start` is a field of the whole number. -/
theorem word_field (bits start low width : Nat) (fits : low + width ≤ 32) :
    bits / 2 ^ start % 2 ^ 32 / 2 ^ low % 2 ^ width = bits / 2 ^ (start + low) % 2 ^ width := by
  simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_add]
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases small : bit < width
  · simp [small, show low + bit < 32 by omega]
  · simp [small]

/-- The mode in the word at byte 48 of the descriptor, as fields of the whole descriptor. -/
theorem mode_fields (bits : Nat) : Decode.Mode.ofDescriptor (bits / 2 ^ 384 % 2 ^ 32) =
    bits / 2 ^ 396 % 2 ^ 8 + 2 ^ 8 * (bits / 2 ^ 405 % 2 ^ 1) + 2 ^ 9 * (bits / 2 ^ 407 % 2 ^ 1) +
      2 ^ 23 * (bits / 2 ^ 410 % 2 ^ 1) := by
  simp only [Decode.Mode.ofDescriptor, Nat.shiftRight_eq_div_pow]
  rw [word_field bits 384 12 8 (by omega), word_field bits 384 21 1 (by omega),
    word_field bits 384 23 1 (by omega), word_field bits 384 26 1 (by omega)]

/-- Eight bits are four fields of two bits. -/
theorem four_fields (bits start : Nat) : bits / 2 ^ start % 2 ^ 8 =
    bits / 2 ^ start % 2 ^ 2 + 2 ^ 2 * (bits / 2 ^ (start + 2) % 2 ^ 2) +
      2 ^ 4 * (bits / 2 ^ (start + 4) % 2 ^ 2) + 2 ^ 6 * (bits / 2 ^ (start + 6) % 2 ^ 2) := by
  simp only [Nat.pow_add 2 start, ← Nat.div_div_eq_div_mul]
  generalize bits / 2 ^ start = word
  omega

end AMDGPU.Frontend
