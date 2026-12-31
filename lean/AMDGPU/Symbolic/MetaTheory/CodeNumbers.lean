import AMDGPU.Lowering.Contract.Launch
import AMDGPU.Lowering.Contract.Lower
import AMDGPU.Lowering.LoweredSimp
import AMDGPU.Reconstruct.Numerics.TensorCore

/-! The number that the source reads from a code is the one that the instructions compute with. -/

namespace AMDGPU.Symbolic

open Lowering Reconstruct.Numerics Spec.Numerics

theorem floatValue_ieee {F : FloatFormat} (ieee : F.nonFinite = .ieee) (code : ℕ) (x : ℚ) :
    floatValue F code = some (ExtReal.ofReal x) ↔ codeNumber? F code = some x := by
  have magnitude : (if code / 2 ^ F.mbits % 2 ^ F.ebits = 0 then
      ((code % 2 ^ F.mbits : ℕ) : ℚ) * (2 : ℚ) ^ (1 - (F.bias : ℤ) - F.mbits)
      else (2 ^ F.mbits + ((code % 2 ^ F.mbits : ℕ) : ℚ)) *
        (2 : ℚ) ^ (((code / 2 ^ F.mbits % 2 ^ F.ebits : ℕ) : ℤ) - F.bias - F.mbits)) =
      ((if code / 2 ^ F.mbits % 2 ^ F.ebits = 0 then code % 2 ^ F.mbits
        else code % 2 ^ F.mbits + 2 ^ F.mbits : ℕ) : ℚ) *
        (2 : ℚ) ^ ((max (code / 2 ^ F.mbits % 2 ^ F.ebits) 1 : ℕ) - F.bias - F.mbits : ℤ) := by
    split
    · rename_i zero
      simp [zero]
    · rename_i nonzero
      rw [max_eq_left (Nat.one_le_iff_ne_zero.mpr nonzero)]
      push_cast
      ring
  rw [Contract.floatValue_fields]
  unfold codeNumber? codeValue
  simp only [ieee, magnitude, Bool.decide_and, true_and]
  by_cases top : code / 2 ^ F.mbits % 2 ^ F.ebits = 2 ^ F.ebits - 1
  · by_cases zero : code % 2 ^ F.mbits = 0
    · by_cases negative : code / 2 ^ (F.mbits + F.ebits) % 2 = 1 <;>
        simp [top, zero, negative, Value.number?, ExtReal.ofReal]
    · simp [top, zero, Value.number?]
  · by_cases negative : code / 2 ^ (F.mbits + F.ebits) % 2 = 1 <;>
      simp [top, negative, Value.number?, F32.signed, Nat.add_comm F.ebits, ExtReal.ofReal_injective.eq_iff]

/-- A bf16 code in one half of a register. -/
theorem floatValue_half (code : Half) (x : ℚ) :
    floatValue .bf16 code.toNat = some (ExtReal.ofReal x) ↔ F32.number? (F32.ofBf16 code) = some x := by
  rw [floatValue_ieee rfl, codeNumber?_half]

theorem floatValue_word (code : Word) (x : ℚ) :
    floatValue .fp32 code.toNat = some (ExtReal.ofReal x) ↔ F32.number? code = some x := by
  rw [floatValue_ieee rfl, codeNumber?_word]

/-- Half `e` of a word, as a number. -/
theorem half_toNat (word : Word) (e : ℕ) :
    (word.extractLsb' (16 * e) 16).toNat = word.toNat / 65536 ^ e % 65536 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

theorem loadNat_half (memory : Memory) (address : ℕ) {e : ℕ} (two : e < 2) :
    loadNat memory (address + 2 * e) 2 = ((memory.read address).extractLsb' (16 * e) 16).toNat := by
  rw [half_toNat, ← Contract.loadNat_word]
  have b0 := (memory address).isLt
  have b1 := (memory (address + 1)).isLt
  have b2 := (memory (address + 2)).isLt
  have b3 := (memory (address + 3)).isLt
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  · simp only [loadNat, List.range, List.range.loop, List.foldr, Nat.add_zero, Nat.mul_zero, pow_zero, Nat.div_one]
    omega
  · simp only [loadNat, List.range, List.range.loop, List.foldr, Nat.add_zero, Nat.mul_zero, Nat.mul_one, pow_one,
      Nat.add_assoc, Nat.reduceAdd]
    omega

/-- The half is the bf16 code of `x`. -/
def IsCode (code : Half) (x : ℝ) : Prop := ∃ q : ℚ, F32.number? (F32.ofBf16 code) = some q ∧ (q : ℝ) = x

end AMDGPU.Symbolic
