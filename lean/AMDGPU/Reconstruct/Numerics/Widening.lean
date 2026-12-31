import AMDGPU.Reconstruct.Numerics.WideningSpec
import AMDGPU.Semantics.FloatCode

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics F32

theorem high_append (high low : BitVec 16) : (high ++ low).extractLsb' 16 16 = high := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem low_append (high low : BitVec 16) : (high ++ low).extractLsb' 0 16 = low := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem widen_instructions_expected : WidenInstructionsExpected := by
  intro word
  obtain ⟨_, low, high⟩ := bf16_widen_expected
  exact ⟨high word, low word⟩

theorem high_half_expected : HighHalfExpected := by
  have main (word : Word) (zero : word.extractLsb' 0 16 = 0) :
      decode word = decodeBf16 (word.extractLsb' 16 16) := by
    apply decode_of_low_zero
    have := congrArg BitVec.toNat zero
    rwa [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] at this
  refine ⟨main, fun code => ?_⟩
  rw [main _ (low_append code 0), high_append]

theorem widen_pair_expected : WidenPairExpected := by
  intro low high
  obtain ⟨top, bottom⟩ := widen_instructions_expected (high ++ low)
  exact ⟨by rw [top, high_append], by rw [bottom, low_append]⟩

theorem decode_bf16Code (negative : Bool) (x : ℚ)
    (range : |FloatFormat.bf16.round x| ≤ FloatFormat.bf16.maxFinite) :
    decodeBf16 (bf16Code negative x) = .finite negative |FloatFormat.bf16.round x| := by
  have formats := FloatCode.register_formats_expected.2 (bf16Code negative x)
  have value := FloatCode.rounded_has_code_expected .bf16 (by decide) (by decide) negative x range
  rw [← formats, bf16Code, value]
  have kind : FloatFormat.bf16.nonFinite ≠ .fnuz := by decide
  simp [kind]

theorem widen_rounded_expected : WidenRoundedExpected := by
  intro x y s t hx hy
  obtain ⟨top, bottom⟩ := widen_pair_expected (bf16Code s x) (bf16Code t y)
  exact ⟨by rw [top, decode_bf16Code t y hy], by rw [bottom, decode_bf16Code s x hx]⟩

end AMDGPU.Reconstruct.Numerics
