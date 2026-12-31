import AMDGPU.Lowering.Shared.DivmodSpec
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace AMDGPU.Shared

open Spec Layout

theorem fast_divmod_v2_expected : FastDivmodV2Expected := by
  intro divisor multiplier shift1 shift2 encoded n bound
  have le : n * multiplier / 2 ^ 32 ≤ n :=
    Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.mul_le_mul_right n bound.le)
  have high : ((n : ℤ) * multiplier).tdiv ((2 : ℤ) ^ (32 : ℤ).toNat) =
      ((n * multiplier / 2 ^ 32 : ℕ) : ℤ) := by
    norm_cast
  have quotient : ((((n : ℤ) - (n * multiplier / 2 ^ 32 : ℕ)).tdiv (2 ^ (shift1 : ℤ).toNat) +
      (n * multiplier / 2 ^ 32 : ℕ)).tdiv (2 ^ (shift2 : ℤ).toNat)) =
      (encodedQuotient n multiplier shift1 shift2 : ℕ) := by
    rw [← Nat.cast_sub le]
    simp only [encodedQuotient, Int.toNat_natCast]
    norm_cast
  have division : (n : ℤ).tdiv divisor = ((n / divisor : ℕ) : ℤ) := by norm_cast
  simp only [Holds, Expr.fastDivmodV2, intValue, divisorFields, String.reduceAppend, Nat.cast_ofNat,
    Nat.cast_one]
  rw [high, quotient, division]
  simp only [Nat.cast_inj]
  split_ifs <;> simp_all

theorem fast_divmod_v2_encoding_expected : FastDivmodV2EncodingExpected := by
  intro divisor multiplier shift1 shift2 encoded
  change (if (encoded : ℤ) = divisor then (1 : ℤ) else 0) ≠ 0 ↔ _
  simp

theorem fast_divmod_v2_other_expected : FastDivmodV2OtherExpected :=
  fun _ _ _ => ⟨fun holds => holds rfl, fun holds => holds rfl⟩

theorem fast_divmod_v2_accepts : FastDivmodV2Accepts := by
  intro n bound
  refine ⟨?_, ?_, ?_⟩ <;>
    refine (fast_divmod_v2_expected _ _ _ _ _ _ (by norm_num)).mpr (Or.inr ?_) <;>
    simp only [encodedQuotient] <;> omega

theorem fast_divmod_v2_rejects : FastDivmodV2Rejects := by
  refine ⟨3, by norm_num, fun holds => ?_⟩
  rcases (fast_divmod_v2_expected _ _ _ _ _ _ (by norm_num)).mp holds with zero | same
  · cases zero
  · revert same
    decide

end AMDGPU.Shared
