import AMDGPU.Reconstruct.Numerics.UnsignedDivisionSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AMDGPU.UnsignedDivision

open Lowering

/-- The arithmetic of the Newton step. `divisor * estimate` falls short of `2 ^ 32` by at most `2 ^ 11` more than
the divisor, and one step squares the relative error. -/
theorem refined_bounds {d z : ℕ} (pos : 0 < d) (range : d < 2 ^ 32) (above : d * z < 2 ^ 32)
    (below : 2 ^ 32 ≤ d * z + d + 2 ^ 11) :
    d * (z + z * ((2 ^ 32 - d * z) % 2 ^ 32) / 2 ^ 32) ≤ 2 ^ 32 ∧
      2 ^ 32 < d * (z + z * ((2 ^ 32 - d * z) % 2 ^ 32) / 2 ^ 32) + 2 * d := by
  rcases Nat.eq_zero_or_pos z with rfl | zpos
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_mul, Nat.zero_div] at *
    omega
  · have product : d ≤ d * z := Nat.le_mul_of_pos_right d zpos
    obtain ⟨gap, total⟩ : ∃ gap, d * z + gap = 2 ^ 32 := ⟨2 ^ 32 - d * z, by omega⟩
    have reduced : (2 ^ 32 - d * z) % 2 ^ 32 = gap := by omega
    rw [reduced]
    have low := Nat.div_mul_le_self (z * gap) (2 ^ 32)
    have high := Nat.lt_div_mul_add (a := z * gap) (show 0 < 2 ^ 32 by norm_num)
    generalize z * gap / 2 ^ 32 = step at low high ⊢
    have square : gap * gap ≤ d * 2 ^ 32 := by
      rcases le_or_gt d (2 ^ 31) with small | large
      · have : gap ≤ d + 2 ^ 11 := by omega
        nlinarith
      · have : gap ≤ 2 ^ 31 := by omega
        nlinarith
    have lowScaled : d * step * 2 ^ 32 ≤ d * z * gap := by nlinarith
    have highScaled : d * z * gap < d * step * 2 ^ 32 + d * 2 ^ 32 := by nlinarith
    have split : d * (z + step) = d * z + d * step := by ring
    rw [split]
    generalize d * z = p at *
    generalize d * step = s at *
    constructor <;> nlinarith

/-- The quotient estimate is at most two too small. -/
theorem quotient_bounds {x d z : ℕ} (range : x < 2 ^ 32) (above : d * z ≤ 2 ^ 32)
    (below : 2 ^ 32 < d * z + 2 * d) :
    x * z / 2 ^ 32 * d ≤ x ∧ x < x * z / 2 ^ 32 * d + 3 * d := by
  have low := Nat.div_mul_le_self (x * z) (2 ^ 32)
  have high := Nat.lt_div_mul_add (a := x * z) (show 0 < 2 ^ 32 by norm_num)
  generalize x * z / 2 ^ 32 = q at low high ⊢
  have pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | pos
    · simp at below
    · exact pos
  have lowScaled : q * d * 2 ^ 32 ≤ x * (d * z) := by nlinarith
  have highScaled : x * (d * z) < q * d * 2 ^ 32 + d * 2 ^ 32 := by nlinarith
  generalize q * d = s at *
  constructor
  · have : x * (d * z) ≤ x * 2 ^ 32 := Nat.mul_le_mul_left x above
    omega
  · have lower : x * 2 ^ 32 ≤ x * (d * z) + x * (2 * d) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left x below.le
    have : x * (2 * d) ≤ 2 ^ 32 * (2 * d) := Nat.mul_le_mul_right _ range.le
    omega

/-- A quotient with its remainder, which is below `count` divisors. -/
def Holds (dividend divisor : Word) (count : ℕ) (state : Word × Word) : Prop :=
  state.1.toNat * divisor.toNat + state.2.toNat = dividend.toNat ∧ state.2.toNat < count * divisor.toNat

theorem Holds.correct {dividend divisor : Word} {count : ℕ} {state : Word × Word}
    (h : Holds dividend divisor (count + 2) state) :
    Holds dividend divisor (count + 1) (correct divisor state) := by
  obtain ⟨quotient, remainder⟩ := state
  obtain ⟨sum, bound⟩ := h
  simp only at sum bound
  have pos : 0 < divisor.toNat := by
    rcases Nat.eq_zero_or_pos divisor.toNat with zero | pos
    · simp [zero] at bound
    · exact pos
  unfold UnsignedDivision.correct
  simp only
  split
  · rename_i le
    rw [BitVec.le_def] at le
    have small : quotient.toNat + 1 < 2 ^ 32 := by
      have := dividend.isLt
      have : quotient.toNat ≤ quotient.toNat * divisor.toNat := Nat.le_mul_of_pos_right _ pos
      omega
    refine ⟨?_, ?_⟩
    · have one : (quotient + 1).toNat = quotient.toNat + 1 := by
        rw [BitVec.toNat_add]
        exact Nat.mod_eq_of_lt small
      simp only [one, BitVec.toNat_sub_of_le (BitVec.le_def.mpr le), add_mul, one_mul]
      omega
    · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr le)]
      have : (count + 2) * divisor.toNat = (count + 1) * divisor.toNat + divisor.toNat := by ring
      omega
  · rename_i lt
    rw [BitVec.le_def, not_le] at lt
    refine ⟨sum, ?_⟩
    simp only
    nlinarith

theorem unsigned_division_expected : UnsignedDivisionExpected := by
  intro target estimated dividend divisor nonzero
  have pos : 0 < divisor.toNat := Nat.pos_of_ne_zero fun zero =>
    nonzero (BitVec.eq_of_toNat_eq (by simpa using zero))
  obtain ⟨above, below⟩ := estimated divisor nonzero
  have refinedNat : (refined target divisor).toNat = (divisionEstimate target divisor).toNat +
      (divisionEstimate target divisor).toNat *
        ((2 ^ 32 - divisor.toNat * (divisionEstimate target divisor).toNat) % 2 ^ 32) / 2 ^ 32 ∧
      divisor.toNat * (refined target divisor).toNat ≤ 2 ^ 32 ∧
      2 ^ 32 < divisor.toNat * (refined target divisor).toNat + 2 * divisor.toNat := by
    obtain ⟨low, high⟩ := refined_bounds pos divisor.isLt above below
    have negated : ((0 - divisor) * divisionEstimate target divisor).toNat =
        (2 ^ 32 - divisor.toNat * (divisionEstimate target divisor).toNat) % 2 ^ 32 := by
      have : (0 - divisor) * divisionEstimate target divisor =
          0 - divisor * divisionEstimate target divisor := by
        change (0#32 - divisor) * _ = 0#32 - divisor * _
        rw [BitVec.zero_sub, BitVec.zero_sub, BitVec.neg_mul]
      rw [this, BitVec.toNat_sub, BitVec.toNat_mul, Nat.mod_eq_of_lt above]
      simp
    have value : (refined target divisor).toNat = (divisionEstimate target divisor).toNat +
        (divisionEstimate target divisor).toNat *
          ((2 ^ 32 - divisor.toNat * (divisionEstimate target divisor).toNat) % 2 ^ 32) / 2 ^ 32 := by
      have estimateLt := (divisionEstimate target divisor).isLt
      unfold refined
      simp only [Ops.mulHiU32, BitVec.toNat_add, negated, BitVec.toNat_ofNat]
      have step : (divisionEstimate target divisor).toNat *
          ((2 ^ 32 - divisor.toNat * (divisionEstimate target divisor).toNat) % 2 ^ 32) / 2 ^ 32 < 2 ^ 32 := by
        apply Nat.div_lt_of_lt_mul
        exact Nat.mul_lt_mul_of_lt_of_lt estimateLt (Nat.mod_lt _ (by norm_num))
      rw [Nat.mod_eq_of_lt step]
      apply Nat.mod_eq_of_lt
      by_contra large
      rw [not_lt] at large
      have scaled := (Nat.le_mul_of_pos_left _ pos).trans low
      by_cases one : divisor.toNat = 1
      · rw [one, Nat.one_mul] at above below low large
        have exact := le_antisymm (by simpa using low) large
        have zero : (divisionEstimate target divisor).toNat *
            ((2 ^ 32 - (divisionEstimate target divisor).toNat) % 2 ^ 32) / 2 ^ 32 <
              2 ^ 32 - (divisionEstimate target divisor).toNat := by
          apply Nat.div_lt_of_lt_mul
          have : (2 ^ 32 - (divisionEstimate target divisor).toNat) % 2 ^ 32 ≤
            2 ^ 32 - (divisionEstimate target divisor).toNat := Nat.mod_le _ _
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ this) (Nat.mul_lt_mul_of_pos_right estimateLt (by omega))
        omega
      · have two : 2 ≤ divisor.toNat := by omega
        have := Nat.mul_le_mul two large
        omega
    exact ⟨value, value ▸ low, value ▸ high⟩
  obtain ⟨_, low, high⟩ := refinedNat
  obtain ⟨under, over⟩ := quotient_bounds dividend.isLt low high
  have quotientLt : dividend.toNat * (refined target divisor).toNat / 2 ^ 32 < 2 ^ 32 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt dividend.isLt (refined target divisor).isLt)
  have quotientNat : (Ops.mulHiU32 dividend (refined target divisor)).toNat =
      dividend.toNat * (refined target divisor).toNat / 2 ^ 32 := by
    rw [Ops.mulHiU32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt quotientLt]
  have start : Holds dividend divisor 3 (Ops.mulHiU32 dividend (refined target divisor),
      dividend - Ops.mulHiU32 dividend (refined target divisor) * divisor) := by
    have product : (Ops.mulHiU32 dividend (refined target divisor) * divisor).toNat =
        dividend.toNat * (refined target divisor).toNat / 2 ^ 32 * divisor.toNat := by
      rw [BitVec.toNat_mul, quotientNat, Nat.mod_eq_of_lt (under.trans_lt dividend.isLt)]
    have remainder : (dividend - Ops.mulHiU32 dividend (refined target divisor) * divisor).toNat =
        dividend.toNat - dividend.toNat * (refined target divisor).toNat / 2 ^ 32 * divisor.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (product ▸ under)), product]
    refine ⟨?_, ?_⟩
    · simp only [quotientNat, remainder]; omega
    · simp only [remainder]; omega
  obtain ⟨sum, bound⟩ := start.correct.correct
  rw [show 0 + 1 = 1 from rfl, one_mul] at bound
  have quotientValue := (Nat.div_mod_unique pos).mpr
    ⟨(Nat.add_comm _ _).trans ((congrArg (· + _) (Nat.mul_comm _ _)).trans sum), bound⟩
  refine Prod.ext (BitVec.eq_of_toNat_eq ?_) (BitVec.eq_of_toNat_eq ?_)
  · rw [BitVec.toNat_udiv]; exact quotientValue.1.symm
  · rw [BitVec.toNat_umod]; exact quotientValue.2.symm

end AMDGPU.UnsignedDivision
