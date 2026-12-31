import AMDGPU.Semantics.Wave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The unsigned division that the compiler emits for a divisor that is not constant, as in AITER's GEMM
kernels: an estimate of `2 ^ 32 / d` from `v_rcp_f32`, one step that improves it, the high half of
its product with the dividend, and two corrections. The estimate is a premise here. No captured
kernel that divides this way decodes completely yet, so there is no rule that reads these terms.
-/

namespace AMDGPU.Symbolic

/-- One conditional correction of a quotient and its remainder. -/
def correctQuotient (d : Word) (qr : Word × Word) : Word × Word :=
  if d.ule qr.2 then (qr.1 + 1, qr.2 - d) else qr

/-- The instructions after the conversion of the estimate to an integer. -/
def unsignedDivision (estimate n d : Word) : Word :=
  let error := (0 - d) * estimate
  let reciprocal := estimate + Lowering.Ops.mulHiU32 estimate error
  let quotient := Lowering.Ops.mulHiU32 n reciprocal
  (correctQuotient d (correctQuotient d (quotient, n - quotient * d))).1

/-- What the estimate has to satisfy: it is not above `2 ^ 32 / d`, and one step reaches full accuracy. -/
structure GoodEstimate (estimate d : Word) : Prop where
  positive : 0 < estimate.toNat
  below : estimate.toNat * d.toNat ≤ 2 ^ 32
  close : (2 ^ 32 - estimate.toNat * d.toNat) ^ 2 ≤ d.toNat * 2 ^ 32

/-- The improved reciprocal, without words. `B` is `2 ^ 32`. -/
theorem improved {B z d : Nat} (positive : 0 < d) (below : z * d ≤ B) (word : z < B)
    (close : (B - z * d) ^ 2 ≤ d * B) :
    let z' := z + z * (B - z * d) / B
    z' * d ≤ B ∧ B < z' * d + 2 * d ∧ z' < B := by
  intro z'
  have large : 0 < B := by omega
  obtain ⟨e, split_⟩ := Nat.exists_eq_add_of_le below
  have error : B - z * d = e := by omega
  rw [error] at close
  have low : z * e / B * B ≤ z * e := Nat.div_mul_le_self _ _
  have high : z * e < z * e / B * B + B := by
    have := Nat.lt_div_mul_add (a := z * e) large; linarith
  have product : z' * d * B + e ^ 2 ≤ B * B := by
    have : z' * d * B = z * d * B + z * e / B * B * d := by simp only [z', error]; ring
    have step : z * e / B * B * d ≤ z * e * d := Nat.mul_le_mul_right _ low
    have : z * d * B + z * e * d + e ^ 2 = B * B := by rw [split_]; ring
    linarith
  have product' : B * B < z' * d * B + e ^ 2 + d * B := by
    have : z' * d * B = z * d * B + z * e / B * B * d := by simp only [z', error]; ring
    have step : z * e * d < (z * e / B * B + B) * d := Nat.mul_lt_mul_of_pos_right high positive
    have : z * d * B + z * e * d + e ^ 2 = B * B := by rw [split_]; ring
    linarith
  have atMost : z' * d ≤ B := Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans product) large
  have scaled : B * B < (z' * d + 2 * d) * B := by linarith [add_mul (z' * d) (2 * d) B]
  refine ⟨atMost, lt_of_mul_lt_mul_right scaled large.le, ?_⟩
  by_contra not_word
  have whole : B * d ≤ B := (Nat.mul_le_mul_right d (not_lt.mp not_word)).trans atMost
  have one : d = 1 := by
    have : d ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using whole) large
    omega
  subst one
  have exact : z' = B := le_antisymm (by simpa using atMost) (not_lt.mp not_word)
  have none : e ^ 2 = 0 := by
    have : z' * 1 * B = B * B := by rw [exact, mul_one]
    omega
  have : e = 0 := by simpa using none
  omega

/-- The quotient estimate is at most two too small. -/
theorem estimated {B z d n : Nat} (positive : 0 < d) (large : n < B) (below : z * d ≤ B)
    (near : B < z * d + 2 * d) :
    n * z / B * d ≤ n ∧ n < n * z / B * d + 3 * d := by
  have pos : 0 < B := by omega
  have low : n * z / B * B ≤ n * z := Nat.div_mul_le_self _ _
  have high : n * z < n * z / B * B + B := by
    have := Nat.lt_div_mul_add (a := n * z) pos; linarith
  constructor
  · refine le_of_mul_le_mul_right (a := B) ?_ pos
    calc n * z / B * d * B = n * z / B * B * d := by ring
      _ ≤ n * z * d := Nat.mul_le_mul_right _ low
      _ = n * (z * d) := by ring
      _ ≤ n * B := Nat.mul_le_mul_left _ below
  · refine lt_of_mul_lt_mul_right (?_ : n * B < _ * B) pos.le
    have first : n * B ≤ n * (z * d + 2 * d) := Nat.mul_le_mul_left _ near.le
    have second : n * z * d < (n * z / B * B + B) * d := Nat.mul_lt_mul_of_pos_right high positive
    have third : 2 * n * d ≤ 2 * B * d := Nat.mul_le_mul_right _ (by omega)
    calc n * B ≤ n * z * d + 2 * n * d := by linarith
      _ < (n * z / B * B + B) * d + 2 * B * d := by linarith
      _ = (n * z / B * d + 3 * d) * B := by ring

/-- A correction keeps `n = q * d + r` and takes `d` from a remainder that is large enough. -/
theorem correct_step {n d : Word} {qr : Word × Word} {count : Nat}
    (parts : qr.1.toNat * d.toNat + qr.2.toNat = n.toNat) (positive : 0 < d.toNat)
    (rest : qr.2.toNat < (count + 2) * d.toNat) :
    let next := correctQuotient d qr
    next.1.toNat * d.toNat + next.2.toNat = n.toNat ∧ next.2.toNat < (count + 1) * d.toNat := by
  intro next
  obtain ⟨q, r⟩ := qr
  dsimp only at parts rest
  by_cases enough : d.toNat ≤ r.toNat
  · have is : next = (q + 1, r - d) := by
      simp only [next, correctQuotient]
      rw [ite_eq_left (by simpa [BitVec.ule] using enough)]
    have rem : (r - d).toNat = r.toNat - d.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr enough)
    have fits : q.toNat + 1 < 2 ^ 32 := by
      have : (q.toNat + 1) * 1 ≤ (q.toNat + 1) * d.toNat := Nat.mul_le_mul_left _ positive
      have : (q.toNat + 1) * d.toNat ≤ n.toNat := by rw [Nat.succ_mul]; omega
      have := n.isLt
      omega
    have quo : (q + 1).toNat = q.toNat + 1 := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt fits
    rw [is]
    dsimp only
    rw [rem, quo]
    constructor
    · rw [Nat.succ_mul]; omega
    · have : (count + 2) * d.toNat = (count + 1) * d.toNat + d.toNat := by ring
      omega
  · have is : next = (q, r) := by
      simp only [next, correctQuotient]
      rw [ite_eq_right (by simpa [BitVec.ule] using enough)]
    rw [is]
    refine ⟨parts, ?_⟩
    have : 1 * d.toNat ≤ (count + 1) * d.toNat := Nat.mul_le_mul_right _ (by omega)
    dsimp only
    omega

theorem mulHiU32_toNat (a b : Word) :
    (Lowering.Ops.mulHiU32 a b).toNat = a.toNat * b.toNat / 2 ^ 32 := by
  have ha := a.isLt
  have hb := b.isLt
  have small : a.toNat * b.toNat < 2 ^ 64 := by
    calc a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 64 := by norm_num
  have small' : a.toNat * b.toNat / 2 ^ 32 < 2 ^ 32 := by
    apply Nat.div_lt_of_lt_mul; rw [← pow_add]; exact small
  exact Nat.mod_eq_of_lt small'

/-- The compiled division is the unsigned quotient, given the estimate. -/
theorem unsignedDivision_eq {estimate n d : Word} (nonzero : d ≠ 0)
    (good : GoodEstimate estimate d) : unsignedDivision estimate n d = n / d := by
  have positive : 0 < d.toNat := by
    have : d.toNat ≠ 0 := fun zero => nonzero (BitVec.eq_of_toNat_eq (by simpa using zero))
    omega
  have product : 0 < estimate.toNat * d.toNat := Nat.mul_pos good.positive positive
  have error : ((0 - d) * estimate).toNat = 2 ^ 32 - estimate.toNat * d.toNat := by
    have : (0 - d) * estimate = -(estimate * d) := by
      change (0#32 - d) * estimate = _
      rw [BitVec.zero_sub, BitVec.neg_mul, BitVec.mul_comm]
    rw [this, BitVec.toNat_neg, BitVec.toNat_mul]
    rcases Nat.lt_or_ge (estimate.toNat * d.toNat) (2 ^ 32) with small | large
    · rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)]
    · rw [le_antisymm good.below large]; norm_num
  obtain ⟨below, near, word⟩ := improved positive good.below estimate.isLt good.close
  have reciprocal : (estimate + Lowering.Ops.mulHiU32 estimate ((0 - d) * estimate)).toNat =
      estimate.toNat + estimate.toNat * (2 ^ 32 - estimate.toNat * d.toNat) / 2 ^ 32 := by
    rw [BitVec.toNat_add, mulHiU32_toNat, error, Nat.mod_eq_of_lt word]
  obtain ⟨atMost, atLeast⟩ := estimated positive n.isLt below near
  unfold unsignedDivision
  dsimp only
  generalize quotient_is : Lowering.Ops.mulHiU32 n
    (estimate + Lowering.Ops.mulHiU32 estimate ((0 - d) * estimate)) = quotient
  have value := congrArg BitVec.toNat quotient_is
  rw [mulHiU32_toNat, reciprocal] at value
  rw [value] at atMost atLeast
  have times : (quotient * d).toNat = quotient.toNat * d.toNat := by
    rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt atMost n.isLt)
  have rest : (n - quotient * d).toNat = n.toNat - quotient.toNat * d.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [times]; exact atMost)), times]
  obtain ⟨parts, less⟩ := correct_step (n := n) (d := d) (qr := (quotient, n - quotient * d))
    (count := 1) (by dsimp only; rw [rest]; omega) positive (by dsimp only; rw [rest]; omega)
  obtain ⟨parts, less⟩ := correct_step (count := 0) parts positive less
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv]
  exact (Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)).symm

end AMDGPU.Symbolic
