import AMDGPU.Reconstruct.Numerics.Exponential
import AMDGPU.Semantics.FloatOps
import AMDGPU.Symbolic.MetaTheory.ValueEval

/-! The numbers that instructions compute from finite registers. -/

namespace AMDGPU.Symbolic

open Reconstruct.Numerics Spec.Numerics

variable {target : AMDGPU.Target} {a b c : Word} {x y z : ℚ}

/-- The code of `-∞`. -/
def bottom : Word := 0xff800000

theorem decode_bottom : F32.decode bottom = .inf true := decode_neg_inf

theorem decode_of_number (h : F32.number? a = some x) : ∃ negative magnitude,
    F32.decode a = .finite negative magnitude ∧ F32.signed negative magnitude = x := by
  unfold F32.number? at h
  split at h
  · exact ⟨_, _, ‹_›, Option.some.inj h⟩
  · cases h

theorem number_not_nan (h : F32.number? a = some x) : F32.isNaN a = false := by
  obtain ⟨_, _, decoded, -⟩ := decode_of_number h
  simp [F32.isNaN, decoded]

theorem number_congr (same : F32.decode a = F32.decode b) : F32.number? a = F32.number? b := by
  unfold F32.number?
  rw [same]

theorem less_number (ha : F32.number? a = some x) (hb : F32.number? b = some y) : F32.less a b = decide (x < y) := by
  obtain ⟨_, _, da, rfl⟩ := decode_of_number ha
  obtain ⟨_, _, db, rfl⟩ := decode_of_number hb
  simp [F32.less, da, db, F32.lessValue]

theorem maxValue_number (ha : F32.number? a = some x) (hb : F32.number? b = some y) :
    F32.number? (F32.maxValue a b) = some (max x y) := by
  have na := number_not_nan ha
  have nb := number_not_nan hb
  simp only [F32.maxValue, F32.isSignaling, na, nb, Bool.false_and, Bool.false_eq_true, ite_false]
  split
  · rename_i zeros
    rw [Bool.and_eq_true] at zeros
    have zero {w : Word} {q : ℚ} (h : F32.number? w = some q) (z : F32.isZero w = true) : q = 0 := by
      have value := isZero_exact z
      obtain ⟨_, _, dw, rfl⟩ := decode_of_number h
      simp only [Exact.ofBits, dw, Exact.ofValue, Exact.finite.injEq] at value
      exact_mod_cast value
    rw [zero ha zeros.1, zero hb zeros.2] at *
    split <;> simp [ha, hb]
  · rw [less_number ha hb]
    by_cases lt : x < y
    · simp [lt, hb, lt.le]
    · simp [lt, ha, not_lt.mp lt]

theorem max_number (ha : F32.number? a = some x) (hb : F32.number? b = some y) :
    F32.number? (F32.max target a b) = some (max x y) :=
  (number_congr (F32.decode_withNaN ..)).trans (maxValue_number ha hb)

theorem max3_number (ha : F32.number? a = some x) (hb : F32.number? b = some y) (hc : F32.number? c = some z) :
    F32.number? (F32.max3 target a b c) = some (max (max x y) z) :=
  (number_congr (F32.decode_withNaN ..)).trans (maxValue_number (maxValue_number ha hb) hc)

/-- `-∞` does not change a maximum. -/
theorem max3_bottom (ha : F32.number? a = some x) (hb : F32.number? b = some y) :
    F32.number? (F32.max3 target a b bottom) = some (max x y) := by
  refine (number_congr (F32.decode_withNaN ..)).trans ?_
  have h := maxValue_number ha hb
  obtain ⟨_, _, decoded, -⟩ := decode_of_number h
  have nan : F32.isNaN bottom = false := by simp [F32.isNaN, decode_bottom]
  have zero : F32.isZero bottom = false := by decide
  have less : F32.less (F32.maxValue a b) bottom = false := by
    simp [F32.less, decoded, decode_bottom, F32.lessValue]
  generalize F32.maxValue a b = m at *
  simp [F32.maxValue, F32.isSignaling, number_not_nan h, nan, zero, less, h]

theorem negate_number (ha : F32.number? a = some x) : F32.number? (F32.negate target a) = some (-x) := by
  obtain ⟨_, _, da, rfl⟩ := decode_of_number ha
  have value := neg_exact target a
  simp only [Exact.ofBits, da, Exact.ofValue, Exact.neg] at value
  unfold F32.number?
  split
  · rename_i decoded
    simp only [decoded, Exact.ofValue, Exact.finite.injEq] at value
    exact congrArg some (by exact_mod_cast value)
  · rename_i other
    cases h : F32.decode (F32.negate target a) with
    | finite s m => exact absurd h (other s m)
    | nan => simp [h, Exact.ofValue] at value
    | inf s => simp [h, Exact.ofValue] at value

/-- No number equals `-∞`. -/
theorem equal_bottom (ha : F32.number? a = some x) : F32.equal bottom a = false := by
  obtain ⟨_, _, da, -⟩ := decode_of_number ha
  simp [F32.equal, F32.less, da, decode_bottom, F32.lessValue]

theorem mul_comm_of (number : F32.decode (F32.mul target a b) ≠ .nan) : F32.mul target a b = F32.mul target b a := by
  have comm : F32.exactMul (F32.decode a) (F32.decode b) = F32.exactMul (F32.decode b) (F32.decode a) := by
    cases F32.decode a <;> cases F32.decode b <;> simp [F32.exactMul, Bool.xor_comm, mul_comm]
  rw [F32.decode_mul] at number
  rw [F32.mul, F32.mul, F32.withNaN_number number, F32.withNaN_number (by rwa [← comm]), comm]

/-- `(-∞ - m) * log₂ e` gives the weight 0. -/
theorem bottom_weight (accurate : Approximate (device target)) (ha : F32.number? a = some x) :
    F32.number? ((device target).exp2 (F32.mul target log2e (F32.add target bottom a))) = some 0 := by
  obtain ⟨_, _, da, -⟩ := decode_of_number ha
  have sum : F32.decode (F32.add target bottom a) = .inf true := by
    rw [F32.add_expected, da, decode_bottom]
    rfl
  have product : F32.decode (F32.mul target log2e (F32.add target bottom a)) = .inf true := by
    rw [F32.mul_expected, sum, decode_log2e]
    simp [F32.mulExpected]
  rw [mul_comm_of (by rw [product]; simp)]
  have weight := (exponential_special_expected target _ accurate _).1 sum
  rw [exponential] at weight
  rw [F32.number?, weight]
  simp [F32.signed]

/-- The weight of a finite score. -/
theorem weight_number (accurate : Approximate (device target)) (ha : F32.number? a = some x) (below : x ≤ 88)
    (small : |x| ≤ 2 ^ (20 : ℕ)) :
    ∃ r : ℚ, F32.number? ((device target).exp2 (F32.mul target log2e a)) = some r ∧
      |(r : ℝ) - Real.exp x| ≤ (|(x : ℝ)| + 1) * 2 ^ (-22 : ℤ) * Real.exp x + 2 ^ (-126 : ℤ) := by
  have finite : F32.decode (F32.mul target log2e a) ≠ .nan := by
    obtain ⟨_, _, da, -⟩ := decode_of_number ha
    rw [F32.mul_expected, da, decode_log2e]
    simp only [F32.mulExpected, F32.rounded]
    split <;> [skip; split] <;> simp
  rw [mul_comm_of finite]
  exact exponential_expected target _ accurate a x ha below small

end AMDGPU.Symbolic
