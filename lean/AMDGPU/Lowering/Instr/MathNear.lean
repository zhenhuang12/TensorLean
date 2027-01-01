import AMDGPU.Lowering.Instr.MathRowsSpec
import AMDGPU.Lowering.Instr.RoundOnce
import AMDGPU.Symbolic.MetaTheory.MathAccuracy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! How far the sequences of `MathRowsSpec` are from the functions. -/

namespace AMDGPU.Lowering.Rows

open AMDGPU.Reconstruct.Numerics Symbolic
open F32 (decode)

variable {target : AMDGPU.Target}

/-! ### Zeros and infinities -/

theorem code_infinity {x : Word} (h : decode x = .inf false) : x = 0x7f800000 :=
  BitVec.eq_of_toNat_eq (F32.code_of_decode.2 h)

theorem code_zero {x : Word} {s : Bool} (h : decode x = .finite s 0) : x = if s then 0x80000000 else 0 := by
  cases s with
  | false => exact code_injective h (by simp [F32.decode])
  | true => exact code_injective h (by simp [F32.decode])

theorem scale_infinity (power : Word) : F32.ldexp target 0x7f800000 power = 0x7f800000 := by
  have value : F32.scale 0x7f800000 power.toInt = 0x7f800000 := by rw [F32.scale, decode_pos_inf]
  rw [F32.ldexp, F32.withNaN_number (by rw [value, decode_pos_inf]; simp), value]

theorem scale_zero (s : Bool) (power : Word) :
    F32.ldexp target (if s then 0x80000000 else 0) power = if s then 0x80000000 else 0 := by
  have zero : decode (if s then 0x80000000 else 0) = .finite s 0 := by cases s <;> simp [F32.decode]
  have value : F32.scale (if s then 0x80000000 else 0) power.toInt = if s then 0x80000000 else 0 := by
    rw [F32.scale, zero]
    refine code_injective (s := s) (m := 0) ?_ zero
    rw [F32.decode_ofExact]
    simp [F32.rounded, F32.signed]
  rw [F32.ldexp, F32.withNaN_number (by rw [value, zero]; simp), value]

theorem less_small_zero (s : Bool) : F32.less (if s then 0x80000000 else 0) 0x00800000 = true := by
  have number : F32.number? (if s then 0x80000000 else 0) = some 0 := by cases s <;> simp [F32.number?, F32.decode, F32.signed]
  rw [less_number number least_normal]
  norm_num

theorem less_small_infinity : F32.less 0x7f800000 0x00800000 = false := by
  rw [F32.less, decode_pos_inf]
  simp [F32.decode, F32.lessValue]

/-! ### Roots -/

/-- An operand of the scaled instructions: normal, and the scale is `2 ^ (2 k)`. -/
theorem scaled_operand {x : Word} {v : ℚ} (number : F32.number? x = some v) (positive : 0 < v) :
    ∃ y : Word, F32.ldexp target x (if F32.less x 0x00800000 then 32 else 0) = y ∧
      ((F32.less x 0x00800000 = true ∧ F32.number? y = some (v * 2 ^ (32 : ℤ)) ∧ v < 2 ^ (-126 : ℤ) ∧ 2 ^ (-149 : ℤ) ≤ v) ∨
        (F32.less x 0x00800000 = false ∧ F32.number? y = some v ∧ 2 ^ (-126 : ℤ) ≤ v)) := by
  have holds := number_representable number
  refine ⟨_, rfl, ?_⟩
  rw [less_number number least_normal]
  by_cases small : v < 2 ^ (-126 : ℤ)
  · obtain ⟨n, k, short, low, -, value⟩ := holds
    rw [abs_of_pos positive] at value
    have one : 1 ≤ n := by
      by_contra none
      have : n = 0 := by omega
      simp [value, this] at positive
    have least : (2 : ℚ) ^ (k - 23) ≤ v := by
      rw [value]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast one)
    have bound : k ≤ -103 := by
      by_contra beyond
      have power : (2 : ℚ) ^ (-126 : ℤ) ≤ 2 ^ (k - 23) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    left
    simp only [small, decide_true, ite_true, true_and]
    refine ⟨ldexp_number (power := 32) number ?_, (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans least⟩
    refine ⟨n, k + 32, short, by omega, by omega, ?_⟩
    rw [show (32 : Word).toInt = 32 by decide, abs_of_pos (by positivity), value, mul_assoc, ← zpow_add₀ two_ne_zero]
    congr 2
    ring
  · right
    simp only [small, decide_false, Bool.false_eq_true, ite_false, true_and]
    refine ⟨?_, not_lt.mp small⟩
    have moved := ldexp_number (target := target) (power := 0) number (by
      rwa [show (0 : Word).toInt = 0 by decide, zpow_zero, mul_one])
    rwa [show (0 : Word).toInt = 0 by decide, zpow_zero, mul_one] at moved

/-- Scaling by at most `2 ^ 16` in either direction is exact far from the ends of the range. -/
theorem shift_number {a power : Word} {r : ℚ} (number : F32.number? a = some r) (low : 2 ^ (-80 : ℤ) ≤ |r|) (high : |r| ≤ 2 ^ (80 : ℤ))
    (small : |power.toInt| ≤ 16) : F32.number? (F32.ldexp target a power) = some (r * 2 ^ power.toInt) := by
  obtain ⟨n, k, short, least, most, value⟩ := number_representable number
  have one : 1 ≤ n := by
    by_contra none
    have : n = 0 := by omega
    rw [value, this] at low
    norm_num at low
  rw [abs_le] at small
  have above : k ≤ 104 := by
    by_contra beyond
    have power : (2 : ℚ) ^ (82 : ℤ) ≤ 2 ^ (k - 23) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := le_mul_of_one_le_left (show (0 : ℚ) ≤ 2 ^ (k - 23) by positivity) (show (1 : ℚ) ≤ n by exact_mod_cast one)
    rw [← value] at this
    have : (2 : ℚ) ^ (80 : ℤ) < 2 ^ (82 : ℤ) := by norm_num
    linarith
  have below : -105 ≤ k := by
    by_contra under
    have power : (2 : ℚ) ^ (k - 23) ≤ 2 ^ (-129 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have size : (n : ℚ) ≤ 2 ^ 24 := by exact_mod_cast short.le
    have : (n : ℚ) * 2 ^ (k - 23) ≤ 2 ^ 24 * 2 ^ (-129 : ℤ) := by gcongr
    rw [← value] at this
    norm_num at this low
    linarith
  refine ldexp_number number ⟨n, k + power.toInt, short, by omega, by omega, ?_⟩
  rw [abs_mul, value, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ power.toInt), mul_assoc, ← zpow_add₀ two_ne_zero]
  congr 2
  ring

/-- The error of an approximate root, on a normal operand. -/
theorem root_near {bits : Word} {exact : ℝ} (near : WithinUlp exact bits) (low : 2 ^ (-70 : ℤ) ≤ exact) (high : exact ≤ 2 ^ (70 : ℤ)) :
    ∃ r : ℚ, F32.number? bits = some r ∧ |(r : ℝ) - exact| ≤ 2 ^ (-23 : ℤ) * exact ∧ 2 ^ (-80 : ℤ) ≤ |r| ∧ |r| ≤ 2 ^ (80 : ℤ) := by
  have positive : 0 < exact := lt_of_lt_of_le (by positivity) low
  obtain ⟨r, number, -, relative⟩ := within_ulp_expected exact bits near positive.ne' (by
    rw [abs_of_pos positive]
    exact high.trans_lt (by norm_num))
  have close := relative (by
    rw [abs_of_pos positive, flushAbsolute]
    exact le_trans (by norm_num) low)
  rw [abs_of_pos positive, ulpRelative] at close
  refine ⟨r, number, close, ?_, ?_⟩
  · have := abs_le.mp close
    have : ((2 ^ (-80 : ℤ) : ℚ) : ℝ) ≤ ((|r| : ℚ) : ℝ) := by
      push_cast
      refine le_trans ?_ (le_abs_self (r : ℝ))
      norm_num at *
      linarith
    exact_mod_cast this
  · have := abs_le.mp close
    have : ((|r| : ℚ) : ℝ) ≤ ((2 ^ (80 : ℤ) : ℚ) : ℝ) := by
      push_cast
      rw [abs_le]
      norm_num at *
      constructor <;> linarith
    exact_mod_cast this

theorem sqrt_scale (v : ℝ) : Real.sqrt (v * 2 ^ (32 : ℤ)) = Real.sqrt v * 2 ^ (16 : ℤ) := by
  rw [Real.sqrt_mul' _ (by positivity), show (2 : ℝ) ^ (32 : ℤ) = (2 ^ (16 : ℤ)) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

theorem sqrt_range {v : ℝ} (low : 2 ^ (-126 : ℤ) ≤ v) (high : v ≤ 2 ^ (128 : ℤ)) :
    2 ^ (-63 : ℤ) ≤ Real.sqrt v ∧ Real.sqrt v ≤ 2 ^ (64 : ℤ) := by
  constructor
  · rw [Real.le_sqrt' (by positivity)]
    exact le_trans (by norm_num) low
  · rw [Real.sqrt_le_left (by positivity)]
    exact high.trans (by norm_num)

theorem number_high {bits : Word} {v : ℚ} (number : F32.number? bits = some v) (normal : 2 ^ (-126 : ℤ) ≤ v) :
    (2 : ℝ) ^ (-126 : ℤ) ≤ v ∧ (v : ℝ) ≤ 2 ^ (128 : ℤ) := by
  have positive : 0 < v := lt_of_lt_of_le (by positivity) normal
  have high := number?_lt number (by rwa [abs_of_pos positive])
  rw [abs_of_pos positive] at high
  have first := (Rat.cast_le (K := ℝ)).mpr normal
  have second := (Rat.cast_le (K := ℝ)).mpr high.le
  rw [Rat.cast_zpow, Rat.cast_ofNat] at first second
  exact ⟨first, second⟩

/-- Both roots: `f` of the scaled operand is `f` of the operand times `2 ^ (-j)`, and the last step multiplies by `2 ^ j`. -/
theorem scaled_root {op : ApproxOp} {back : Word} {f : ℝ → ℝ}
    (near : ∀ bits v, NormalValue bits v → 0 < v → WithinUlp (f ((v : ℚ) : ℝ)) (op.eval target bits)) (small : |back.toInt| ≤ 16)
    (range : ∀ v : ℝ, 2 ^ (-126 : ℤ) ≤ v → v ≤ 2 ^ (128 : ℤ) → 2 ^ (-70 : ℤ) ≤ f v ∧ f v ≤ 2 ^ (70 : ℤ))
    (scales : ∀ v : ℝ, 0 < v → f (v * 2 ^ (32 : ℤ)) * 2 ^ back.toInt = f v) {x : Word} {v : ℚ} (number : F32.number? x = some v)
    (positive : 0 < v) : NumberNear (scaledRoot target op back x) (f v) (2 ^ (-23 : ℤ) * f v) := by
  obtain ⟨y, code, ⟨test, value, less, least⟩ | ⟨test, value, normal⟩⟩ := scaled_operand (target := target) number positive
  · have normal : 2 ^ (-126 : ℤ) ≤ v * 2 ^ (32 : ℤ) := by
      calc (2 : ℚ) ^ (-126 : ℤ) ≤ 2 ^ (-149 : ℤ) * 2 ^ (32 : ℤ) := by norm_num
        _ ≤ _ := by gcongr
    obtain ⟨low, high⟩ := number_high value normal
    obtain ⟨least_, most⟩ := range _ low high
    obtain ⟨r, result, close, below, above⟩ := root_near (near y _
      ((normal_or_small value).1 (by rwa [abs_of_pos (by positivity)])) (by positivity)) least_ most
    refine ⟨r * 2 ^ back.toInt, ?_, ?_⟩
    · unfold scaledRoot
      simp only [code]
      simp only [test, ite_true]
      exact shift_number result below above small
    · have same := scales v (by exact_mod_cast positive)
      have scale : (0 : ℝ) < 2 ^ back.toInt := by positivity
      rw [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] at close
      rw [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat]
      rw [← same, ← sub_mul, abs_mul, abs_of_pos scale, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right close scale.le
  · obtain ⟨low, high⟩ := number_high value normal
    obtain ⟨least_, most⟩ := range _ low high
    obtain ⟨r, result, close, below, above⟩ := root_near (near y _
      ((normal_or_small value).1 (by rwa [abs_of_pos (by positivity)])) positive) least_ most
    refine ⟨r, ?_, close⟩
    unfold scaledRoot
    simp only [code]
    simp only [test, Bool.false_eq_true, ite_false]
    have := shift_number (target := target) (power := 0) result below above (by decide)
    rwa [show (0 : Word).toInt = 0 by decide, zpow_zero, mul_one] at this

theorem sqrt_near (roots : ApproximateRoot (device target)) (x : Word) : MathRow.sqrt.Near x (MathRow.sqrt.eval target x) := by
  refine ⟨fun v number positive => ?_, fun s zero => ?_, fun top => ?_⟩
  · refine scaled_root (op := .sqrt) (back := -16) (f := Real.sqrt) (fun bits v => roots.sqrt_normal bits v) (by decide) (fun v low high => ?_)
      (fun v above => ?_) number positive
    · obtain ⟨a, b⟩ := sqrt_range low high
      exact ⟨le_trans (by norm_num) a, b.trans (by norm_num)⟩
    · rw [sqrt_scale, show (-16 : Word).toInt = -16 by decide, mul_assoc, ← zpow_add₀ two_ne_zero]
      norm_num
  · rw [code_zero zero]
    change decode (scaledRoot target .sqrt (-16) _) = _
    simp only [scaledRoot, scale_zero, ApproxOp.eval]
    cases s with
    | false =>
      have := scale_zero (target := target) false (if F32.less 0 0x00800000 then -16 else 0)
      simp only [Bool.false_eq_true, ite_false] at this ⊢
      rw [roots.sqrt_examples.2.2.1, this]
      simp [F32.decode]
    | true =>
      have := scale_zero (target := target) true (if F32.less 0x80000000 0x00800000 then -16 else 0)
      simp only [ite_true] at this ⊢
      rw [roots.sqrt_examples.2.1, this]
      simp [F32.decode]
  · rw [code_infinity top]
    change decode (scaledRoot target .sqrt (-16) _) = _
    simp only [scaledRoot, scale_infinity, ApproxOp.eval, roots.sqrt_examples.2.2.2.2, decode_pos_inf]

theorem scale_infinity_of (s : Bool) (power : Word) {a : Word} (h : decode a = .inf s) : decode (F32.ldexp target a power) = .inf s := by
  rw [F32.ldexp, F32.decode_withNaN, F32.scale, h]
  exact h

theorem rsqrt_near (roots : ApproximateRoot (device target)) (x : Word) : MathRow.rsqrt.Near x (MathRow.rsqrt.eval target x) := by
  refine ⟨fun v number positive => ?_, fun s zero => ?_, fun top => ?_⟩
  · refine scaled_root (op := .rsq) (back := 16) (f := fun v => 1 / Real.sqrt v) (fun bits v => roots.rsq_normal bits v) (by decide) (fun v low high => ?_)
      (fun v above => ?_) number positive
    · obtain ⟨a, b⟩ := sqrt_range low high
      have positive : 0 < Real.sqrt v := lt_of_lt_of_le (by positivity) a
      constructor
      · rw [le_div_iff₀ positive]
        calc (2 : ℝ) ^ (-70 : ℤ) * Real.sqrt v ≤ 2 ^ (-70 : ℤ) * 2 ^ (64 : ℤ) := by gcongr
          _ ≤ 1 := by norm_num
      · rw [div_le_iff₀ positive]
        calc (1 : ℝ) ≤ 2 ^ (70 : ℤ) * 2 ^ (-63 : ℤ) := by norm_num
          _ ≤ _ := by gcongr
    · have : 0 < Real.sqrt v := Real.sqrt_pos.mpr above
      simp only [sqrt_scale, show (16 : Word).toInt = 16 by decide]
      field_simp
  · rw [code_zero zero]
    change decode (scaledRoot target .rsq 16 _) = _
    simp only [scaledRoot, scale_zero, ApproxOp.eval]
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [roots.rsq_examples.2.2.1]
      exact scale_infinity_of false _ decode_pos_inf
    | true =>
      simp only [ite_true]
      rw [roots.rsq_examples.2.1]
      exact scale_infinity_of true _ decode_neg_inf
  · rw [code_infinity top]
    change decode (scaledRoot target .rsq 16 _) = _
    have := scale_zero (target := target) false (if F32.less 0x7f800000 0x00800000 then 16 else 0)
    simp only [Bool.false_eq_true, ite_false] at this
    simp only [scaledRoot, scale_infinity, ApproxOp.eval, roots.rsq_examples.2.2.2.2, this]
    simp [F32.decode]

/-! ### Logarithms and `exp` -/

theorem log2_special (accurate : Approximate (device target)) (x : Word) :
    (∀ s, decode x = .finite s 0 → decode (log2Sequence target x) = .inf true) ∧
      (decode x = .inf false → decode (log2Sequence target x) = .inf false) := by
  have finite (big : Bool) : ∃ s m, decode (F32.negate target (if big then 0x42000000 else 0)) = .finite s m := by
    cases big with
    | true =>
      obtain ⟨s, m, value, -⟩ := F32.number?_eq_some (negate_number (target := target) number_32)
      exact ⟨s, m, value⟩
    | false =>
      obtain ⟨s, m, value, -⟩ := F32.number?_eq_some (negate_number (target := target) number_none)
      exact ⟨s, m, value⟩
  constructor
  · intro s zero
    rw [code_zero zero, log2Sequence]
    simp only [scale_zero, ApproxOp.eval]
    obtain ⟨t, m, value⟩ := finite (F32.less (if s then 0x80000000 else 0) 0x00800000)
    rw [F32.add_expected, value, show (device target).log2 (if s then 0x80000000 else 0) = 0xff800000 by
      cases s
      · exact accurate.log_examples.2.2.1
      · exact accurate.log_examples.2.1, decode_neg_inf]
    rfl
  · intro top
    rw [code_infinity top, log2Sequence]
    simp only [scale_infinity, ApproxOp.eval]
    obtain ⟨t, m, value⟩ := finite (F32.less 0x7f800000 0x00800000)
    rw [F32.add_expected, value, accurate.log_examples.2.2.2.2, decode_pos_inf]
    rfl

theorem ln2_infinity {a : Word} {s : Bool} (h : decode a = .inf s) : decode (F32.mul target ln2Code a) = .inf s := by
  rw [F32.mul_expected, h, show decode ln2Code = .finite false (11629080 / 2 ^ 24) by
    simp [ln2Code, F32.decode]
    norm_num]
  cases s <;> simp [F32.mulExpected]

theorem exp_near (accurate : Approximate (device target)) (x : Word) : MathRow.exp.Near x (MathRow.exp.eval target x) := by
  have special := exponential_special_expected target _ accurate x
  have product {s : Bool} (h : decode x = .inf s) :
      MathRow.exp.eval target x = exponential target (device target) x := by
    have value : decode (F32.mul target log2eCode x) ≠ .nan := by
      rw [F32.mul_expected, h, show log2eCode = log2e from rfl, decode_log2e]
      simp [F32.mulExpected]
    exact congrArg (device target).exp2 (mul_comm_of value)
  refine ⟨fun v number below small => exp_error accurate number below small, fun h => ?_, fun h => ?_⟩
  · rw [product h]
    exact special.1 h
  · rw [product h]
    exact special.2.1 h

/-! ### `tanh` -/

theorem tanh_derivative (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have positive := Real.cosh_pos x
  have quotient := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) positive.ne'
  have same : (Real.sinh / Real.cosh) = Real.tanh := funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [same] at quotient
  refine quotient.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- A function that is 0 at 0 and does not fall is not negative. -/
theorem rises {f f' : ℝ → ℝ} (zero : f 0 = 0) (derivative : ∀ x, HasDerivAt f (f' x) x) {x : ℝ} (positive : 0 ≤ x)
    (nonneg : ∀ y, 0 ≤ y → y ≤ x → 0 ≤ f' y) : 0 ≤ f x := by
  have rising : MonotoneOn f (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (fun y _ => (derivative y).continuousAt.continuousWithinAt)
      (fun y _ => (derivative y).differentiableAt.differentiableWithinAt) fun y inside => ?_
    rw [interior_Icc] at inside
    rw [(derivative y).deriv]
    exact nonneg y inside.1.le inside.2.le
  have := rising ⟨le_refl 0, positive⟩ ⟨positive, le_refl x⟩ positive
  rwa [zero] at this

theorem tanh_nonneg {x : ℝ} (positive : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr positive) (Real.cosh_pos x).le

theorem tanh_le_self {x : ℝ} (positive : 0 ≤ x) : Real.tanh x ≤ x := by
  have := rises (f := fun y => y - Real.tanh y) (f' := fun y => 1 - (1 - Real.tanh y ^ 2)) (by simp)
    (fun y => (hasDerivAt_id y).sub (tanh_derivative y)) positive fun y _ _ => by nlinarith [sq_nonneg (Real.tanh y)]
  simpa using this

theorem tanh_cubic {x : ℝ} (positive : 0 ≤ x) (small : x ≤ 1) :
    x - x ^ 3 / 3 ≤ Real.tanh x ∧ Real.tanh x ≤ x - x ^ 3 / 3 + 2 * x ^ 5 / 15 := by
  have cube (y : ℝ) : HasDerivAt (fun y : ℝ => y - y ^ 3 / 3) (1 - y ^ 2) y := by
    refine ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 3)).congr_deriv ?_
    norm_num
  have fifth (y : ℝ) : HasDerivAt (fun y : ℝ => 2 * y ^ 5 / 15) (2 * y ^ 4 / 3) y := by
    refine (((hasDerivAt_pow 5 y).const_mul 2).div_const 15).congr_deriv ?_
    norm_num
    ring
  have lower {x : ℝ} (positive : 0 ≤ x) : x - x ^ 3 / 3 ≤ Real.tanh x := by
    have := rises (f := fun y => Real.tanh y - (y - y ^ 3 / 3)) (f' := fun y => 1 - Real.tanh y ^ 2 - (1 - y ^ 2)) (by simp)
      (fun y => (tanh_derivative y).sub (cube y)) positive fun y above _ => by
        have := pow_le_pow_left₀ (tanh_nonneg above) (tanh_le_self above) 2
        linarith
    linarith
  refine ⟨lower positive, ?_⟩
  have := rises (f := fun y => (y - y ^ 3 / 3 + 2 * y ^ 5 / 15) - Real.tanh y)
    (f' := fun y => (1 - y ^ 2 + 2 * y ^ 4 / 3) - (1 - Real.tanh y ^ 2)) (by simp)
    (fun y => ((cube y).add (fifth y)).sub (tanh_derivative y)) positive fun y above below => by
      have least : 0 ≤ y - y ^ 3 / 3 := by
        have : y ^ 3 ≤ y := by
          calc y ^ 3 = y * (y * y) := by ring
            _ ≤ y * 1 := by gcongr; nlinarith
            _ = y := mul_one y
        linarith
      have := pow_le_pow_left₀ least (lower above) 2
      nlinarith [pow_nonneg above 6]
  linarith

theorem tanh_quotient (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq, show Real.exp (2 * x) = Real.exp x * Real.exp x by rw [two_mul, Real.exp_add], Real.exp_neg]
  have := Real.exp_pos x
  field_simp
  ring

theorem tanh_monotone {x y : ℝ} (below : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  rw [tanh_quotient, tanh_quotient]
  have := Real.exp_pos (2 * x)
  gcongr

theorem number_ten : F32.number? tenCode = some 10 := by
  simp [tenCode, F32.number?, F32.decode, F32.signed]
  norm_num

theorem number_fifth : F32.number? fifthCode = some (13421773 / 2 ^ 26) := by
  simp [fifthCode, F32.number?, F32.decode, F32.signed]
  norm_num

theorem number_minus_third : F32.number? minusThirdCode = some (-(11184811 / 2 ^ 25)) := by
  simp [minusThirdCode, F32.number?, F32.decode, F32.signed]
  norm_num

theorem number_minus_two : F32.number? minusTwoCode = some (-2) := by
  simp [minusTwoCode, F32.number?, F32.decode, F32.signed]
  norm_num

/-- The way for small magnitudes. -/
theorem low_near {a : Word} {m : ℚ} (number : F32.number? a = some m) (positive : 0 ≤ m) (small : m ≤ 13421773 / 2 ^ 26) :
    NumberNear (F32.mul target a (F32.fma target minusThirdCode (F32.mul target a a) 0x3f800000)) (Real.tanh m)
      (2 ^ (-12 : ℤ) * Real.tanh m + 2 ^ (-149 : ℤ)) := by
  have square : 0 ≤ m * m ∧ m * m ≤ 1 / 20 := ⟨by positivity, by norm_num at small; nlinarith⟩
  obtain ⟨q, nq, eq⟩ := (operation_error_expected target _ _ _ _ _ _ number number number_none).2.1 (noOverflow_of_le (by
    rw [abs_of_nonneg square.1]
    norm_num
    linarith))
  rw [abs_of_nonneg square.1, unit32, eta32] at eq
  have boundQ := abs_le.mp eq
  have qRange : -(2 ^ (-150 : ℤ)) ≤ q ∧ q ≤ 1 / 19 := by
    norm_num at boundQ ⊢
    constructor <;> linarith
  obtain ⟨c, nc, ec⟩ := (operation_error_expected target _ _ _ _ _ _ number_minus_third nq number?_one).2.2 (noOverflow_of_le (by
    rw [abs_le]
    norm_num at qRange ⊢
    constructor <;> linarith))
  have term : 0 ≤ -(11184811 / 2 ^ 25) * q + 1 := by norm_num at qRange ⊢; linarith
  rw [abs_of_nonneg term, unit32, eta32] at ec
  have boundC := abs_le.mp ec
  have cNear : |c - (1 - m * m / 3)| ≤ 2 ^ (-22 : ℤ) := by
    rw [abs_le]
    norm_num at boundQ boundC qRange ⊢
    constructor <;> linarith
  have cRange := abs_le.mp cNear
  have cPositive : 0 ≤ c ∧ c ≤ 2 := by
    norm_num at cRange
    constructor <;> linarith
  have product : 0 ≤ m * c := mul_nonneg positive cPositive.1
  obtain ⟨r, nr, er⟩ := (operation_error_expected target _ _ _ _ _ _ number nc number_none).2.1 (noOverflow_of_le (by
    rw [abs_of_nonneg product]
    norm_num at small ⊢
    nlinarith))
  rw [abs_of_nonneg product, unit32, eta32] at er
  refine ⟨r, nr, ?_⟩
  have near : |r - (m - m ^ 3 / 3)| ≤ 2 ^ (-21 : ℤ) * m + 2 ^ (-150 : ℤ) := by
    have split : r - (m - m ^ 3 / 3) = (r - m * c) + m * (c - (1 - m * m / 3)) := by ring
    have second : |m * (c - (1 - m * m / 3))| ≤ m * 2 ^ (-22 : ℤ) := by
      rw [abs_mul, abs_of_nonneg positive]
      gcongr
    have first : m * c ≤ m * 2 := by gcongr; exact cPositive.2
    rw [split]
    refine (abs_add_le _ _).trans ?_
    norm_num at er second ⊢
    linarith
  have near : |(r : ℝ) - ((m : ℝ) - (m : ℝ) ^ 3 / 3)| ≤ 2 ^ (-21 : ℤ) * (m : ℝ) + 2 ^ (-150 : ℤ) := by
    have := real_le near
    push_cast at this
    exact this
  have above : (0 : ℝ) ≤ m := by exact_mod_cast positive
  have small : (m : ℝ) ≤ 13421773 / 2 ^ 26 := by
    have := real_le small
    push_cast at this
    exact this
  obtain ⟨low, high⟩ := tanh_cubic above (small.trans (by norm_num))
  have fourth : (m : ℝ) ^ 4 ≤ 17 / 10000 := by
    calc (m : ℝ) ^ 4 ≤ (13421773 / 2 ^ 26) ^ 4 := by gcongr
      _ ≤ _ := by norm_num
  have fifth : 2 * (m : ℝ) ^ 5 / 15 ≤ 2 * (17 / 10000) / 15 * m := by
    have := mul_le_mul_of_nonneg_left fourth above
    nlinarith
  have third : (m : ℝ) ^ 3 / 3 ≤ m / 50 := by
    have : (m : ℝ) ^ 2 ≤ 6 / 100 := by
      calc (m : ℝ) ^ 2 ≤ (13421773 / 2 ^ 26) ^ 2 := by gcongr
        _ ≤ _ := by norm_num
    have := mul_le_mul_of_nonneg_left this above
    nlinarith
  rw [abs_le] at near ⊢
  norm_num at near ⊢
  constructor <;> linarith

/-- The way for large magnitudes. `y` is the magnitude limited to 10. -/
theorem high_near (accurate : Approximate (device target)) {a : Word} {y : ℚ} (number : F32.number? a = some y)
    (low : 1 / 5 ≤ y) (high : y ≤ 10) :
    NumberNear (F32.fma target minusTwoCode (ApproxOp.rcp.eval target (F32.add target (ApproxOp.exp.eval target
      (F32.mul target log2eCode (F32.add target a a))) 0x3f800000)) 0x3f800000) (Real.tanh y) (2 ^ (-15 : ℤ)) := by
  have double : F32.number? (F32.add target a a) = some (2 * y) := by
    obtain ⟨n, k, short, least, -, value⟩ := number_representable number
    rw [abs_of_nonneg (by linarith)] at value
    have one : 1 ≤ n := by
      by_contra none
      have : n = 0 := by omega
      rw [value, this] at low
      norm_num at low
    have most : k ≤ 27 := by
      by_contra beyond
      have power : (2 : ℚ) ^ (4 : ℤ) ≤ 2 ^ (k - 23) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have := le_mul_of_one_le_left (show (0 : ℚ) ≤ 2 ^ (k - 23) by positivity) (show (1 : ℚ) ≤ n by exact_mod_cast one)
      rw [← value] at this
      norm_num at power
      linarith
    have sum := (F32.finite_results_expected target _ _ _ _ _ _ number number number_none).1 (noOverflow_of_le (by
      rw [abs_of_nonneg (by linarith)]
      norm_num
      linarith))
    rw [sum, ← two_mul, round_of_representable]
    refine ⟨n, k + 1, short, by omega, by omega, ?_⟩
    rw [abs_of_nonneg (by linarith), value, show k + 1 - 23 = (k - 23) + 1 by ring, zpow_add₀ two_ne_zero, zpow_one]
    ring
  obtain ⟨e, ne, ee⟩ := exp_error accurate double (by linarith) (by
    rw [abs_of_nonneg (by linarith)]
    norm_num
    linarith)
  have yLow : (1 / 5 : ℝ) ≤ y := by
    have := real_le low
    push_cast at this
    exact this
  have yHigh : (y : ℝ) ≤ 10 := by exact_mod_cast high
  set E := Real.exp ((2 * y : ℚ) : ℝ) with hE
  have one : 1 ≤ E := Real.one_le_exp (by push_cast; linarith)
  have top : E ≤ 2 ^ (30 : ℕ) := by
    have : E ≤ Real.exp 20 := Real.exp_le_exp.mpr (by push_cast; linarith)
    have power : Real.exp 20 = Real.exp 1 ^ (20 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    have := Real.exp_one_lt_d9
    calc E ≤ Real.exp 1 ^ (20 : ℕ) := by rwa [← power]
      _ ≤ (2.7182818286 : ℝ) ^ (20 : ℕ) := by gcongr
      _ ≤ _ := by norm_num
  have eBound : |(e : ℝ) - E| ≤ 22 * 2 ^ (-22 : ℤ) * E := by
    refine ee.trans ?_
    have size : |((2 * y : ℚ) : ℝ)| ≤ 20 := by
      push_cast
      rw [abs_of_nonneg (by linarith)]
      linarith
    have : (|((2 * y : ℚ) : ℝ)| + 1) * 2 ^ (-22 : ℤ) * E ≤ 21 * 2 ^ (-22 : ℤ) * E := by gcongr; linarith
    norm_num at this ⊢
    linarith
  have eRange := abs_le.mp eBound
  have ePositive : (0 : ℝ) ≤ e := by norm_num at eRange; linarith
  have eTop : (e : ℝ) ≤ 2 ^ (31 : ℕ) := by norm_num at eRange top ⊢; linarith
  obtain ⟨s, ns, es⟩ := (operation_error_expected target _ _ _ _ _ _ ne number?_one number_none).1 (noOverflow_real (by
    push_cast
    rw [abs_of_nonneg (by linarith)]
    norm_num at eTop ⊢
    linarith))
  have es : |(s : ℝ) - (e + 1)| ≤ 2 ^ (-24 : ℤ) * ((e : ℝ) + 1) := by
    have : |(s : ℝ) - ((e + 1 : ℚ) : ℝ)| ≤ ((unit32 * |e + 1| : ℚ) : ℝ) := by exact_mod_cast es
    rw [unit32] at this
    push_cast at this
    rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (e : ℝ) + 1)] at this
  set D := E + 1 with hD
  have sNear : |(s : ℝ) - D| ≤ 2 ^ (-17 : ℤ) * D := by
    have := abs_le.mp es
    rw [abs_le]
    norm_num at this eRange ⊢
    constructor <;> linarith
  have sRange := abs_le.mp sNear
  have sLow : (1 : ℝ) ≤ s := by norm_num at sRange; linarith
  have sHigh : (s : ℝ) ≤ 2 ^ (32 : ℕ) := by norm_num at sRange top ⊢; linarith
  have sPositive : 0 < s := by have : (0 : ℝ) < s := by linarith
                               exact_mod_cast this
  have sNormal : 2 ^ (-126 : ℤ) ≤ |s| ∧ |s| ≤ 2 ^ (126 : ℤ) := by
    rw [abs_of_pos sPositive]
    constructor
    · exact le_trans (by norm_num) (show (1 : ℚ) ≤ s by exact_mod_cast sLow)
    · exact le_trans (show s ≤ 2 ^ (32 : ℕ) by exact_mod_cast sHigh) (by norm_num)
  obtain ⟨q, nq, -, eq⟩ := (rcp_expected _ accurate _ _ ns).1 sNormal.1
  have eq := eq sNormal.2
  have sPos : (0 : ℝ) < s := by linarith
  have dPos : 0 < D := by linarith
  rw [abs_of_pos (one_div_pos.mpr sPos), ulpRelative] at eq
  have inverse : |1 / (s : ℝ) - 1 / D| ≤ 2 ^ (-17 : ℤ) := by
    have split : 1 / (s : ℝ) - 1 / D = (D - s) / (s * D) := by field_simp
    rw [split, abs_div, abs_of_pos (by positivity : 0 < (s : ℝ) * D), div_le_iff₀ (by positivity), abs_sub_comm]
    refine sNear.trans ?_
    gcongr
    exact le_mul_of_one_le_left dPos.le sLow
  have small : 1 / (s : ℝ) ≤ 1 := by rw [div_le_one sPos]; exact sLow
  have half : 0 < 1 / D ∧ 1 / D ≤ 1 / 2 := ⟨by positivity, by gcongr; linarith⟩
  have qNear : |(q : ℝ) - 1 / D| ≤ 2 ^ (-17 : ℤ) + 2 ^ (-23 : ℤ) := by
    have := abs_sub_le (q : ℝ) (1 / s) (1 / D)
    have : 2 ^ (-23 : ℤ) * (1 / (s : ℝ)) ≤ 2 ^ (-23 : ℤ) * 1 := by gcongr
    linarith
  have qRange := abs_le.mp qNear
  have size : |-2 * (q : ℝ) + 1| ≤ 2 := by
    rw [abs_le]
    generalize 1 / D = part at qRange half
    norm_num at qRange ⊢
    constructor <;> linarith
  obtain ⟨t, nt, et⟩ := (operation_error_expected target _ _ _ _ _ _ number_minus_two nq number?_one).2.2 (noOverflow_real (by
    push_cast
    exact size.trans (by norm_num)))
  have et : |(t : ℝ) - (-2 * q + 1)| ≤ 2 ^ (-24 : ℤ) * |-2 * (q : ℝ) + 1| + 2 ^ (-150 : ℤ) := by
    have := real_close et
    rw [unit32, eta32] at this
    push_cast at this
    exact this
  refine ⟨t, nt, ?_⟩
  have formula : Real.tanh y = 1 - 2 * (1 / D) := by
    rw [tanh_quotient, hD, hE]
    push_cast
    ring
  rw [formula]
  have first := abs_le.mp (et.trans (add_le_add_left (mul_le_mul_of_nonneg_left size (by positivity)) _))
  rw [abs_le]
  norm_num at first qRange ⊢
  constructor <;> linarith

theorem fifth_tanh {x : ℝ} (above : 13421773 / 2 ^ 26 ≤ x) : 19 / 100 ≤ Real.tanh x := by
  refine le_trans ?_ (tanh_monotone above)
  refine le_trans ?_ (tanh_cubic (by norm_num) (by norm_num)).1
  norm_num

theorem ten_tanh {x : ℝ} (above : 10 ≤ x) : |Real.tanh x - Real.tanh 10| ≤ 2 ^ (-20 : ℤ) ∧ |1 - Real.tanh 10| ≤ 2 ^ (-20 : ℤ) := by
  have power : (2 : ℝ) ^ (21 : ℕ) ≤ Real.exp (2 * 10) := by
    have : (2 : ℝ) * 10 = ((20 : ℕ) : ℝ) * 1 := by norm_num
    rw [this, Real.exp_nat_mul]
    have := Real.exp_one_gt_d9
    calc (2 : ℝ) ^ (21 : ℕ) ≤ (2.7182818283 : ℝ) ^ (20 : ℕ) := by norm_num
      _ ≤ _ := by gcongr
  have close : 1 - Real.tanh 10 ≤ 2 ^ (-20 : ℤ) := by
    rw [tanh_quotient, sub_sub_cancel, div_le_iff₀ (by positivity)]
    norm_num at power ⊢
    linarith
  have below := Real.tanh_lt_one x
  have := tanh_monotone above
  have last := Real.tanh_lt_one 10
  exact ⟨by rw [abs_of_nonneg (by linarith)]; linarith, by rwa [abs_of_nonneg (by linarith)]⟩

/-- The magnitude of the result, for every finite magnitude. -/
theorem magnitude_near (accurate : Approximate (device target)) {a : Word} {m : ℚ} (number : F32.number? a = some m) (positive : 0 ≤ m) :
    NumberNear (tanhMagnitude target a) (Real.tanh m) (2 ^ (-12 : ℤ) * Real.tanh m + 2 ^ (-149 : ℤ)) := by
  unfold tanhMagnitude
  simp only [less_number number_fifth number, less_number number number_ten]
  by_cases large : 13421773 / 2 ^ 26 < m
  · have big : (13421773 / 2 ^ 26 : ℝ) ≤ m := by
      have := real_le large.le
      push_cast at this
      exact this
    have least := fifth_tanh big
    simp only [large, decide_true, ite_true]
    by_cases inside : m < 10
    · simp only [inside, decide_true, ite_true]
      obtain ⟨r, value, near⟩ := high_near accurate number (le_trans (by norm_num) large.le) inside.le
      refine ⟨r, value, near.trans ?_⟩
      norm_num
      linarith
    · simp only [inside, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨r, value, near⟩ := high_near accurate number_ten (by norm_num) le_rfl
      refine ⟨r, value, ?_⟩
      have beyond : (10 : ℝ) ≤ m := by exact_mod_cast not_lt.mp inside
      have := (ten_tanh beyond).1
      have total := abs_sub_le (r : ℝ) (Real.tanh 10) (Real.tanh m)
      rw [abs_sub_comm (Real.tanh 10)] at total
      rw [show ((10 : ℚ) : ℝ) = 10 by norm_num] at near
      norm_num at *
      linarith
  · simp only [large, decide_false, Bool.false_eq_true, ite_false]
    exact low_near number positive (not_lt.mp large)

theorem infinity_near (accurate : Approximate (device target)) : NumberNear (tanhMagnitude target 0x7f800000) 1 (2 ^ (-13 : ℤ)) := by
  have first : F32.less 0x7f800000 tenCode = false := by simp [F32.less, tenCode, F32.decode, F32.lessValue]
  have second : F32.less fifthCode 0x7f800000 = true := by simp [F32.less, fifthCode, F32.decode, F32.lessValue]
  unfold tanhMagnitude
  simp only [first, second, Bool.false_eq_true, ite_false, ite_true]
  obtain ⟨r, value, near⟩ := high_near accurate number_ten (by norm_num) le_rfl
  refine ⟨r, value, ?_⟩
  have := (ten_tanh le_rfl).2
  have total := abs_sub_le (r : ℝ) (Real.tanh 10) 1
  rw [abs_sub_comm (Real.tanh 10)] at total
  rw [show ((10 : ℚ) : ℝ) = 10 by norm_num] at near
  norm_num at *
  linarith

/-- `v_bfi_b32` puts the sign of the operand on the magnitude of the result. -/
theorem bfi_takes_sign (value x : Word) : VOp3.bfi.eval 0x7fffffff value x = (0x7fffffff &&& value) ||| (0x80000000 &&& x) := by
  change (0x7fffffff &&& value) ||| (~~~0x7fffffff &&& x) = _
  rfl

theorem signed_near {value x : Word} {exact bound : ℝ} (near : NumberNear value exact bound) (positive : 0 ≤ exact) :
    NumberNear (VOp3.bfi.eval 0x7fffffff value x) (if x.getLsbD 31 then -exact else exact) bound := by
  obtain ⟨r, number, close⟩ := near
  obtain ⟨s, m, decoded, rfl⟩ := F32.number?_eq_some number
  have nonneg := (F32.finite_nonneg decoded).1
  have magnitude : decode (0x7fffffff &&& value) = .finite false m := by rw [decode_magnitude, decoded]; rfl
  have result := (F32.decode_sign (0x7fffffff &&& value) x).2.2 m magnitude
  rw [← bfi_takes_sign] at result
  have real : (0 : ℝ) ≤ m := by exact_mod_cast nonneg
  have side : |(m : ℝ) - exact| ≤ bound := by
    refine le_trans ?_ close
    cases s with
    | false => simp [F32.signed]
    | true =>
      simp only [F32.signed, ite_true]
      push_cast
      rw [abs_le]
      have := neg_abs_le (-(m : ℝ) - exact)
      rw [abs_of_nonpos (by linarith : -(m : ℝ) - exact ≤ 0)]
      constructor <;> linarith
  refine ⟨F32.signed (x.getLsbD 31) m, by rw [F32.number?, result], ?_⟩
  cases x.getLsbD 31 with
  | false => simpa [F32.signed] using side
  | true =>
    simp only [F32.signed, ite_true]
    push_cast
    rw [← abs_neg]
    convert side using 2
    ring

theorem tanh_near (accurate : Approximate (device target)) (x : Word) : MathRow.tanh.Near x (MathRow.tanh.eval target x) := by
  refine ⟨fun v number => ?_, fun s top => ?_, fun nan => ?_⟩
  · obtain ⟨s, m, decoded, rfl⟩ := F32.number?_eq_some number
    have nonneg := (F32.finite_nonneg decoded).1
    have real : (0 : ℝ) ≤ m := by exact_mod_cast nonneg
    have magnitude : F32.number? (0x7fffffff &&& x) = some m := by
      rw [F32.number?, decode_magnitude, decoded]
      simp [magnitudeValue, F32.signed]
    have sign : x.getLsbD 31 = s := by
      rw [F32.decode_eq_fields] at decoded
      split_ifs at decoded
      all_goals simp only [Value.finite.injEq] at decoded
      all_goals exact decoded.1
    obtain ⟨r, value, close⟩ := signed_near (x := x) (magnitude_near accurate magnitude nonneg) (tanh_nonneg real)
    have same : (if x.getLsbD 31 then -Real.tanh m else Real.tanh m) = Real.tanh ((F32.signed s m : ℚ) : ℝ) := by
      rw [sign]
      cases s <;> simp [F32.signed]
    rw [same] at close
    refine ⟨r, value, close.trans ?_⟩
    have size : |Real.tanh ((F32.signed s m : ℚ) : ℝ)| = Real.tanh m := by
      rw [← same]
      split_ifs
      · rw [abs_neg, abs_of_nonneg (tanh_nonneg real)]
      · exact abs_of_nonneg (tanh_nonneg real)
    rw [size]
    norm_num
  · have magnitude : (0x7fffffff &&& x : Word) = 0x7f800000 := code_infinity (by rw [decode_magnitude, top]; rfl)
    have near := signed_near (x := x) (infinity_near accurate) zero_le_one
    rw [F32.sign_of_inf top] at near
    obtain ⟨r, value, close⟩ := near
    change NumberNear (VOp3.bfi.eval 0x7fffffff (tanhMagnitude target (0x7fffffff &&& x)) x) _ _
    rw [magnitude]
    exact ⟨r, value, close.trans (by norm_num)⟩
  · have magnitude : decode (0x7fffffff &&& x) = .nan := by rw [decode_magnitude, nan]; rfl
    have low : decode (tanhMagnitude target (0x7fffffff &&& x)) = .nan := by
      have test : F32.less fifthCode (0x7fffffff &&& x) = false := by
        rw [F32.less, magnitude]
        cases decode fifthCode <;> rfl
      unfold tanhMagnitude
      simp only [test, Bool.false_eq_true, ite_false]
      rw [F32.mul_expected, magnitude]
      rfl
    change decode (VOp3.bfi.eval 0x7fffffff (tanhMagnitude target (0x7fffffff &&& x)) x) = _
    rw [bfi_takes_sign]
    exact (F32.decode_sign _ x).1 (by rw [decode_magnitude, low]; rfl)

theorem math_near_expected : MathNearExpected := by
  intro target accurate roots op x
  cases op with
  | exp => exact exp_near accurate x
  | log2 =>
    exact ⟨fun v number positive => log2_error accurate number positive, (log2_special accurate x).1, (log2_special accurate x).2⟩
  | log =>
    exact ⟨fun v number positive => log_error accurate number positive,
      fun s zero => ln2_infinity ((log2_special accurate x).1 s zero), fun top => ln2_infinity ((log2_special accurate x).2 top)⟩
  | sqrt => exact sqrt_near roots x
  | rsqrt => exact rsqrt_near roots x
  | tanh => exact tanh_near accurate x

end AMDGPU.Lowering.Rows
