import AMDGPU.Reconstruct.Numerics.Approximate
import AMDGPU.Reconstruct.Numerics.Division
import AMDGPU.Symbolic.MetaTheory.Numbers
import AMDGPU.Symbolic.ReadExp

/-!
How far the compiled exponential, logarithm and quotient are from the real functions, if the approximate
instructions are as accurate as documented. The logarithm covers every positive operand: the compiled code scales
a denormal one by `2 ^ 32` and subtracts 32 from the result.
-/

namespace AMDGPU.Symbolic

open Reconstruct.Numerics Spec.Numerics

variable {target : AMDGPU.Target}

/-- Scaling by a power of two is exact where the format holds the result. -/
theorem ldexp_number {a power : Word} {x : ℚ} (number : F32.number? a = some x)
    (holds : Representable |x * 2 ^ power.toInt|) :
    F32.number? (F32.ldexp target a power) = some (x * 2 ^ power.toInt) := by
  obtain ⟨negative, magnitude, decoded, rfl⟩ := decode_of_number number
  have result : F32.decode (F32.ldexp target a power) =
      F32.rounded (F32.signed negative magnitude * 2 ^ power.toInt) negative := by
    unfold F32.ldexp F32.scale
    rw [F32.decode_withNaN, decoded]
    exact F32.decode_ofExact _ _
  have fixed := round_of_representable holds
  rw [F32.number?_of_rounded result (by rw [F32.noOverflow_expected, fixed]; exact holds.le_max), fixed]

theorem number_representable {a : Word} {x : ℚ} (number : F32.number? a = some x) : Representable |x| := by
  obtain ⟨negative, magnitude, decoded, rfl⟩ := decode_of_number number
  have holds := decode_holds a
  rw [decoded] at holds
  rwa [abs_signed (Representable.nonneg holds)]

theorem least_normal : F32.number? (0x00800000 : Word) = some (2 ^ (-126 : ℤ)) := by
  simp [F32.number?, F32.decode, F32.signed]
  norm_num

theorem number_32 : F32.number? (0x42000000 : Word) = some 32 := by
  simp [F32.number?, F32.decode, F32.signed]
  norm_num

theorem number_none : F32.number? (0 : Word) = some 0 := by
  simp [F32.number?, F32.decode, F32.signed]

theorem number_ln2 : F32.number? ln2Code = some (11629080 / 2 ^ 24) := by
  simp [ln2Code, F32.number?, F32.decode, F32.signed]
  norm_num

theorem logb_power (k : ℤ) : Real.logb 2 ((2 : ℝ) ^ k) = k := by
  rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]

theorem real_le {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := by exact_mod_cast h

/-- A relative and an absolute error read in the real numbers. -/
theorem real_close {x y rel gap : ℚ} (h : |x - y| ≤ rel * |y| + gap) :
    |(x : ℝ) - y| ≤ rel * |(y : ℝ)| + gap := by
  exact_mod_cast h

/-- The logarithm of a positive binary32 number. -/
theorem logb_range {x : ℚ} (positive : 0 < x) (holds : Representable |x|) :
    -149 ≤ Real.logb 2 x ∧ Real.logb 2 x ≤ 128 := by
  have above : (0 : ℝ) < x := by exact_mod_cast positive
  have high : x ≤ 2 ^ (128 : ℤ) := by
    have := holds.le_max
    rw [abs_of_pos positive, F32.maxFinite_eq] at this
    exact this.trans (by norm_num)
  have low : 2 ^ (-149 : ℤ) ≤ x := by
    obtain ⟨n, k, -, least, -, value⟩ := holds
    rw [abs_of_pos positive] at value
    have one : 1 ≤ n := by
      by_contra none
      have : n = 0 := by omega
      simp [value, this] at positive
    have power : (2 : ℚ) ^ (-149 : ℤ) ≤ 2 ^ (k - 23) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [value]
    calc (2 : ℚ) ^ (-149 : ℤ) ≤ 1 * 2 ^ (k - 23) := by rwa [one_mul]
      _ ≤ _ := by gcongr; exact_mod_cast one
  constructor
  · have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
      (show (2 : ℝ) ^ (-149 : ℤ) ≤ x by have := real_le low; push_cast at this; exact this)
    rwa [logb_power, Int.cast_neg, Int.cast_ofNat] at this
  · have := Real.logb_le_logb_of_le (b := 2) (by norm_num) above
      (show (x : ℝ) ≤ 2 ^ (128 : ℤ) by have := real_le high; push_cast at this; exact this.trans (by norm_num))
    rwa [logb_power, Int.cast_ofNat] at this

theorem noOverflow_real {x : ℚ} (h : |(x : ℝ)| ≤ 2 ^ (127 : ℤ)) : F32.NoOverflow x :=
  noOverflow_of_le (by exact_mod_cast h)

/-- The compiled `log₂ x` for every positive number. -/
theorem log2_error (accurate : Approximate (device target)) {a : Word} {x : ℚ}
    (number : F32.number? a = some x) (positive : 0 < x) :
    ∃ r : ℚ, F32.number? (log2Sequence target a) = some r ∧
      |(r : ℝ) - Real.logb 2 x| ≤ 2 ^ (-22 : ℤ) * |Real.logb 2 x| + 2 ^ (-125 : ℤ) := by
  have holds := number_representable number
  obtain ⟨least, most⟩ := logb_range positive holds
  have above : (0 : ℝ) < x := by exact_mod_cast positive
  unfold log2Sequence
  rw [less_number number least_normal]
  by_cases small : x < 2 ^ (-126 : ℤ)
  · simp only [small, decide_true, ite_true]
    have power : (32 : Word).toInt = 32 := by decide
    have scaled : Representable |x * 2 ^ (32 : Word).toInt| := by
      obtain ⟨n, k, short, low, -, value⟩ := holds
      rw [power, abs_mul, value, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ (32 : ℤ))]
      rw [abs_of_pos positive] at value
      have one : 1 ≤ n := by
        by_contra none
        have : n = 0 := by omega
        simp [value, this] at positive
      have bound : k ≤ -103 := by
        by_contra over
        have power : (2 : ℚ) ^ (-126 : ℤ) ≤ 2 ^ (k - 23) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have : (1 : ℚ) ≤ n := by exact_mod_cast one
        have := le_mul_of_one_le_left (show (0 : ℚ) ≤ 2 ^ (k - 23) by positivity) this
        linarith
      refine ⟨n, k + 32, short, by omega, by omega, ?_⟩
      rw [mul_assoc, ← zpow_add₀ two_ne_zero]
      congr 2
      ring
    have moved := ldexp_number (target := target) number scaled
    have least' : 2 ^ (-149 : ℤ) ≤ x := by
      by_contra below
      push Not at below
      have := Real.logb_lt_logb (b := 2) (by norm_num) above
        (show (x : ℝ) < 2 ^ (-149 : ℤ) by have := (Rat.cast_lt (K := ℝ)).mpr below; push_cast at this; exact this)
      rw [logb_power] at this
      push_cast at this
      linarith
    rw [power] at moved
    have normal : 2 ^ (-126 : ℤ) ≤ x * 2 ^ (32 : ℤ) := by
      calc (2 : ℚ) ^ (-126 : ℤ) ≤ 2 ^ (-149 : ℤ) * 2 ^ (32 : ℤ) := by norm_num
        _ ≤ _ := by gcongr
    obtain ⟨g, ng, cg⟩ := (log_expected _ accurate _ _ moved).1 normal
    have shifted : Real.logb 2 ((x * 2 ^ (32 : ℤ) : ℚ) : ℝ) = Real.logb 2 x + 32 := by
      rw [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat, Real.logb_mul above.ne' (by positivity), logb_power]
      norm_num
    rw [shifted] at cg
    have most' : Real.logb 2 x ≤ -126 := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) above
        (show (x : ℝ) ≤ 2 ^ (-126 : ℤ) by have := real_le small.le; push_cast at this; exact this)
      rw [logb_power] at this
      push_cast at this
      exact this
    set L := Real.logb 2 x
    have cg : |(g : ℝ) - (L + 32)| ≤ 2 ^ (-23 : ℤ) * (-L - 32) + 2 ^ (-126 : ℤ) := by
      rw [abs_of_nonpos (by linarith : L + 32 ≤ 0)] at cg
      refine cg.trans (le_of_eq ?_)
      simp only [ulpRelative, flushAbsolute]
      ring
    have size : |(g : ℝ) + -32| ≤ 200 := by
      have := abs_le.mp cg
      rw [abs_le]
      norm_num at this ⊢
      constructor <;> linarith
    obtain ⟨h, nh, ch⟩ := (operation_error_expected target _ _ _ _ _ _ ng
      (negate_number (target := target) number_32) number_none).1
        (noOverflow_real (by push_cast; exact size.trans (by norm_num)))
    refine ⟨h, nh, ?_⟩
    have ch : |(h : ℝ) - (g + -32)| ≤ 2 ^ (-24 : ℤ) * |(g : ℝ) + -32| := by
      have := real_close (rel := unit32) (gap := 0) (x := h) (y := g + -32) (by rwa [add_zero])
      rw [unit32] at this
      push_cast at this
      rwa [add_zero] at this
    have total := abs_sub_le (h : ℝ) (g + -32) L
    have near : |(g : ℝ) + -32 - L| ≤ 2 ^ (-23 : ℤ) * (-L - 32) + 2 ^ (-126 : ℤ) := by
      rwa [show (g : ℝ) + -32 - L = g - (L + 32) by ring]
    have part : |(g : ℝ) + -32| ≤ -L + (2 ^ (-23 : ℤ) * (-L - 32) + 2 ^ (-126 : ℤ)) := by
      have := abs_sub_abs_le_abs_sub ((g : ℝ) + -32) L
      rw [abs_of_nonpos (by linarith : L ≤ 0)] at this
      linarith
    rw [abs_of_nonpos (by linarith : L ≤ 0)]
    norm_num at *
    linarith
  · simp only [small, decide_false, Bool.false_eq_true, ite_false]
    have power : (0 : Word).toInt = 0 := by decide
    have moved := ldexp_number (target := target) (power := 0) number (by rwa [power, zpow_zero, mul_one])
    rw [power, zpow_zero, mul_one] at moved
    obtain ⟨g, ng, cg⟩ := (log_expected _ accurate _ _ moved).1 (not_lt.mp small)
    have cg : |(g : ℝ) - Real.logb 2 x| ≤ 2 ^ (-23 : ℤ) * |Real.logb 2 x| + 2 ^ (-126 : ℤ) := cg
    have size : |(g : ℝ)| ≤ 200 := by
      have := abs_sub_abs_le_abs_sub (g : ℝ) (Real.logb 2 x)
      have : |Real.logb 2 (x : ℝ)| ≤ 149 := abs_le.mpr ⟨least, by linarith⟩
      norm_num at *
      linarith
    have sum := (F32.finite_results_expected target _ _ _ _ _ _ ng
      (negate_number (target := target) number_none) number_none).1
        (noOverflow_real (by push_cast; rw [neg_zero, add_zero]; exact size.trans (by norm_num)))
    rw [neg_zero, add_zero, round_number ng] at sum
    refine ⟨g, sum, cg.trans ?_⟩
    gcongr <;> norm_num

/-- Every rounding from `log₂ x` to `ln x + m`. The first two hypotheses are vacuous for a term without `m`. -/
theorem natural_near {L h m r s : ℝ} (hh : |h - L| ≤ 2 ^ (-22 : ℤ) * |L| + 2 ^ (-125 : ℤ))
    (hr : |r - (12102203 / 2 ^ 23 * m + h)| ≤ 2 ^ (-24 : ℤ) * |12102203 / 2 ^ 23 * m + h| + 2 ^ (-150 : ℤ))
    (hs : |s - 11629080 / 2 ^ 24 * r| ≤ 2 ^ (-24 : ℤ) * |11629080 / 2 ^ 24 * r| + 2 ^ (-150 : ℤ)) :
    |s - (Real.log 2 * L + m)| ≤ 2 ^ (-21 : ℤ) * (|Real.log 2 * L| + |m|) + 2 ^ (-125 : ℤ) := by
  have two1 := Real.log_two_gt_d9
  have two2 := Real.log_two_lt_d9
  have hSize : |h| ≤ |L| + |h - L| := by
    have := abs_sub_abs_le_abs_sub h L
    linarith
  have zSize : |12102203 / 2 ^ 23 * m + h| ≤ 12102203 / 2 ^ 23 * |m| + |h| := by
    have := abs_add_le (12102203 / 2 ^ 23 * m) h
    rwa [abs_mul, abs_of_pos (show (0 : ℝ) < 12102203 / 2 ^ 23 by norm_num)] at this
  have rSize : |r| ≤ |12102203 / 2 ^ 23 * m + h| + |r - (12102203 / 2 ^ 23 * m + h)| := by
    have := abs_sub_abs_le_abs_sub r (12102203 / 2 ^ 23 * m + h)
    linarith
  have wSize : |11629080 / 2 ^ 24 * r| = 11629080 / 2 ^ 24 * |r| := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 11629080 / 2 ^ 24 by norm_num)]
  have e1 : |(11629080 / 2 ^ 24 - Real.log 2) * L| ≤ 2 ^ (-28 : ℤ) * |L| := by
    rw [abs_mul]
    gcongr
    rw [abs_le]
    constructor <;> norm_num at * <;> linarith
  have e2 : |((11629080 / 2 ^ 24 * (12102203 / 2 ^ 23) - 1) * m : ℝ)| ≤ 2 ^ (-25 : ℤ) * |m| := by
    rw [abs_mul]
    gcongr
    rw [abs_le]
    constructor <;> norm_num
  have e3 : |(11629080 / 2 ^ 24 * (h - L) : ℝ)| = 11629080 / 2 ^ 24 * |h - L| := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 11629080 / 2 ^ 24 by norm_num)]
  have e4 : |(11629080 / 2 ^ 24 * (r - (12102203 / 2 ^ 23 * m + h)) : ℝ)| =
      11629080 / 2 ^ 24 * |r - (12102203 / 2 ^ 23 * m + h)| := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 11629080 / 2 ^ 24 by norm_num)]
  have key : s - (Real.log 2 * L + m) = (s - 11629080 / 2 ^ 24 * r) +
      11629080 / 2 ^ 24 * (r - (12102203 / 2 ^ 23 * m + h)) + (11629080 / 2 ^ 24 * (12102203 / 2 ^ 23) - 1) * m +
        11629080 / 2 ^ 24 * (h - L) + (11629080 / 2 ^ 24 - Real.log 2) * L := by ring
  have total : |s - (Real.log 2 * L + m)| ≤ |s - 11629080 / 2 ^ 24 * r| +
      11629080 / 2 ^ 24 * |r - (12102203 / 2 ^ 23 * m + h)| + 2 ^ (-25 : ℤ) * |m| +
        11629080 / 2 ^ 24 * |h - L| + 2 ^ (-28 : ℤ) * |L| := by
    rw [key, ← e3, ← e4]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) e2)) le_rfl)) e1)
  have product : 69 / 100 * |L| ≤ |Real.log 2 * L| := by
    rw [abs_mul, abs_of_pos (show 0 < Real.log 2 by linarith)]
    have : 69 / 100 ≤ Real.log 2 := by linarith
    gcongr
  have mPos := abs_nonneg m
  have LPos := abs_nonneg L
  rw [wSize] at hs
  clear key e1 e2 e3 e4 wSize two1 two2
  generalize |s - (Real.log 2 * L + m)| = A at *
  generalize |s - 11629080 / 2 ^ 24 * r| = B at *
  generalize |r - (12102203 / 2 ^ 23 * m + h)| = C at *
  generalize |12102203 / 2 ^ 23 * m + h| = D at *
  generalize |Real.log 2 * L| = E at *
  generalize |h - L| = F at *
  generalize |m| = M at *
  generalize |L| = N at *
  generalize |r| = R at *
  generalize |h| = H at *
  norm_num at *
  linarith

theorem log_eq_logb {x : ℝ} : Real.log 2 * Real.logb 2 x = Real.log x := by
  rw [Real.logb]
  have := (Real.log_pos one_lt_two).ne'
  field_simp

theorem log2_size {x : ℚ} (positive : 0 < x) (holds : Representable |x|) {h : ℝ}
    (close : |h - Real.logb 2 x| ≤ 2 ^ (-22 : ℤ) * |Real.logb 2 x| + 2 ^ (-125 : ℤ)) : |h| ≤ 200 := by
  obtain ⟨least, most⟩ := logb_range positive holds
  have := abs_sub_abs_le_abs_sub h (Real.logb 2 x)
  have : |Real.logb 2 (x : ℝ)| ≤ 149 := abs_le.mpr ⟨least, by linarith⟩
  norm_num at *
  linarith

/-- The compiled `ln x` for every positive number. -/
theorem log_error (accurate : Approximate (device target)) {a : Word} {x : ℚ}
    (number : F32.number? a = some x) (positive : 0 < x) :
    ∃ r : ℚ, F32.number? (MathOp.log.eval target [a]) = some r ∧
      |(r : ℝ) - Real.log x| ≤ 2 ^ (-21 : ℤ) * |Real.log x| + 2 ^ (-125 : ℤ) := by
  obtain ⟨h, nh, ch⟩ := log2_error accurate number positive
  have size := log2_size positive (number_representable number) ch
  obtain ⟨s, ns, cs⟩ := (operation_error_expected target _ _ _ _ _ _ number_ln2 nh number_none).2.1
    (noOverflow_real (by
      push_cast
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 11629080 / 2 ^ 24 by norm_num)]
      norm_num
      linarith))
  refine ⟨s, ns, ?_⟩
  have cs : |(s : ℝ) - 11629080 / 2 ^ 24 * h| ≤ 2 ^ (-24 : ℤ) * |11629080 / 2 ^ 24 * (h : ℝ)| + 2 ^ (-150 : ℤ) := by
    have := real_close cs
    rw [unit32, eta32] at this
    push_cast at this
    exact this
  have near := natural_near (m := 0) (r := h) ch (by rw [mul_zero, zero_add, sub_self, abs_zero]; positivity) cs
  rwa [log_eq_logb, add_zero, abs_zero, add_zero] at near

/-- The compiled `ln x + m`. -/
theorem logAdd_error (accurate : Approximate (device target)) {a b : Word} {x m : ℚ}
    (number : F32.number? a = some x) (positive : 0 < x) (addend : F32.number? b = some m)
    (small : |m| ≤ 2 ^ (100 : ℕ)) :
    ∃ r : ℚ, F32.number? (MathOp.logAdd.eval target [a, b]) = some r ∧
      |(r : ℝ) - (Real.log x + m)| ≤ 2 ^ (-21 : ℤ) * (|Real.log x| + |(m : ℝ)|) + 2 ^ (-125 : ℤ) := by
  obtain ⟨h, nh, ch⟩ := log2_error accurate number positive
  have size := log2_size positive (number_representable number) ch
  have small : |(m : ℝ)| ≤ 2 ^ (100 : ℕ) := by exact_mod_cast small
  have zSize : |12102203 / 2 ^ 23 * (m : ℝ) + h| ≤ 2 ^ (102 : ℕ) := by
    have := abs_add_le (12102203 / 2 ^ 23 * (m : ℝ)) (h : ℝ)
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 12102203 / 2 ^ 23 by norm_num)] at this
    norm_num at *
    linarith
  obtain ⟨r, nr, cr⟩ := (operation_error_expected target _ _ _ _ _ _ log2e_expected.1 addend nh).2.2
    (noOverflow_real (by push_cast; exact zSize.trans (by norm_num)))
  have cr : |(r : ℝ) - (12102203 / 2 ^ 23 * m + h)| ≤
      2 ^ (-24 : ℤ) * |12102203 / 2 ^ 23 * (m : ℝ) + h| + 2 ^ (-150 : ℤ) := by
    have := real_close cr
    rw [unit32, eta32] at this
    push_cast at this
    exact this
  have rSize : |(r : ℝ)| ≤ 2 ^ (103 : ℕ) := by
    have := abs_sub_abs_le_abs_sub (r : ℝ) (12102203 / 2 ^ 23 * m + h)
    norm_num at *
    linarith
  obtain ⟨s, ns, cs⟩ := (operation_error_expected target _ _ _ _ _ _ number_ln2 nr number_none).2.1
    (noOverflow_real (by
      push_cast
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 11629080 / 2 ^ 24 by norm_num)]
      norm_num at *
      linarith))
  refine ⟨s, ns, ?_⟩
  have cs : |(s : ℝ) - 11629080 / 2 ^ 24 * r| ≤ 2 ^ (-24 : ℤ) * |11629080 / 2 ^ 24 * (r : ℝ)| + 2 ^ (-150 : ℤ) := by
    have := real_close cs
    rw [unit32, eta32] at this
    push_cast at this
    exact this
  have near := natural_near ch cr cs
  rwa [log_eq_logb] at near

/-- The compiled `e ^ x`. -/
theorem exp_error (accurate : Approximate (device target)) {a : Word} {x : ℚ} (number : F32.number? a = some x)
    (below : x ≤ 88) (small : |x| ≤ 2 ^ (20 : ℕ)) :
    ∃ r : ℚ, F32.number? (MathOp.exp.eval target [a]) = some r ∧
      |(r : ℝ) - Real.exp x| ≤ (|(x : ℝ)| + 1) * 2 ^ (-22 : ℤ) * Real.exp x + 2 ^ (-126 : ℤ) :=
  weight_number accurate number below small

/-- The compiled quotient is the division sequence that `division_error_expected` bounds. -/
theorem quotientSequence_eq (n d : Word) : quotientSequence target n d = divisionSequence target n d := rfl

/-- The exact reading of the compiled steps of a division is the quotient of the exact operands, where the
steps do not scale. -/
theorem quotientTerm_exact {env : Env} {bits : Id → LaneWord} {refs : Id → Fin 64 → ExactWord} {x y : Term}
    {lane : Fin 64} {n d : ℝ} (hn : (x.exact env bits refs lane).word = .finite n)
    (hd : (y.exact env bits refs lane).word = .finite d) (nonzero : d ≠ 0)
    (denominator : (F32.divScale target (y.eval env bits lane) (y.eval env bits lane) (x.eval env bits lane)).1 =
      y.eval env bits lane)
    (numerator : F32.divScale target (x.eval env bits lane) (y.eval env bits lane) (x.eval env bits lane) =
      (x.eval env bits lane, false)) :
    ((Term.quotientTerm target x y).exact env bits refs lane).word = .finite (n / d) := by
  have one : Exact.ofBits (BitVec.ofNat 32 0x3f800000) = .finite 1 := by
    simp [Exact.ofBits, F32.decode, Exact.ofValue, F32.signed]
  have inverse : (-d * (1 / d) + 1) * (1 / d) + 1 / d = 1 / d := by
    rw [neg_mul, mul_one_div_cancel nonzero]; ring
  have rest : -d * (n * (1 / d)) + n = 0 := by field_simp; ring
  simp only [Term.quotientTerm, Term.exact, Term.eval, Op.exact, LaneOp.exact, Op.eval, LaneOp.eval, List.map,
    numerator, denominator, Exact.divScale, ite_true, hn, hd, ExactWord.ofBits, one, Exact.approx, Exact.div,
    nonzero, ite_false, Exact.neg, Exact.mul, Exact.add, flag]
  simp only [Bool.false_eq_true, ite_false, ite_true, inverse, rest, zero_mul, zero_add, Exact.fixup, Exact.div,
    nonzero, or_false]
  split_ifs with none negative
  · rfl
  · rw [mul_one_div]
    congr 1
    have opposite : n / d ≤ 0 := by
      rcases lt_or_ge n 0 with below | above <;> rcases lt_or_ge d 0 with below' | above'
      · simp [below, below'] at negative
      · exact div_nonpos_of_nonpos_of_nonneg below.le above'
      · exact div_nonpos_of_nonneg_of_nonpos above below'.le
      · simp [above.not_gt, above'.not_gt] at negative
    rw [abs_of_nonpos opposite, neg_neg]
  · rw [mul_one_div]
    congr 1
    refine abs_of_nonneg ?_
    rcases lt_or_ge n 0 with below | above <;> rcases lt_or_ge d 0 with below' | above'
    · exact div_nonneg_of_nonpos below.le below'.le
    · simp [below, above'.not_gt] at negative
    · simp [above.not_gt, below'] at negative
    · exact div_nonneg above above'

end AMDGPU.Symbolic
