import AMDGPU.Reconstruct.Numerics.DivisionSpec
import AMDGPU.Reconstruct.Numerics.Approximate
import AMDGPU.Reconstruct.Numerics.DotProduct

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics F32

theorem noOverflow_of_le {x : ℚ} (h : |x| ≤ 2 ^ (127 : ℤ)) : NoOverflow x := by
  unfold NoOverflow
  rw [maxFinite_eq]
  refine h.trans_lt ?_
  norm_num

/-- A rounded normal value has a purely relative error. -/
theorem round_relative {x : ℚ} (h : 2 ^ (-126 : ℤ) ≤ |x|) :
    |FloatFormat.fp32.round x - x| ≤ unit32 * |x| := by
  rw [fp32_round, unit32_eq]
  exact abs_roundTo_sub_le_normal 24 (-126) x h

theorem fma_error (target : Target) {a b c : Word} {x y z : ℚ} (ha : number? a = some x) (hb : number? b = some y)
    (hc : number? c = some z) (size : |x * y + z| ≤ 2 ^ (127 : ℤ)) :
    ∃ r, number? (fma target a b c) = some r ∧ |r - (x * y + z)| ≤ unit32 * |x * y + z| + eta32 ∧
      (2 ^ (-126 : ℤ) ≤ |x * y + z| → |r - (x * y + z)| ≤ unit32 * |x * y + z|) :=
  ⟨_, (finite_results_expected target a b c x y z ha hb hc).2.2 (noOverflow_of_le size), round_error _,
    round_relative⟩

/-! ### One refinement -/

/-- `quotient + (n - d * quotient) * reciprocal`: a relative error `c` of the quotient becomes one
rounding plus terms of second order. -/
theorem refinement (target : Target) {n d quotient reciprocal : Word} {x y b c : ℚ}
    (hn : number? n = some x) (hd : number? d = some y)
    (hq : number? quotient = some (x / y * (1 + c))) (hr : number? reciprocal = some ((1 + b) / y))
    (hb : |b| ≤ 2 ^ (-22 : ℤ)) (hc : |c| ≤ 2 ^ (-22 : ℤ))
    (xLow : 2 ^ (-103 : ℤ) ≤ |x|) (xHigh : |x| ≤ 2 ^ (128 : ℤ)) (yNonzero : y ≠ 0)
    (low : 2 ^ (-125 : ℤ) ≤ |x / y|) (high : |x / y| ≤ 2 ^ (125 : ℤ)) :
    ∃ c', number? (fma target (fma target (negate target d) quotient n) reciprocal quotient) = some (x / y * (1 + c')) ∧
      |c'| ≤ divisionUnit := by
  have xPos : 0 < |x| := lt_of_lt_of_le (by positivity) xLow
  have xNonzero : x ≠ 0 := abs_pos.mp xPos
  have gPos : 0 < |x / y| := lt_of_lt_of_le (by positivity) low
  have gNonzero : x / y ≠ 0 := abs_pos.mp gPos
  -- the remainder
  have exact₁ : -y * (x / y * (1 + c)) + x = -(x * c) := by field_simp; ring
  have size₁ : |x * c| ≤ |x| * 2 ^ (-22 : ℤ) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc xPos.le
  obtain ⟨e, he, error₁, _⟩ := fma_error target (negate_expected.2.1 target d y hd) hq hn (by
    rw [exact₁, abs_neg]
    calc _ ≤ |x| * 2 ^ (-22 : ℤ) := size₁
      _ ≤ (2 : ℚ) ^ (128 : ℤ) * 2 ^ (-22 : ℤ) := by gcongr
      _ ≤ _ := by norm_num)
  rw [exact₁, abs_neg] at error₁
  set t := (e + x * c) / x with ht
  have eEq : e = x * (t - c) := by rw [ht]; field_simp; ring
  have tSize : |t| ≤ 2 ^ (-45 : ℤ) := by
    rw [ht, abs_div, div_le_iff₀ xPos]
    have eta : eta32 ≤ 2 ^ (-47 : ℤ) * |x| := by
      calc eta32 = 2 ^ (-47 : ℤ) * 2 ^ (-103 : ℤ) := by norm_num [eta32]
        _ ≤ _ := by gcongr
    have : |e + x * c| ≤ unit32 * |x * c| + eta32 := by
      rwa [sub_neg_eq_add] at error₁
    have first : unit32 * |x * c| ≤ unit32 * (|x| * 2 ^ (-22 : ℤ)) :=
      mul_le_mul_of_nonneg_left size₁ unit32_pos.le
    have units : unit32 * (|x| * 2 ^ (-22 : ℤ)) = 2 ^ (-46 : ℤ) * |x| := by
      norm_num [unit32]; ring
    have total : (2 : ℚ) ^ (-46 : ℤ) * |x| + 2 ^ (-47 : ℤ) * |x| ≤ 2 ^ (-45 : ℤ) * |x| := by
      rw [← add_mul]; gcongr; norm_num
    linarith
  -- the refined quotient before its rounding
  set v := t + t * b - c * b with hv
  have exact₂ : e * ((1 + b) / y) + x / y * (1 + c) = x / y * (1 + v) := by
    rw [eEq, hv]; field_simp; ring
  have vSize : |v| ≤ 2 ^ (-43 : ℤ) := by
    have tb : |t * b| ≤ 2 ^ (-45 : ℤ) * 2 ^ (-22 : ℤ) := by rw [abs_mul]; gcongr
    have cb : |c * b| ≤ 2 ^ (-22 : ℤ) * 2 ^ (-22 : ℤ) := by rw [abs_mul]; gcongr
    have split : |v| ≤ |t| + |t * b| + |c * b| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    norm_num at *
    linarith
  have vSmall : |v| ≤ 1 / 2 := vSize.trans (by norm_num)
  have near := abs_le.mp vSmall
  have factorLow : 1 / 2 ≤ |1 + v| := by rw [abs_of_nonneg (by linarith)]; linarith
  have factorHigh : |1 + v| ≤ 1 + 2 ^ (-43 : ℤ) := by
    have := abs_add_le 1 v
    rw [abs_one] at this
    linarith
  obtain ⟨r, value, _, error₂⟩ := fma_error target he hr hq (by
    rw [exact₂, abs_mul]
    calc _ ≤ (2 : ℚ) ^ (125 : ℤ) * (1 + 2 ^ (-43 : ℤ)) := by gcongr
      _ ≤ _ := by norm_num)
  rw [exact₂] at error₂
  have error₂ := error₂ (by
    rw [abs_mul]
    calc (2 : ℚ) ^ (-126 : ℤ) = 2 ^ (-125 : ℤ) * (1 / 2) := by norm_num
      _ ≤ _ := by gcongr)
  refine ⟨r / (x / y) - 1, by rw [value]; congr 1; field_simp; ring, ?_⟩
  have split : r / (x / y) - 1 = (r - x / y * (1 + v)) / (x / y) + v := by field_simp; ring
  have first : |(r - x / y * (1 + v)) / (x / y)| ≤ unit32 * (1 + 2 ^ (-43 : ℤ)) := by
    rw [abs_div, div_le_iff₀ gPos]
    refine error₂.trans ?_
    rw [abs_mul, mul_comm |x / y|, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left factorHigh unit32_pos.le) gPos.le
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add first vSize).trans ?_)
  norm_num [divisionUnit, unit32]

/-! ### Scaling -/

theorem exponent_of_number {bits : Word} {x : ℚ} (h : number? bits = some x)
    (normal : 2 ^ (-126 : ℤ) ≤ |x|) : Int.log 2 |x| = (exponent bits : ℤ) - 127 := by
  rw [number?_eq_decode] at h
  rw [exponent, exponent_eq]
  exact log_normal h (normal_of_le h normal)

/-- The exponents of the operands bound the quotient. -/
theorem quotient_exponent {n d : Word} {x y : ℚ} (hn : number? n = some x) (hd : number? d = some y)
    (xNormal : 2 ^ (-126 : ℤ) ≤ |x|) (yNormal : 2 ^ (-126 : ℤ) ≤ |y|) :
    2 ^ ((exponent n : ℤ) - exponent d - 1) < |x / y| ∧
      |x / y| < 2 ^ ((exponent n : ℤ) - exponent d + 1) := by
  have xPos : 0 < |x| := lt_of_lt_of_le (by positivity) xNormal
  have yPos : 0 < |y| := lt_of_lt_of_le (by positivity) yNormal
  have xLog := exponent_of_number hn xNormal
  have yLog := exponent_of_number hd yNormal
  have xLow := (Rounding.two_zpow_le_iff xPos _).mpr xLog.ge
  have yLow := (Rounding.two_zpow_le_iff yPos _).mpr yLog.ge
  have xHigh := (Rounding.lt_two_zpow_iff xPos _).mpr (Int.lt_add_one_iff.mpr xLog.le)
  have yHigh := (Rounding.lt_two_zpow_iff yPos _).mpr (Int.lt_add_one_iff.mpr yLog.le)
  rw [abs_div, lt_div_iff₀ yPos, div_lt_iff₀ yPos]
  constructor
  · calc _ < (2 : ℚ) ^ ((exponent n : ℤ) - exponent d - 1) * 2 ^ ((exponent d : ℤ) - 127 + 1) := by gcongr
      _ = 2 ^ ((exponent n : ℤ) - 127) := by rw [← zpow_add₀ two_ne_zero]; congr 1; ring
      _ ≤ _ := xLow
  · calc _ < (2 : ℚ) ^ ((exponent n : ℤ) - 127 + 1) := xHigh
      _ = 2 ^ ((exponent n : ℤ) - exponent d + 1) * 2 ^ ((exponent d : ℤ) - 127) := by
        rw [← zpow_add₀ two_ne_zero]; congr 1; ring
      _ ≤ _ := by gcongr

theorem divScale_identity (target : Target) {value : Word} {n d : Word} {x y : ℚ}
    (operand : value = d ∨ value = n) (hn : number? n = some x) (hd : number? d = some y)
    (xLow : 2 ^ (-102 : ℤ) ≤ |x|)
    (yLow : 2 ^ (-125 : ℤ) ≤ |y|) (yHigh : |y| ≤ 2 ^ (125 : ℤ))
    (low : 2 ^ (-95 : ℤ) ≤ |x / y|) (high : |x / y| < 2 ^ (95 : ℤ)) :
    divScale target value d n = (value, false) := by
  have xNormal : 2 ^ (-126 : ℤ) ≤ |x| := le_trans (by norm_num) xLow
  have yNormal : 2 ^ (-126 : ℤ) ≤ |y| := le_trans (by norm_num) yLow
  have xPos : 0 < |x| := lt_of_lt_of_le (by positivity) xLow
  have yPos : 0 < |y| := lt_of_lt_of_le (by positivity) yLow
  have bounds := quotient_exponent hn hd xNormal yNormal
  have nExponent : 25 ≤ exponent n := by
    have := (Rounding.two_zpow_le_iff xPos _).mp xLow
    rw [exponent_of_number hn xNormal] at this
    omega
  have difference : exponent n < exponent d + 96 := by
    by_contra far
    have : (2 : ℚ) ^ (95 : ℤ) ≤ 2 ^ ((exponent n : ℤ) - exponent d - 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [bounds.1]
  -- the quotient is not far below, and the denominator is below the largest exponents
  have notFar : exponent d < exponent n + 96 := by
    by_contra far
    have : (2 : ℚ) ^ ((exponent n : ℤ) - exponent d + 1) ≤ 2 ^ (-95 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact absurd (low.trans_lt bounds.2) (not_lt.mpr this)
  have dExponent : exponent d ≤ 252 := by
    have log := exponent_of_number hd yNormal
    have := (Rounding.two_zpow_le_iff yPos _).mpr log.ge
    by_contra large
    have : (2 : ℚ) ^ (126 : ℤ) ≤ 2 ^ ((exponent d : ℤ) - 127) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (2 : ℚ) ^ (125 : ℤ) < 2 ^ (126 : ℤ) := by norm_num
    linarith
  obtain ⟨s, m, vn, vx⟩ := number?_eq_some hn
  have valueNumber : decode value ≠ .nan := by
    rcases operand with rfl | rfl
    · obtain ⟨_, _, vd, _⟩ := number?_eq_some hd
      rw [vd]; simp
    · rw [vn]; simp
  subst vx
  obtain ⟨t, k, vd, rfl⟩ := number?_eq_some hd
  have mNonneg := (finite_nonneg vn).1
  have kNonneg := (finite_nonneg vd).1
  rw [abs_div, abs_signed mNonneg, abs_signed kNonneg] at low
  rw [abs_signed mNonneg] at xPos
  rw [abs_signed kNonneg] at yPos yNormal yHigh
  have nNonzero : isZero n = false := by rw [isZero_eq, vn]; simp [xPos.ne']
  have dNonzero : isZero d = false := by rw [isZero_eq, vd]; simp [yPos.ne']
  have dNormal : isDenormal d = false := by
    rw [← Bool.not_eq_true, (classes_expected d).2.2.2, vd]
    rintro ⟨_, _, eq, _, small⟩
    cases eq
    linarith
  have quotient : ¬ m / k < 2 ^ (-126 : ℤ) := by
    rw [not_lt]
    exact le_trans (by norm_num) low
  have known : ¬ (value ≠ d ∧ value ≠ n) := by tauto
  have result : divScaleValue target value d n = (value, false) := by
    simp only [divScaleValue, known, nNonzero, dNonzero, dNormal, vd, quotient?, vn, Option.any_some,
      quotient, decide_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, ite_false,
      not_le.mpr difference, not_le.mpr notFar, show ¬ exponent n ≤ 23 by omega,
      show ¬ 253 ≤ exponent d by omega, show exponent n ≠ 24 by omega, bne_self_eq_false]
  rw [divScale, result]
  simp only [withNaN_number valueNumber]

/-! ### The sequence -/

theorem divFmas_unscaled (target : Target) {a b c : Word} {r : ℚ} (h : number? (fma target a b c) = some r)
    (normal : 2 ^ (-126 : ℤ) ≤ |r|) : divFmas target false a b c = fma target a b c := by
  obtain ⟨s, m, value, rfl⟩ := number?_eq_some h
  rw [abs_signed (finite_nonneg value).1] at normal
  have notDenormal : isDenormal (fma target a b c) = false := by
    rw [← Bool.not_eq_true, (classes_expected _).2.2.2, value]
    rintro ⟨_, _, eq, _, small⟩
    cases eq
    linarith
  simp only [divFmas, notDenormal, Bool.or_self, Bool.false_eq_true, ite_false]
  exact withNaN_number (by rw [value]; simp)

theorem division_error_expected : DivisionErrorExpected := by
  intro target accurate n d x y hn hd xLow yLow yHigh low high
  have yPos : 0 < |y| := lt_of_lt_of_le (by positivity) yLow
  have yNonzero : y ≠ 0 := abs_pos.mp yPos
  have xNormal : 2 ^ (-126 : ℤ) ≤ |x| := le_trans (by norm_num) xLow
  have yNormal : 2 ^ (-126 : ℤ) ≤ |y| := le_trans (by norm_num) yLow
  have xHigh := (number?_lt hn xNormal).le
  have high' : |x / y| ≤ 2 ^ (125 : ℤ) := high.le.trans (by norm_num)
  have low' : 2 ^ (-125 : ℤ) ≤ |x / y| := le_trans (by norm_num) low
  have xLow' : 2 ^ (-103 : ℤ) ≤ |x| := le_trans (by norm_num) xLow
  have invLow : (2 : ℚ) ^ (-125 : ℤ) ≤ |1 / y| := by
    rw [abs_div, abs_one, le_div_iff₀ yPos]
    calc (2 : ℚ) ^ (-125 : ℤ) * |y| ≤ 2 ^ (-125 : ℤ) * 2 ^ (125 : ℤ) := by gcongr
      _ = 1 := by norm_num
  have invHigh : |1 / y| ≤ 2 ^ (125 : ℤ) := by
    rw [abs_div, abs_one, div_le_iff₀ yPos]
    calc (1 : ℚ) = 2 ^ (125 : ℤ) * 2 ^ (-125 : ℤ) := by norm_num
      _ ≤ _ := by gcongr
  have unitLe : divisionUnit ≤ 2 ^ (-22 : ℤ) := by norm_num [divisionUnit]
  simp only [divisionSequence, divScale_identity target (.inl rfl) hn hd xLow yLow yHigh low high,
    divScale_identity target (.inr rfl) hn hd xLow yLow yHigh low high]
  -- the estimate of the hardware
  obtain ⟨r, hr, _, error⟩ := (rcp_expected (device target) accurate d y hd).1 yNormal
  have error := error (yHigh.trans (by norm_num))
  have errorQ : |r - 1 / y| ≤ 2 ^ (-23 : ℤ) * |1 / y| := by
    have cast : ((|r - 1 / y| : ℚ) : ℝ) ≤ ((2 ^ (-23 : ℤ) * |1 / y| : ℚ) : ℝ) := by
      rw [Rat.cast_abs, Rat.cast_mul, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one,
        Rat.cast_zpow, Rat.cast_ofNat]
      exact error
    exact_mod_cast cast
  have estimate : number? ((device target).recip d) = some (1 / y * (1 + (r * y - 1))) := by
    rw [hr]; congr 1; field_simp; ring
  have estimateError : |r * y - 1| ≤ 2 ^ (-22 : ℤ) := by
    have eq : r * y - 1 = (r - 1 / y) * y := by field_simp
    have one : |1 / y| * |y| = 1 := by rw [← abs_mul, one_div_mul_cancel yNonzero, abs_one]
    rw [eq, abs_mul]
    calc _ ≤ 2 ^ (-23 : ℤ) * |1 / y| * |y| := by gcongr
      _ = 2 ^ (-23 : ℤ) := by rw [mul_assoc, one, mul_one]
      _ ≤ _ := by norm_num
  -- the refined reciprocal
  obtain ⟨b, hb, bSize⟩ := refinement target number?_one hd estimate
    (by rw [estimate]; congr 1; ring) estimateError estimateError (by norm_num) (by norm_num)
    yNonzero invLow invHigh
  have bSize' := bSize.trans unitLe
  have hb' : number? (fma target (fma target (negate target d) ((device target).recip d) 0x3f800000)
      ((device target).recip d) ((device target).recip d)) = some ((1 + b) / y) := by
    rw [hb]; congr 1; ring
  generalize fma target (fma target (negate target d) ((device target).recip d) 0x3f800000)
      ((device target).recip d) ((device target).recip d) = reciprocal at hb hb' ⊢
  -- the first quotient
  have gPos : 0 < |x / y| := lt_of_lt_of_le (by positivity) low
  have gNonzero : x / y ≠ 0 := abs_pos.mp gPos
  have xNonzero : x ≠ 0 := by rintro rfl; simp at gNonzero
  have product : x * ((1 + b) / y) = x / y * (1 + b) := by ring
  have near := abs_le.mp (bSize'.trans (by norm_num : (2 : ℚ) ^ (-22 : ℤ) ≤ 1 / 2))
  have factor : |1 + b| ≤ 3 / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
  have factorLow : 1 / 2 ≤ |1 + b| := by rw [abs_of_nonneg (by linarith)]; linarith
  have qValue := (finite_results_expected target n reciprocal n x _ x hn hb' hn).2.1 (noOverflow_of_le (by
    rw [product, abs_mul]
    calc _ ≤ (2 : ℚ) ^ (125 : ℤ) * (3 / 2) := by gcongr
      _ ≤ _ := by norm_num))
  have qError := round_relative (x := x * ((1 + b) / y)) (by
    rw [product, abs_mul]
    calc (2 : ℚ) ^ (-126 : ℤ) = 2 ^ (-125 : ℤ) * (1 / 2) := by norm_num
      _ ≤ _ := by gcongr)
  set q₀ := FloatFormat.fp32.round (x * ((1 + b) / y))
  have hq₀ : number? (mul target n reciprocal) = some (x / y * (1 + (q₀ / (x / y) - 1))) := by
    rw [qValue]; congr 1; field_simp; ring
  have q₀Error : |q₀ / (x / y) - 1| ≤ 2 ^ (-22 : ℤ) := by
    have split : q₀ / (x / y) - 1 = (q₀ - x / y * (1 + b)) / (x / y) + b := by field_simp; ring
    have first : |(q₀ - x / y * (1 + b)) / (x / y)| ≤ unit32 * (3 / 2) := by
      rw [abs_div, div_le_iff₀ gPos]
      rw [product] at qError
      refine qError.trans ?_
      rw [abs_mul, mul_comm |x / y|, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left factor unit32_pos.le) gPos.le
    rw [split]
    refine (abs_add_le _ _).trans ((add_le_add first bSize).trans ?_)
    norm_num [divisionUnit, unit32]
  -- the two refinements of the quotient
  obtain ⟨c₁, h₁, size₁⟩ := refinement target hn hd hq₀ hb' bSize' q₀Error xLow' xHigh yNonzero low' high'
  obtain ⟨c₂, h₂, size₂⟩ := refinement target hn hd h₁ hb' bSize' (size₁.trans unitLe) xLow' xHigh yNonzero
    low' high'
  have c₂Near := abs_le.mp ((size₂.trans unitLe).trans (by norm_num : (2 : ℚ) ^ (-22 : ℤ) ≤ 1 / 2))
  have c₂Pos : 0 < 1 + c₂ := by linarith
  rw [divFmas_unscaled target h₂ (by
    rw [abs_mul, abs_of_pos c₂Pos]
    calc (2 : ℚ) ^ (-126 : ℤ) = 2 ^ (-125 : ℤ) * (1 / 2) := by norm_num
      _ ≤ _ := by gcongr; linarith)]
  generalize fma target _ reciprocal _ = result at h₂ ⊢
  refine ⟨x / y * (1 + c₂), ?_, ?_⟩
  · -- the sign is already that of the quotient
    have exponents : exponent d ≤ exponent n + 150 := by
      by_contra far
      have : (2 : ℚ) ^ ((exponent n : ℤ) - exponent d + 1) ≤ 2 ^ (-125 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact lt_irrefl _ ((quotient_exponent hn hd xNormal yNormal).2.trans_le (this.trans low'))
    obtain ⟨s, m, vn, hx⟩ := number?_eq_some hn
    obtain ⟨t, k, vd, hy⟩ := number?_eq_some hd
    obtain ⟨u, w, vr, hw⟩ := number?_eq_some h₂
    have mNonneg := (finite_nonneg vn).1
    have kNonneg := (finite_nonneg vd).1
    have wNonneg := (finite_nonneg vr).1
    have mNonzero : m ≠ 0 := by
      rintro rfl
      rw [hx] at gNonzero
      cases s <;> simp [signed] at gNonzero
    have kNonzero : k ≠ 0 := by
      rintro rfl
      rw [hy] at yNonzero
      cases t <;> simp [signed] at yNonzero
    rw [number?, (div_fixup_expected target result d n).2 s t m k vn vd mNonzero kNonzero exponents
      u w vr]
    have size : w = m / k * (1 + c₂) := by
      have := congrArg abs hw
      rw [abs_signed wNonneg, abs_mul, abs_div, hx, hy, abs_signed mNonneg, abs_signed kNonneg,
        abs_of_pos c₂Pos] at this
      exact this.symm
    simp only [size, hx, hy]
    cases s <;> cases t <;> simp [signed] <;> ring
  · have : x / y * (1 + c₂) - x / y = x / y * c₂ := by ring
    rw [this, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right size₂ gPos.le

theorem reciprocal_error_expected : ReciprocalErrorExpected := by
  intro target accurate d y hd low high
  have yPos : 0 < |y| := lt_of_lt_of_le (by positivity) low
  have inverse : |1 / y| = 1 / |y| := by rw [abs_div, abs_one]
  refine division_error_expected target accurate _ d 1 y number?_one hd (by norm_num)
    (le_trans (by norm_num) low) (high.trans (by norm_num)) ?_ ?_
  · rw [inverse, le_div_iff₀ yPos]
    calc (2 : ℚ) ^ (-95 : ℤ) * |y| ≤ 2 ^ (-95 : ℤ) * 2 ^ (95 : ℤ) := by gcongr
      _ = 1 := by norm_num
  · rw [inverse, div_lt_iff₀ yPos]
    calc (1 : ℚ) < 2 ^ (95 : ℤ) * 2 ^ (-94 : ℤ) := by norm_num
      _ ≤ _ := by gcongr

theorem division_special_expected : DivisionSpecialExpected := by
  intro target n d q special
  exact (div_fixup_expected target _ d n).1 q special

end AMDGPU.Reconstruct.Numerics
