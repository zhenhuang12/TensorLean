import AMDGPU.Reconstruct.Numerics.ExponentialSpec
import AMDGPU.Reconstruct.Numerics.Division

namespace AMDGPU.Reconstruct.Numerics

theorem decode_log2e : F32.decode log2e = .finite false (12102203 / 2 ^ 23) := by
  have exponent : (log2e.extractLsb' 23 8).toNat = 127 := by decide
  have fraction : (log2e.extractLsb' 0 23).toNat = 3713595 := by decide
  have sign : log2e.getLsbD 31 = false := by decide
  simp only [F32.decode, exponent, fraction, sign]
  norm_num

theorem log2e_expected : Log2eExpected := by
  refine ⟨by rw [F32.number?, decode_log2e]; rfl, ?_⟩
  have low := Real.log_two_gt_d9
  have high := Real.log_two_lt_d9
  rw [abs_le]
  norm_num
  constructor <;> linarith

theorem exponential_expected : ExponentialExpected := by
  intro target device accurate bits x h upper size
  obtain ⟨constant, close⟩ := log2e_expected
  set c : ℚ := 12102203 / 2 ^ 23 with hc
  have cPos : 0 < c := by norm_num [hc]
  have cSize : c ≤ 3 / 2 := by norm_num [hc]
  -- the rounded exponent
  have productSize : |x * c| ≤ 2 ^ (127 : ℤ) := by
    rw [abs_mul, abs_of_pos cPos]
    calc _ ≤ (2 : ℚ) ^ (20 : ℕ) * (3 / 2) := by gcongr
      _ ≤ _ := by norm_num
  have value := (F32.finite_results_expected target bits log2e bits x c x h constant h).2.1
    (noOverflow_of_le productSize)
  have rounding := round_error (x * c)
  set y := Spec.Numerics.FloatFormat.fp32.round (x * c)
  have roundingR : |(y : ℝ) - x * c| ≤ 2 ^ (-24 : ℤ) * |(x : ℝ) * c| + 2 ^ (-150 : ℤ) := by
    have cast : ((|y - x * c| : ℚ) : ℝ) ≤ ((unit32 * |x * c| + eta32 : ℚ) : ℝ) := by
      exact_mod_cast rounding
    rw [unit32, eta32] at cast
    push_cast at cast ⊢
    exact cast
  have cReal : (c : ℝ) = 12102203 / 2 ^ 23 := by rw [hc]; push_cast; rfl
  have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logLe : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have sizeR : |(x : ℝ)| ≤ 1048576 := by
    have : ((|x| : ℚ) : ℝ) ≤ ((2 ^ (20 : ℕ) : ℚ) : ℝ) := by exact_mod_cast size
    push_cast at this
    norm_num at this
    exact this
  have xNonneg := abs_nonneg (x : ℝ)
  -- the exponent of the result, off by `d` from `x`
  set d := (y : ℝ) * Real.log 2 - x with hd
  have cLog : (c : ℝ) * Real.log 2 ≤ 1 + 2 ^ (-26 : ℤ) := by
    rw [cReal]
    linarith [(abs_le.mp close).2]
  have dSize : |d| ≤ |(x : ℝ)| * 2 ^ (-23 : ℤ) + 2 ^ (-150 : ℤ) := by
    have split : d = x * (c * Real.log 2 - 1) + (y - x * c) * Real.log 2 := by rw [hd]; ring
    have first : |(x : ℝ) * (c * Real.log 2 - 1)| ≤ |(x : ℝ)| * 2 ^ (-26 : ℤ) := by
      rw [abs_mul, cReal]
      gcongr
    have second : |((y : ℝ) - x * c) * Real.log 2| ≤
        |(x : ℝ)| * (2 ^ (-24 : ℤ) * (1 + 2 ^ (-26 : ℤ))) + 2 ^ (-150 : ℤ) := by
      rw [abs_mul, abs_of_pos logPos]
      have product : |(x : ℝ) * c| = |(x : ℝ)| * c := by
        rw [abs_mul, abs_of_pos (by exact_mod_cast cPos : (0 : ℝ) < c)]
      calc _ ≤ (2 ^ (-24 : ℤ) * |(x : ℝ) * c| + 2 ^ (-150 : ℤ)) * Real.log 2 := by gcongr
        _ = |(x : ℝ)| * (2 ^ (-24 : ℤ) * (c * Real.log 2)) + 2 ^ (-150 : ℤ) * Real.log 2 := by
          rw [product]; ring
        _ ≤ _ := by
          gcongr
          exact mul_le_of_le_one_right (by positivity) logLe
    rw [split]
    refine (abs_add_le _ _).trans ((add_le_add first second).trans ?_)
    rw [← add_assoc, ← mul_add]
    gcongr
    norm_num
  have dSmall : |d| ≤ 1 := by
    refine dSize.trans ?_
    calc _ ≤ (1048576 : ℝ) * 2 ^ (-23 : ℤ) + 2 ^ (-150 : ℤ) := by gcongr
      _ ≤ 1 := by norm_num
  have growth : |Real.exp d - 1| ≤ |(x : ℝ)| * 2 ^ (-22 : ℤ) + 2 ^ (-149 : ℤ) := by
    refine (Real.abs_exp_sub_one_le dSmall).trans ?_
    calc _ ≤ 2 * (|(x : ℝ)| * 2 ^ (-23 : ℤ) + 2 ^ (-150 : ℤ)) := by gcongr
      _ = _ := by norm_num; ring
  have power : (2 : ℝ) ^ (y : ℝ) = Real.exp x * Real.exp d := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    congr 1
    rw [hd]
    ring
  have expPos := Real.exp_pos (x : ℝ)
  -- no overflow of `2 ^ y`
  have range : (2 : ℝ) ^ (y : ℝ) < 2 ^ (128 : ℤ) - 2 ^ (104 : ℤ) := by
    have yLe : (y : ℝ) ≤ 127 := by
      have xLe : (x : ℝ) ≤ 88 := by exact_mod_cast upper
      have cLe : (c : ℝ) ≤ 1.4427 := by rw [cReal]; norm_num
      have cPosR : (0 : ℝ) < c := by exact_mod_cast cPos
      have product : (x : ℝ) * c ≤ 126.9576 := by nlinarith
      have error : 2 ^ (-24 : ℤ) * |(x : ℝ) * c| + 2 ^ (-150 : ℤ) ≤ (0.04 : ℝ) ∨
          (x : ℝ) * c ≤ 0 := by
        rcases le_total ((x : ℝ) * c) 0 with nonpos | nonneg
        · exact .inr nonpos
        · left
          rw [abs_of_nonneg nonneg]
          norm_num
          linarith
      have near := (abs_le.mp roundingR).2
      rcases error with error | nonpos
      · have := near.trans error
        linarith
      · rw [abs_of_nonpos nonpos] at near
        norm_num at near ⊢
        linarith
    calc (2 : ℝ) ^ (y : ℝ) ≤ 2 ^ (127 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) yLe
      _ = 2 ^ (127 : ℤ) := by rw [← Real.rpow_intCast]; norm_num
      _ < _ := by norm_num
  obtain ⟨r, result, error⟩ := exp_expected device accurate _ y value range
  refine ⟨r, result, ?_⟩
  have distance : |(2 : ℝ) ^ (y : ℝ) - Real.exp x| ≤
      Real.exp x * (|(x : ℝ)| * 2 ^ (-22 : ℤ) + 2 ^ (-149 : ℤ)) := by
    rw [power, show Real.exp x * Real.exp d - Real.exp x = Real.exp x * (Real.exp d - 1) by ring,
      abs_mul, abs_of_pos expPos]
    gcongr
  have magnitude : (2 : ℝ) ^ (y : ℝ) ≤ Real.exp x * (3 / 2) := by
    have factor : |(x : ℝ)| * 2 ^ (-22 : ℤ) + 2 ^ (-149 : ℤ) ≤ 1 / 2 := by
      calc _ ≤ (1048576 : ℝ) * 2 ^ (-22 : ℤ) + 2 ^ (-149 : ℤ) := by gcongr
        _ ≤ _ := by norm_num
    have := (abs_le.mp distance).2.trans (mul_le_mul_of_nonneg_left factor expPos.le)
    linarith
  have scaled := mul_le_mul_of_nonneg_left magnitude
    (show 0 ≤ ulpRelative by unfold ulpRelative; positivity)
  have constants : ulpRelative * (Real.exp x * (3 / 2)) + Real.exp x * 2 ^ (-149 : ℤ) ≤
      2 ^ (-22 : ℤ) * Real.exp x := by
    rw [ulpRelative]
    have : (2 : ℝ) ^ (-23 : ℤ) * (3 / 2) + 2 ^ (-149 : ℤ) ≤ 2 ^ (-22 : ℤ) := by norm_num
    nlinarith
  have triangle := abs_sub_le (r : ℝ) (2 ^ (y : ℝ)) (Real.exp x)
  rw [flushAbsolute] at error
  have total := triangle.trans (add_le_add error distance)
  generalize (2 : ℝ) ^ (-22 : ℤ) = u at *
  generalize (2 : ℝ) ^ (-149 : ℤ) = t at *
  generalize (2 : ℝ) ^ (-126 : ℤ) = f at *
  generalize (2 : ℝ) ^ (y : ℝ) = p at *
  linarith

theorem exponential_special_expected : ExponentialSpecialExpected := by
  intro target device accurate bits
  have code (s : Bool) (h : F32.decode bits = .inf s) :
      F32.mul target bits log2e = F32.encode s (2 ^ 128) := by
    have value : F32.ofValue (F32.exactMul (F32.decode bits) (F32.decode log2e)) =
        F32.encode s (2 ^ 128) := by
      simp [h, decode_log2e, F32.exactMul, F32.ofValue]
    rw [F32.mul, value]
    exact F32.withNaN_number (by rw [F32.decode_encode_inf]; simp)
  have maximum : (Spec.Numerics.FloatFormat.fp32.maxFinite : ℚ) < 2 ^ 128 := by
    rw [F32.maxFinite_eq]; norm_num
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : F32.mul target bits log2e = 0xff800000 := by
      rw [code true h, F32.encode, ite_eq_left maximum]; rfl
    rw [exponential, this]
    exact (infinite_operands_expected device accurate).1
  · have : F32.mul target bits log2e = 0x7f800000 := by
      rw [code false h, F32.encode, ite_eq_left maximum]; rfl
    rw [exponential, this]
    exact (infinite_operands_expected device accurate).2.1
  · have : F32.isNaN (F32.mul target bits log2e) = true := by
      simp [F32.isNaN, F32.mul_expected target bits log2e, h, F32.mulExpected]
    simpa [F32.isNaN, exponential] using accurate.exp_nan _ this

end AMDGPU.Reconstruct.Numerics
