import AMDGPU.Reconstruct.Numerics.PerturbationSpec
import AMDGPU.Reconstruct.Numerics.StandardModel

namespace AMDGPU.Reconstruct.Numerics

section
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

theorem abs_add_sub_add_le (left right fpLeft fpRight : 𝕜) :
    |(fpLeft + fpRight) - (left + right)| ≤ |fpLeft - left| + |fpRight - right| := by
  rw [show (fpLeft + fpRight) - (left + right) = (fpLeft - left) + (fpRight - right) by ring]
  exact abs_add_le _ _

theorem abs_sub_sub_sub_le (left right fpLeft fpRight : 𝕜) :
    |(fpLeft - fpRight) - (left - right)| ≤ |fpLeft - left| + |fpRight - right| := by
  rw [show (fpLeft - fpRight) - (left - right) = (fpLeft - left) - (fpRight - right) by ring]
  exact abs_sub _ _

theorem abs_mul_sub_mul_le (left right fpLeft fpRight : 𝕜) :
    |fpLeft * fpRight - left * right| ≤
      |right| * |fpLeft - left| + |left| * |fpRight - right| + |fpLeft - left| * |fpRight - right| := by
  rw [show fpLeft * fpRight - left * right =
      (fpLeft - left) * right + left * (fpRight - right) + (fpLeft - left) * (fpRight - right) by ring]
  calc |(fpLeft - left) * right + left * (fpRight - right) + (fpLeft - left) * (fpRight - right)|
      ≤ |(fpLeft - left) * right| + |left * (fpRight - right)| + |(fpLeft - left) * (fpRight - right)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |right| * |fpLeft - left| + |left| * |fpRight - right| + |fpLeft - left| * |fpRight - right| := by
        rw [abs_mul, abs_mul, abs_mul, mul_comm |fpLeft - left|]

theorem abs_div_sub_div_le (left right fpLeft fpRight : 𝕜) (hright : right ≠ 0) (hfpRight : fpRight ≠ 0) :
    |fpLeft / fpRight - left / right| ≤
      (|right| * |fpLeft - left| + |left| * |fpRight - right|) / (|fpRight| * |right|) := by
  rw [show fpLeft / fpRight - left / right =
      ((fpLeft - left) * right - left * (fpRight - right)) / (fpRight * right) by
    field_simp
    ring]
  rw [abs_div, abs_mul fpRight]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc |(fpLeft - left) * right - left * (fpRight - right)|
      ≤ |(fpLeft - left) * right| + |left * (fpRight - right)| := abs_sub _ _
    _ = |right| * |fpLeft - left| + |left| * |fpRight - right| := by
        rw [abs_mul, abs_mul, mul_comm |fpLeft - left|]

theorem abs_max_sub_max_le (left right fpLeft fpRight : 𝕜) :
    |max fpLeft fpRight - max left right| ≤ max |fpLeft - left| |fpRight - right| :=
  abs_max_sub_max_le_max _ _ _ _

theorem abs_min_sub_min_le (left right fpLeft fpRight : 𝕜) :
    |min fpLeft fpRight - min left right| ≤ max |fpLeft - left| |fpRight - right| :=
  abs_min_sub_min_le_max _ _ _ _

omit [IsStrictOrderedRing 𝕜] in
theorem abs_neg_sub_neg (exact fp : 𝕜) : |(-fp) - (-exact)| = |fp - exact| := by
  rw [show (-fp) - (-exact) = -(fp - exact) by ring, abs_neg]

theorem abs_abs_sub_abs_le' (exact fp : 𝕜) : |(|fp| - |exact|)| ≤ |fp - exact| :=
  abs_abs_sub_abs_le_abs_sub _ _

/-- A fused multiply-add, `fpLeft · fpRight + fpAddend`, rounded once: its operands' errors as a
product's plus the addend's. -/
theorem abs_fma_sub_fma_le (left right addend fpLeft fpRight fpAddend : 𝕜) :
    |(fpLeft * fpRight + fpAddend) - (left * right + addend)| ≤
      |right| * |fpLeft - left| + |left| * |fpRight - right| + |fpLeft - left| * |fpRight - right| +
        |fpAddend - addend| := by
  calc |(fpLeft * fpRight + fpAddend) - (left * right + addend)|
      ≤ |fpLeft * fpRight - left * right| + |fpAddend - addend| :=
        abs_add_sub_add_le _ _ _ _
    _ ≤ _ := add_le_add (abs_mul_sub_mul_le _ _ _ _) le_rfl

/-- A product's relative errors compose: `(1 + relLeft)(1 + relRight) - 1`. -/
theorem abs_mul_sub_mul_le_rel {left right fpLeft fpRight relLeft relRight : 𝕜}
    (hrelLeft : 0 ≤ relLeft)
    (hleft : |fpLeft - left| ≤ relLeft * |left|) (hright : |fpRight - right| ≤ relRight * |right|) :
    |fpLeft * fpRight - left * right| ≤ (relLeft + relRight + relLeft * relRight) * |left * right| := by
  have hprod : |fpLeft - left| * |fpRight - right| ≤ (relLeft * |left|) * (relRight * |right|) :=
    mul_le_mul hleft hright (abs_nonneg _) (mul_nonneg hrelLeft (abs_nonneg _))
  calc |fpLeft * fpRight - left * right|
      ≤ |right| * |fpLeft - left| + |left| * |fpRight - right| + |fpLeft - left| * |fpRight - right| :=
        abs_mul_sub_mul_le _ _ _ _
    _ ≤ |right| * (relLeft * |left|) + |left| * (relRight * |right|) +
          (relLeft * |left|) * (relRight * |right|) := by
        gcongr
    _ = (relLeft + relRight + relLeft * relRight) * |left * right| := by
        rw [abs_mul]
        ring

/-- A sum of operands of one sign keeps the larger relative error. -/
theorem abs_add_sub_add_le_rel_of_sameSign {left right fpLeft fpRight relLeft relRight absLeft absRight : 𝕜}
    (hsign : 0 ≤ left * right)
    (hleft : |fpLeft - left| ≤ relLeft * |left| + absLeft)
    (hright : |fpRight - right| ≤ relRight * |right| + absRight) :
    |(fpLeft + fpRight) - (left + right)| ≤ max relLeft relRight * |left + right| + (absLeft + absRight) := by
  have hsum : |left + right| = |left| + |right| := by
    rcases mul_nonneg_iff.mp hsign with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [abs_of_nonneg (add_nonneg hl hr), abs_of_nonneg hl, abs_of_nonneg hr]
    · rw [abs_of_nonpos (add_nonpos hl hr), abs_of_nonpos hl, abs_of_nonpos hr]
      ring
  calc |(fpLeft + fpRight) - (left + right)|
      ≤ |fpLeft - left| + |fpRight - right| := abs_add_sub_add_le _ _ _ _
    _ ≤ relLeft * |left| + absLeft + (relRight * |right| + absRight) := add_le_add hleft hright
    _ ≤ max relLeft relRight * |left| + absLeft + (max relLeft relRight * |right| + absRight) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max relLeft relRight * |left + right| + (absLeft + absRight) := by
        rw [hsum]
        ring

/-- A sum whose operands may cancel: its error by its operands' magnitudes, not its own. -/
theorem abs_add_sub_add_le_rel {left right fpLeft fpRight relLeft relRight absLeft absRight : 𝕜}
    (hleft : |fpLeft - left| ≤ relLeft * |left| + absLeft)
    (hright : |fpRight - right| ≤ relRight * |right| + absRight) :
    |(fpLeft + fpRight) - (left + right)| ≤
      relLeft * |left| + relRight * |right| + (absLeft + absRight) := by
  calc |(fpLeft + fpRight) - (left + right)|
      ≤ |fpLeft - left| + |fpRight - right| := abs_add_sub_add_le _ _ _ _
    _ ≤ _ := by linarith

/-- A node's step: the error it carries in, `|unrounded - exact|`, then its own rounding,
`|rounded - unrounded| ≤ unit · |unrounded| + eta` (`abs_roundTo_sub_le`). -/
theorem abs_sub_le_of_carried_rounded {exact unrounded rounded rel absErr unit eta : 𝕜}
    (hunit : 0 ≤ unit)
    (hcarried : |unrounded - exact| ≤ rel * |exact| + absErr)
    (hrounded : |rounded - unrounded| ≤ unit * |unrounded| + eta) :
    |rounded - exact| ≤ (rel + unit + unit * rel) * |exact| + (absErr * (1 + unit) + eta) := by
  have hsize : |unrounded| ≤ (1 + rel) * |exact| + absErr := by
    have := abs_sub_abs_le_abs_sub unrounded exact
    linarith
  have hunitSize : unit * |unrounded| ≤ unit * ((1 + rel) * |exact| + absErr) :=
    mul_le_mul_of_nonneg_left hsize hunit
  calc |rounded - exact| ≤ |rounded - unrounded| + |unrounded - exact| := abs_sub_le _ _ _
    _ ≤ unit * |unrounded| + eta + (rel * |exact| + absErr) := add_le_add hrounded hcarried
    _ ≤ unit * ((1 + rel) * |exact| + absErr) + eta + (rel * |exact| + absErr) := by linarith
    _ = (rel + unit + unit * rel) * |exact| + (absErr * (1 + unit) + eta) := by ring

theorem abs_exp_sub_one_le_exp_abs_sub_one (d : ℝ) : |Real.exp d - 1| ≤ Real.exp |d| - 1 := by
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd, abs_of_nonneg (by linarith [Real.add_one_le_exp d])]
  · rw [abs_of_nonpos hd, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr hd])]
    -- 1 - exp d ≤ exp (-d) - 1, as exp d + exp (-d) ≥ 2
    have hprod : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos d, Real.exp_pos (-d), sq_nonneg (Real.exp d - 1)]

theorem abs_exp2_sub_exp2_le (exact fp : ℝ) :
    |Real.exp (fp * Real.log 2) - Real.exp (exact * Real.log 2)| ≤
      Real.exp (exact * Real.log 2) * (Real.exp (|fp - exact| * Real.log 2) - 1) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show Real.exp (fp * Real.log 2) - Real.exp (exact * Real.log 2) =
      Real.exp (exact * Real.log 2) * (Real.exp ((fp - exact) * Real.log 2) - 1) by
    rw [mul_sub, ← Real.exp_add]
    ring_nf]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have := abs_exp_sub_one_le_exp_abs_sub_one ((fp - exact) * Real.log 2)
  rwa [abs_mul, abs_of_pos hlog] at this

end

theorem operand_error_expected : OperandErrorExpected := by
  intro 𝕜 _ _ _ left right addend left' right' addend'
  exact ⟨abs_add_sub_add_le _ _ _ _, abs_sub_sub_sub_le _ _ _ _, abs_mul_sub_mul_le _ _ _ _,
    abs_div_sub_div_le _ _ _ _, abs_max_sub_max_le _ _ _ _, abs_min_sub_min_le _ _ _ _,
    abs_neg_sub_neg _ _, abs_abs_sub_abs_le' _ _, abs_fma_sub_fma_le _ _ _ _ _ _⟩

theorem product_relative_expected : ProductRelativeExpected := by
  intro 𝕜 _ _ _ left right left' right' relLeft relRight nonneg hleft hright
  exact abs_mul_sub_mul_le_rel nonneg hleft hright

theorem sum_relative_expected : SumRelativeExpected := by
  intro 𝕜 _ _ _ left right left' right' relLeft relRight absLeft absRight hleft hright
  exact ⟨fun sign => abs_add_sub_add_le_rel_of_sameSign sign hleft hright,
    abs_add_sub_add_le_rel hleft hright⟩

theorem carried_rounding_expected : CarriedRoundingExpected := by
  intro 𝕜 _ _ _ exact unrounded rounded rel absErr unit eta nonneg carried last
  exact abs_sub_le_of_carried_rounded nonneg carried last

theorem exponential_error_expected : ExponentialErrorExpected :=
  ⟨abs_exp_sub_one_le_exp_abs_sub_one, abs_exp2_sub_exp2_le⟩

theorem register_operand_error_expected : RegisterOperandErrorExpected := by
  intro target a b c x y z x' y' z' ea eb ec ha hb hc xNear yNear zNear
  have unitNonneg : 0 ≤ unit32 := by unfold unit32; positivity
  have eaNonneg := (abs_nonneg _).trans xNear
  have ebNonneg := (abs_nonneg _).trans yNear
  obtain ⟨sum, product, fused⟩ := operation_error_expected target a b c x' y' z' ha hb hc
  have productNear : |x' * y' - x * y| ≤ |y| * ea + |x| * eb + ea * eb :=
    (abs_mul_sub_mul_le x y x' y').trans (by gcongr)
  refine ⟨fun fits => ?_, fun fits => ?_, fun fits => ?_⟩
  · obtain ⟨r, value, error⟩ := sum fits
    refine ⟨r, value, ?_⟩
    have carried : |x' + y' - (x + y)| ≤ 0 * |x + y| + (ea + eb) :=
      (abs_add_sub_add_le x y x' y').trans (by linarith)
    have := abs_sub_le_of_carried_rounded (eta := 0) unitNonneg carried (by linarith)
    linarith
  · obtain ⟨r, value, error⟩ := product fits
    refine ⟨r, value, ?_⟩
    have := abs_sub_le_of_carried_rounded (rel := 0) unitNonneg (by linarith) error
      (exact := x * y) (absErr := |y| * ea + |x| * eb + ea * eb)
    linarith
  · obtain ⟨r, value, error⟩ := fused fits
    refine ⟨r, value, ?_⟩
    have carried : |x' * y' + z' - (x * y + z)| ≤
        0 * |x * y + z| + (|y| * ea + |x| * eb + ea * eb + ec) :=
      (abs_add_sub_add_le (x * y) z (x' * y') z').trans (by linarith)
    have := abs_sub_le_of_carried_rounded unitNonneg carried error
    linarith

end AMDGPU.Reconstruct.Numerics
