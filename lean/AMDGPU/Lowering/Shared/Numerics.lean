import AMDGPU.Lowering.Shared.NumericsSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

namespace AMDGPU.Shared

open Spec.Numerics

theorem roundEven_spec (x : ℚ) :
    |x - roundEven x| ≤ 1 / 2 ∧ (|x - roundEven x| = 1 / 2 → roundEven x % 2 = 0) := by
  have lo := Int.floor_le x
  have hi := Int.lt_floor_add_one x
  unfold roundEven
  dsimp only
  split_ifs with below above even <;> push_cast <;> rw [abs_le]
  · refine ⟨⟨by linarith, by linarith⟩, fun tie => ?_⟩
    rw [abs_of_nonneg (by linarith)] at tie
    linarith
  · refine ⟨⟨by linarith, by linarith⟩, fun tie => ?_⟩
    rw [abs_of_nonpos (by linarith)] at tie
    linarith
  · exact ⟨⟨by linarith, by linarith⟩, fun _ => even⟩
  · exact ⟨⟨by linarith, by linarith⟩, fun _ => by omega⟩

theorem roundEven_expected : RoundEvenExpected := by
  intro x n
  constructor
  · rintro rfl
    exact roundEven_spec x
  · rintro ⟨near, even⟩
    obtain ⟨near', even'⟩ := roundEven_spec x
    by_contra ne
    have bounds := abs_le.mp near
    have bounds' := abs_le.mp near'
    have upper : (roundEven x : ℚ) - n ≤ 1 := by linarith
    have lower : (-1 : ℚ) ≤ (roundEven x : ℚ) - n := by linarith
    have upper' : roundEven x - n ≤ 1 := by exact_mod_cast upper
    have lower' : -1 ≤ roundEven x - n := by exact_mod_cast lower
    rcases (by omega : roundEven x = n + 1 ∨ roundEven x = n - 1) with next | next
    · have cast : (roundEven x : ℚ) = n + 1 := by exact_mod_cast next
      have mid : x - n = 1 / 2 := by linarith
      have mid' : x - roundEven x = -(1 / 2) := by linarith
      have := even (by rw [mid]; norm_num)
      have := even' (by rw [mid']; norm_num)
      omega
    · have cast : (roundEven x : ℚ) = n - 1 := by exact_mod_cast next
      have mid : x - n = -(1 / 2) := by linarith
      have mid' : x - roundEven x = 1 / 2 := by linarith
      have := even (by rw [mid]; norm_num)
      have := even' (by rw [mid']; norm_num)
      omega

theorem roundEven_rejects_half_away : RoundEvenRejectsHalfAway := by
  constructor <;> intro h
  · have := (roundEven_expected _ _).mp h
    norm_num at this
  · have := (roundEven_expected _ _).mp h
    norm_num at this

theorem ulp_pos (p : ℕ) (emin : ℤ) (x : ℚ) : 0 < ulp p emin x := by
  unfold ulp
  positivity

theorem ulp_expected : UlpExpected := by
  intro p emin x
  refine ⟨rfl, ulp_pos p emin x, fun small => ?_⟩
  rw [ulp, max_eq_right small]

theorem roundTo_expected : RoundToExpected := by
  intro p emin x
  have pos := ulp_pos p emin x
  obtain ⟨near, even⟩ := roundEven_spec (x / ulp p emin x)
  have scale : |x - roundTo p emin x| =
      ulp p emin x * |x / ulp p emin x - roundEven (x / ulp p emin x)| := by
    rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos, mul_sub, mul_div_cancel₀ _ pos.ne', roundTo]
  refine ⟨roundEven (x / ulp p emin x), rfl, ?_, fun tie => even ?_⟩
  · rw [scale]
    nlinarith
  · rw [scale] at tie
    apply mul_left_cancel₀ pos.ne'
    linarith

theorem saturate_expected : SaturateExpected := by
  intro b x nonneg
  refine ⟨?_, fun inside => ?_, fun above => ?_, fun below => ?_⟩ <;> unfold saturate
  · exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · obtain ⟨lo, hi⟩ := abs_le.mp inside
    rw [min_eq_right hi, max_eq_right lo]
  · rw [min_eq_left above.le, max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_left below.le]

theorem common_formats_expected : CommonFormatsExpected := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    norm_num [FloatFormat.emin, FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.fp32,
      FloatFormat.bf16, FloatFormat.fp16, FloatFormat.e2m1, zpow_neg]

theorem gfx950_fp8_expected : Gfx950Fp8Expected := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl, ⟨?_, ?_, ?_⟩, rfl⟩ <;>
    norm_num [FloatFormat.emin, FloatFormat.maxFinite, FloatFormat.emax, Target.fp8, Target.bf8,
      FloatFormat.e4m3fn, FloatFormat.e5m2, zpow_neg]

theorem gfx942_fp8_expected : Gfx942Fp8Expected := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl, ⟨?_, ?_, ?_⟩, rfl⟩ <;>
    norm_num [FloatFormat.emin, FloatFormat.maxFinite, FloatFormat.emax, Target.fp8, Target.bf8,
      FloatFormat.e4m3fnuz, e5m2fnuz, zpow_neg]

theorem format_names_expected : FormatNamesExpected := by
  unfold FormatNamesExpected
  decide

theorem shared_name_conflates : SharedNameConflates := by
  unfold SharedNameConflates
  decide

theorem format_round_expected : FormatRoundExpected := fun _ _ => ⟨rfl, rfl, rfl⟩

theorem default_format_expected : DefaultFormatExpected := rfl

theorem scale_up_expected : ScaleUpExpected := by
  intro qmax amax hq ha e
  rw [pow2ScaleUp, div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ e), mul_comm, ← div_le_iff₀ hq]
  have := Int.le_zpow_iff_clog_le (R := ℚ) (b := 2) (by norm_num) (x := e) (div_pos ha hq)
  exact_mod_cast this.symm

theorem scale_down_expected : ScaleDownExpected := by
  intro q amax hq ha e
  rw [pow2ScaleDown, le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ e), mul_comm, ← le_div_iff₀ hq]
  have := Int.zpow_le_iff_le_log (R := ℚ) (b := 2) (by norm_num) (x := e) (div_pos ha hq)
  exact_mod_cast this.symm

theorem quantize_expected : QuantizeExpected := fun _ _ _ => rfl

theorem scale_up_covers : ScaleUpCovers := by
  intro qmax amax x hq ha hx
  have top := (scale_up_expected qmax amax hq ha _).mp le_rfl
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ pow2ScaleUp qmax amax)]
  exact (div_le_div_of_nonneg_right hx (by positivity)).trans top

theorem scale_down_may_exceed : ScaleDownMayExceed := by
  have zero : pow2ScaleDown (4 : ℚ) 7 = 0 := by
    have low := (scale_down_expected 4 7 (by norm_num) (by norm_num) 0).mpr (by norm_num)
    have high := mt (scale_down_expected 4 7 (by norm_num) (by norm_num) 1).mp (by norm_num)
    omega
  unfold ScaleDownMayExceed
  rw [zero]
  norm_num [FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.e2m1]

theorem sigma_range_expected : SigmaRangeExpected := rfl

end AMDGPU.Shared
