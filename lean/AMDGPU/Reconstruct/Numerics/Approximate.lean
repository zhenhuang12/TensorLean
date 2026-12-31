import AMDGPU.Reconstruct.Numerics.ApproximateSpec
import AMDGPU.Reconstruct.Numerics.StandardModel
import AMDGPU.Semantics.FloatOps
import Mathlib.Analysis.Complex.ExponentialBounds

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics

section
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- The spacing at a nonzero value: at most `2^(1-p)` of it in the normal range, the smallest
subnormal below. -/
theorem ulp_le (p : ℕ) (emin : ℤ) {x : 𝕜} (hx : x ≠ 0) :
    Spec.Numerics.ulp p emin x ≤ 2 ^ (1 - (p : ℤ)) * |x| + 2 ^ (emin - p + 1) := by
  have habs : 0 < |x| := abs_pos.mpr hx
  have hsub : (0 : 𝕜) ≤ 2 ^ (emin - p + 1) := (zpow_pos (by norm_num) _).le
  have hrel : (0 : 𝕜) ≤ 2 ^ (1 - (p : ℤ)) * |x| := mul_nonneg (zpow_pos (by norm_num) _).le habs.le
  unfold Spec.Numerics.ulp
  rcases le_total emin (Int.log 2 |x|) with hlog | hlog
  · rw [max_eq_left hlog]
    have hpow : (2 : 𝕜) ^ Int.log 2 |x| ≤ |x| := by
      exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) habs
    have : (2 : 𝕜) ^ (Int.log 2 |x| - ((p : ℤ) - 1)) = 2 ^ Int.log 2 |x| * 2 ^ (1 - (p : ℤ)) := by
      rw [← zpow_add₀ two_ne_zero]; ring_nf
    rw [this]
    nlinarith [zpow_pos (two_pos (α := 𝕜)) (1 - (p : ℤ))]
  · rw [max_eq_right hlog, show emin - ((p : ℤ) - 1) = emin - p + 1 by ring]
    linarith

theorem abs_sub_le_of_withinUlps (F : FloatFormat) {k : ℚ} (hk : 0 ≤ k) (hsmall : k * 2 ^ (1 - (F.p : ℤ)) < 1)
    {exact y : 𝕜} (h : WithinUlps F (k : 𝕜) exact y) :
    |y - exact| ≤ (ulpsRelative F k : 𝕜) * |exact| + (ulpsAbsolute F k : 𝕜) := by
  unfold WithinUlps at h
  change |y - roundTo F.p F.emin exact| ≤ k * Spec.Numerics.ulp F.p F.emin (max |y| |roundTo F.p F.emin exact|) at h
  set cr := roundTo F.p F.emin exact
  set q : 𝕜 := 2 ^ (1 - (F.p : ℤ))
  set u : 𝕜 := 2 ^ (-(F.p : ℤ))
  set eta : 𝕜 := 2 ^ (F.emin - F.p)
  set s : 𝕜 := 2 ^ (F.emin - F.p + 1)
  have hq : 0 < q := zpow_pos (by norm_num) _
  have hu : 0 < u := zpow_pos (by norm_num) _
  have heta : 0 < eta := zpow_pos (by norm_num) _
  have hs : 0 < s := zpow_pos (by norm_num) _
  have hkK : (0 : 𝕜) ≤ k := by exact_mod_cast hk
  have hkq : (k : 𝕜) * q < 1 := by
    have : ((k * 2 ^ (1 - (F.p : ℤ)) : ℚ) : 𝕜) < 1 := by exact_mod_cast hsmall
    push_cast at this; exact this
  have hden : 0 < 1 - (k : 𝕜) * q := by linarith
  have hround : |cr - exact| ≤ u * |exact| + eta := abs_roundTo_sub_le F.p F.emin exact
  have hcr : |cr| ≤ (1 + u) * |exact| + eta := by
    have := abs_sub_abs_le_abs_sub cr exact; linarith
  -- the constants, cast
  have hrelK : ((ulpsRelative F k : ℚ) : 𝕜) = k * q * (1 + u) / (1 - k * q) + u := by
    simp only [ulpsRelative, q, u]; push_cast; ring
  have habsK : ((ulpsAbsolute F k : ℚ) : 𝕜) = (k * q * eta + k * s) / (1 - k * q) + eta := by
    simp only [ulpsAbsolute, q, eta, s]; push_cast; ring
  rw [hrelK, habsK]
  -- the distance to the correctly rounded value
  have hw : |y - cr| ≤ (k * q * |cr| + k * s) / (1 - k * q) := by
    rcases eq_or_ne (max |y| |cr|) 0 with hzero | hzero
    · have hy : |y| = 0 := le_antisymm (hzero ▸ le_max_left _ _) (abs_nonneg _)
      have hc : |cr| = 0 := le_antisymm (hzero ▸ le_max_right _ _) (abs_nonneg _)
      rw [abs_eq_zero] at hy hc
      rw [hy, hc, sub_zero, abs_zero]
      positivity
    · have hulp := ulp_le F.p F.emin hzero
      rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))] at hulp
      have hmax : max |y| |cr| ≤ |cr| + |y - cr| := by
        apply max_le
        · have := abs_sub_abs_le_abs_sub y cr; linarith
        · linarith [abs_nonneg (y - cr)]
      rw [le_div_iff₀ hden]
      have h1 : |y - cr| ≤ k * (q * (|cr| + |y - cr|) + s) := by
        calc |y - cr| ≤ k * Spec.Numerics.ulp F.p F.emin (max |y| |cr|) := h
          _ ≤ k * (q * max |y| |cr| + s) := mul_le_mul_of_nonneg_left hulp hkK
          _ ≤ k * (q * (|cr| + |y - cr|) + s) := by gcongr
      nlinarith
  have htri : |y - exact| ≤ |y - cr| + |cr - exact| := abs_sub_le _ _ _
  have hfrac : (k * q * |cr| + k * s) / (1 - k * q) ≤ (k * q * ((1 + u) * |exact| + eta) + k * s) / (1 - k * q) := by
    apply div_le_div_of_nonneg_right _ hden.le
    have := mul_le_mul_of_nonneg_left hcr (mul_nonneg hkK hq.le)
    linarith
  have hsplit : (k * q * ((1 + u) * |exact| + eta) + k * s) / (1 - k * q) =
      k * q * (1 + u) / (1 - k * q) * |exact| + (k * q * eta + k * s) / (1 - k * q) := by
    field_simp
    ring
  linarith

end

theorem ulp_count_expected : UlpCountExpected := by
  intro 𝕜 _ _ _ _ F k hk small exact y h
  exact abs_sub_le_of_withinUlps F hk small h

/-! ### Results of the device -/

theorem two_zpow_log_le {x : ℝ} (h : x ≠ 0) : (2 : ℝ) ^ Int.log 2 |x| ≤ |x| := by
  exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) (abs_pos.mpr h)

theorem within_ulp_expected : WithinUlpExpected := by
  intro exact bits within nonzero range
  unfold WithinUlp at within
  cases value : F32.decode bits with
  | nan => rw [value] at within; exact within.elim
  | inf s =>
    rw [value] at within
    have := abs_lt.mp range
    simp only at within
    split_ifs at within <;> linarith
  | finite s m =>
    rw [value] at within
    refine ⟨F32.signed s m, by rw [F32.number?, value], ?_⟩
    simp only at within
    have relNonneg : 0 ≤ ulpRelative * |exact| := by unfold ulpRelative; positivity
    have flushPos : 0 < flushAbsolute := by unfold flushAbsolute; positivity
    have tiny : (2 : ℝ) ^ (-149 : ℤ) = ulpRelative * flushAbsolute := by
      norm_num [ulpRelative, flushAbsolute]
    have unitLe : ulpRelative ≤ 1 := by norm_num [ulpRelative]
    have spacing : AMDGPU.ulp exact ≤ ulpRelative * |exact| := by
      rw [AMDGPU.ulp, sub_eq_add_neg, zpow_add₀ two_ne_zero, mul_comm]
      exact mul_le_mul_of_nonneg_left (two_zpow_log_le nonzero) (by positivity)
    rcases within with near | ⟨small, zero⟩
    · constructor
      · refine near.trans (max_le (spacing.trans (by linarith)) ?_)
        rw [tiny]
        nlinarith
      · intro normal
        refine near.trans (max_le spacing ?_)
        rw [tiny]
        exact mul_le_mul_of_nonneg_left normal (by unfold ulpRelative; positivity)
    · have signedZero : ((F32.signed s m : ℚ) : ℝ) = 0 := by
        rw [zero]; cases s <;> simp [F32.signed]
      rw [signedZero, zero_sub, abs_neg]
      exact ⟨by unfold flushAbsolute at *; linarith, fun normal => absurd small (not_lt.mpr normal)⟩

/-- A finite operand is normal, or acts on the device like the zero of its sign. -/
theorem normal_or_small {bits : Word} {x : ℚ} (h : F32.number? bits = some x) :
    (2 ^ (-126 : ℤ) ≤ |x| → NormalValue bits x) ∧
    (|x| < 2 ^ (-126 : ℤ) → (F32.isDenormal bits = true ∨ bits = flushed bits) ∧
      (flushed bits = 0 ∨ flushed bits = 0x80000000) ∧
      (flushed bits = 0x80000000 ↔ bits.getLsbD 31 = true)) := by
  obtain ⟨s, m, value, rfl⟩ := F32.number?_eq_some h
  have nonneg := (F32.finite_nonneg value).1
  rw [F32.abs_signed nonneg]
  refine ⟨fun normal => ⟨s, m, value, normal, rfl⟩, fun small => ?_⟩
  have mask : flushed bits = if bits.getLsbD 31 then 0x80000000 else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [flushed, BitVec.getLsbD_and]
    cases sign : bits.getLsbD 31 <;> interval_cases i <;> simp_all
  refine ⟨?_, by rw [mask]; split_ifs <;> simp, by rw [mask]; split_ifs with sign <;> simp_all⟩
  rcases nonneg.eq_or_lt with zero | pos
  · right
    have fields := (F32.isZero_iff bits).mp
      ((F32.classes_expected bits).2.2.1.mpr ⟨s, by rw [value, ← zero]⟩)
    rw [mask, F32.sign_eq]
    apply BitVec.eq_of_toNat_eq
    have := bits.isLt
    unfold F32.expField F32.mantField at fields
    by_cases sign : bits.toNat / 2 ^ 31 = 1
    · simp only [sign, decide_true, ite_true]
      change bits.toNat = 2 ^ 31
      omega
    · simp only [sign, decide_false, Bool.false_eq_true, ite_false]
      change bits.toNat = 0
      omega
  · exact .inl ((F32.classes_expected bits).2.2.2.mpr ⟨s, m, value, pos, small⟩)

theorem decode_neg_inf : F32.decode 0xff800000 = .inf true := by simp [F32.decode]
theorem decode_pos_inf : F32.decode 0x7f800000 = .inf false := by simp [F32.decode]

theorem number?_one : F32.number? 0x3f800000 = some 1 := by
  simp [F32.number?, F32.decode, F32.signed]

/-- `2 ^ x` is within the smallest normal value of 1 for an operand below it. -/
theorem abs_one_sub_two_rpow_le {x : ℝ} (h : |x| < flushAbsolute) : |1 - 2 ^ x| ≤ flushAbsolute := by
  have small : flushAbsolute ≤ 1 / 2 := by norm_num [flushAbsolute]
  have log : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logLe : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have power : (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  set y := x * Real.log 2 with hy
  have size : |y| ≤ |x| * 0.6931471808 := by
    rw [hy, abs_mul, abs_of_pos log]
    exact mul_le_mul_of_nonneg_left logLe (abs_nonneg x)
  have remainder := Real.abs_exp_sub_one_sub_id_le (x := y) (by linarith [abs_nonneg x])
  have square : y ^ 2 ≤ |y| * 0.4 := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg x]) (abs_nonneg y)
  have split := abs_add_le (Real.exp y - 1 - y) y
  rw [sub_add_cancel] at split
  rw [power, abs_sub_comm]
  linarith [abs_nonneg x]

/-- Two codes of the same finite value are equal. -/
theorem code_injective {a b : Word} {s : Bool} {m : ℚ} (ha : F32.decode a = .finite s m)
    (hb : F32.decode b = .finite s m) : a = b := by
  have formats := FloatCode.register_formats_expected.1
  exact (FloatCode.round_trip_expected .fp32 a s m ((formats a).trans ha)).symm.trans
    (FloatCode.round_trip_expected .fp32 b s m ((formats b).trans hb))

theorem number?_lt {bits : Word} {x : ℚ} (h : F32.number? bits = some x)
    (normal : 2 ^ (-126 : ℤ) ≤ |x|) : |x| < 2 ^ (128 : ℤ) := by
  rw [F32.number?_eq_decode] at h
  have pos : 0 < |x| := lt_of_lt_of_le (by positivity) normal
  rw [Rounding.lt_two_zpow_iff pos, F32.log_normal h (F32.normal_of_le h normal)]
  have := F32.expField_le h
  omega

theorem exp_expected : ExpExpected := by
  intro device accurate bits x h range
  obtain ⟨normal, small⟩ := normal_or_small h
  have pos : (0 : ℝ) < 2 ^ (x : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  rcases le_or_gt (2 ^ (-126 : ℤ)) |x| with large | tiny
  · obtain ⟨r, value, error, _⟩ := within_ulp_expected _ _ (accurate.exp bits x (normal large))
      pos.ne' (by rwa [abs_of_pos pos])
    rw [abs_of_pos pos] at error
    exact ⟨r, value, error⟩
  · obtain ⟨acts, zero, _⟩ := small tiny
    have one : device.exp2 bits = 0x3f800000 := by
      have same : device.exp2 bits = device.exp2 (flushed bits) := by
        rcases acts with denormal | eq
        · exact accurate.exp_denormal bits denormal
        · rw [← eq]
      rw [same]
      rcases zero with zero | zero <;> rw [zero]
      · exact accurate.exp_examples.2.2.1
      · exact accurate.exp_examples.2.1
    refine ⟨1, by rw [one, number?_one], ?_⟩
    have near := abs_one_sub_two_rpow_le (x := (x : ℝ)) (by
      have cast : ((|x| : ℚ) : ℝ) < ((2 ^ (-126 : ℤ) : ℚ) : ℝ) := by exact_mod_cast tiny
      push_cast at cast
      exact cast)
    have : 0 ≤ ulpRelative * (2 : ℝ) ^ (x : ℝ) := by unfold ulpRelative; positivity
    push_cast
    linarith

theorem log_expected : LogExpected := by
  intro device accurate bits x h
  obtain ⟨normal, small⟩ := normal_or_small h
  have power : (0 : ℚ) < 2 ^ (-126 : ℤ) := by positivity
  refine ⟨fun large => ?_, fun tiny => ?_, fun negative => ?_⟩
  · have pos : 0 < x := power.trans_le large
    have normal := normal (by rwa [abs_of_pos pos])
    by_cases one : x = 1
    · have code : bits = 0x3f800000 := by
        obtain ⟨s, m, value, eq⟩ := F32.number?_eq_some h
        have nonneg := (F32.finite_nonneg value).1
        rw [one] at eq
        have sign : s = false := by
          cases s
          · rfl
          · simp only [F32.signed, ite_true] at eq
            linarith
        rw [sign] at value eq
        have size : m = 1 := by simpa [F32.signed] using eq.symm
        rw [size] at value
        exact code_injective value (by simp [F32.decode])
      refine ⟨0, by rw [code, accurate.log_examples.2.2.2.1]; simp [F32.number?, F32.decode, F32.signed], ?_⟩
      rw [one]
      simp [flushAbsolute]
    · have nonzero : Real.logb 2 (x : ℝ) ≠ 0 := by
        refine Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) (by exact_mod_cast pos)
          (by exact_mod_cast one)
      have range : |Real.logb 2 (x : ℝ)| < 2 ^ (128 : ℤ) - 2 ^ (104 : ℤ) := by
        have low : ((2 : ℝ) ^ (-126 : ℤ)) ≤ x := by
          have : ((2 ^ (-126 : ℤ) : ℚ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast large
          rwa [Rat.cast_zpow, Rat.cast_ofNat] at this
        have high : (x : ℝ) ≤ 2 ^ (128 : ℤ) := by
          have lt := number?_lt h (by rwa [abs_of_pos pos])
          rw [abs_of_pos pos] at lt
          have : (x : ℝ) ≤ ((2 ^ (128 : ℤ) : ℚ) : ℝ) := by exact_mod_cast lt.le
          rwa [Rat.cast_zpow, Rat.cast_ofNat] at this
        have posR : (0 : ℝ) < x := by exact_mod_cast pos
        have lowLog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) low
        have highLog := Real.logb_le_logb_of_le (b := 2) (by norm_num) posR high
        rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)] at lowLog highLog
        push_cast at lowLog highLog
        refine lt_of_le_of_lt (abs_le.mpr ⟨by linarith, highLog⟩) ?_
        norm_num
      obtain ⟨r, value, error, _⟩ := within_ulp_expected _ _ (accurate.log bits x normal pos one)
        nonzero range
      exact ⟨r, value, error⟩
  · obtain ⟨acts, zero, _⟩ := small tiny
    have same : device.log2 bits = device.log2 (flushed bits) := by
      rcases acts with denormal | eq
      · exact accurate.log_denormal bits denormal
      · rw [← eq]
    rw [same]
    rcases zero with zero | zero <;> rw [zero]
    · rw [accurate.log_examples.2.2.1, decode_neg_inf]
    · rw [accurate.log_examples.2.1, decode_neg_inf]
  · have neg : x < 0 := by linarith
    have := accurate.log_negative bits x (normal (by rw [abs_of_neg neg]; linarith)) neg
    simpa [F32.isNaN] using this

theorem rcp_expected : RcpExpected := by
  intro device accurate bits x h
  obtain ⟨normal, small⟩ := normal_or_small h
  refine ⟨fun large => ?_, fun tiny => ?_⟩
  · have large' : (2 : ℝ) ^ (-126 : ℤ) ≤ |(x : ℝ)| := by
      have : ((2 ^ (-126 : ℤ) : ℚ) : ℝ) ≤ ((|x| : ℚ) : ℝ) := by exact_mod_cast large
      push_cast at this
      exact this
    have pos : (0 : ℝ) < |(x : ℝ)| := lt_of_lt_of_le (by positivity) large'
    have nonzero : (x : ℝ) ≠ 0 := abs_pos.mp pos
    have range : |1 / (x : ℝ)| < 2 ^ (128 : ℤ) - 2 ^ (104 : ℤ) := by
      have : |1 / (x : ℝ)| ≤ 2 ^ (126 : ℤ) := by
        rw [abs_div, abs_one, div_le_iff₀ pos]
        calc (1 : ℝ) = 2 ^ (126 : ℤ) * 2 ^ (-126 : ℤ) := by norm_num
          _ ≤ _ := by gcongr
      refine this.trans_lt ?_
      norm_num
    obtain ⟨r, value, error, relative⟩ := within_ulp_expected _ _
      (accurate.rcp bits x (normal large)) (by simp [nonzero]) range
    refine ⟨r, value, error, fun upper => relative ?_⟩
    have upper' : |(x : ℝ)| ≤ 2 ^ (126 : ℤ) := by
      have : ((|x| : ℚ) : ℝ) ≤ ((2 ^ (126 : ℤ) : ℚ) : ℝ) := by exact_mod_cast upper
      rwa [Rat.cast_abs, Rat.cast_zpow, Rat.cast_ofNat] at this
    rw [abs_div, abs_one, le_div_iff₀ pos, flushAbsolute]
    calc (2 : ℝ) ^ (-126 : ℤ) * |(x : ℝ)| ≤ 2 ^ (-126 : ℤ) * 2 ^ (126 : ℤ) := by gcongr
      _ = 1 := by norm_num
  · obtain ⟨acts, zero, sign⟩ := small tiny
    have same : device.recip bits = device.recip (flushed bits) := by
      rcases acts with denormal | eq
      · exact accurate.rcp_denormal bits denormal
      · rw [← eq]
    rw [same]
    rcases zero with zero | zero
    · have positive : bits.getLsbD 31 = false := by
        rw [← Bool.not_eq_true, ← sign, zero]
        decide
      rw [zero, accurate.rcp_examples.2.2.1, decode_pos_inf, positive]
    · rw [sign.mp zero, zero, accurate.rcp_examples.2.1, decode_neg_inf]

theorem infinite_operands_expected : InfiniteOperandsExpected := by
  intro device accurate
  have negative : F32.decode (device.log2 0xff800000) = .nan := by
    simpa [F32.isNaN] using accurate.log_examples.1
  rw [accurate.exp_examples.1, accurate.exp_examples.2.2.2, negative,
    accurate.log_examples.2.2.2.2, accurate.rcp_examples.1, accurate.rcp_examples.2.2.2]
  simp [F32.decode]

end AMDGPU.Reconstruct.Numerics
