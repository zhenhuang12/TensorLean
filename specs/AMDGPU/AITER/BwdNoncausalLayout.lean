import AMDGPU.AITER.BwdNoncausal
import AMDGPU.AITER.AttnFwdLayout
import AMDGPU.Shared.KernelFlash2Bwd

/-!
The layout of `bwd_kernel_fused_noncausal` says what `BwdNoncausal` expects of it, entry by entry.
-/

noncomputable section

namespace AMDGPU.AITER.BwdNoncausal

open Spec AMDGPU.Lowering AMDGPU.Shared AMDGPU.Shared.Flash2
open CUDA.flash_attention_2.src.csrc.flash_attn.src
open flash_bwd_launch_template
open AttnFwd (check_ok)

theorem descriptor_expected : DescriptorExpected := by
  intro target
  cases target <;> rfl

theorem vars_fit : VarsFit := ⟨by decide, rfl⟩

theorem binding_expected : BindingExpected := ⟨rfl, by decide⟩

theorem divisibility_expected : DivisibilityExpected := by
  unfold DivisibilityExpected
  decide

theorem build_expected : BuildExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    · unfold AttnFwd.Fixed
      decide

theorem mem_spec_expected : MemSpecExpected := by
  intro 𝕜 _ _ _ contract member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;>
    exact ⟨descriptor_expected, rfl, divisibility_expected, rfl, rfl⟩

theorem sizes_expected : SizesExpected := fun _ _ _ _ => ⟨rfl, rfl⟩

theorem supported_expected : SupportedExpected := by
  intro 𝕜 _ _ _ sizes
  refine check_ok rfl ?_ ?_ <;> repeat' refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  all_goals first | exact fun _ member => nomatch member | supported_entry

/-! ### Values -/

section

variable {B Hk G D Lq Lk : ℕ} (input : Inputs ℝ B Hk G D Lq Lk) (b : Fin B) (h : Fin (Hk * G))
  (i : Fin Lq) (j : Fin Lk)

theorem probability_eq : (input.flash.PdS b).2.1 h i j = probability input b h i j := by
  rw [Flash2.probability_eq]
  rfl

theorem dscores_eq (uncapped : input.softcap = 0) :
    flash.dscores (input.problem b) h i j = input.scale_softmax := by
  have value : flash.dscores (input.problem b) =
      if input.softcap = 0 then fun _ _ _ => input.scale_softmax else
        (flash.dscores (input.problem b)) := by
    rw [ite_eq_left uncapped]
    exact ite_eq_left (c := input.softcap = 0) uncapped
  rw [value, ite_eq_left uncapped]

theorem scoreGradient_eq (uncapped : input.softcap = 0) :
    (input.flash.PdS b).2.2 h i j = scoreGradient input b h i j := by
  have value : (input.flash.PdS b).2.2 h i j = (input.flash.PdS b).2.1 h i j *
      (∑ d, input.dout b i h d * input.v b j (kvHead h) d - input.delta b h i) *
      flash.dscores (input.problem b) h i j := rfl
  rw [value, probability_eq, dscores_eq _ _ _ _ _ uncapped, scoreGradient]

theorem scoreMagnitude_eq (uncapped : input.softcap = 0) :
    (input.flash.PdSScale b).2.2 h i j = scoreMagnitude input b h i j := by
  have value : (input.flash.PdSScale b).2.2 h i j = (input.flash.PdS b).2.1 h i j *
      (∑ d, |input.dout b i h d| * |input.v b j (kvHead h) d| + |input.delta b h i|) *
      |flash.dscores (input.problem b) h i j| := rfl
  rw [value, probability_eq, dscores_eq _ _ _ _ _ uncapped, scoreMagnitude]

theorem kvHead_queryHead (g : Fin Hk) (r : Fin G) : kvHead (queryHead g r) = g :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (g, r))

/-- The query heads of a group are those that its key-value head serves. -/
theorem overGroup_eq (g : Fin Hk) (term : Fin (Hk * G) → ℝ) :
    ∑ r, term (queryHead g r) = overGroup g term := by
  rw [overGroup, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single g]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [ite_eq_left]
    · rfl
    · exact kvHead_queryHead g r
  · intro other _ different
    refine Finset.sum_eq_zero fun r _ => ite_eq_right ?_
    rw [show kvHead (finProdFinEquiv (other, r)) = other from kvHead_queryHead other r]
    exact different
  · exact fun missing => absurd (Finset.mem_univ g) missing

end

theorem result_expected : ResultExpected := by
  intro B Hk G D Lq Lk input b d uncapped
  refine ⟨fun i h => ?_, fun j g => ⟨?_, ?_⟩⟩
  · exact Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ =>
      congrArg (· * input.k b j (kvHead h) d) (scoreGradient_eq input b h i j uncapped)
  · rw [← overGroup_eq]
    exact Finset.sum_congr (s₁ := Finset.univ) rfl fun r _ => Finset.sum_congr (s₁ := Finset.univ) rfl
      fun i _ => congrArg (· * input.q b i (queryHead g r) d) (scoreGradient_eq input b _ i j uncapped)
  · rw [← overGroup_eq]
    exact Finset.sum_congr (s₁ := Finset.univ) rfl fun r _ => Finset.sum_congr (s₁ := Finset.univ) rfl
      fun i _ => congrArg (· * input.dout b i (queryHead g r) d) (probability_eq input b _ i j)

section

variable {B Hk G D Lq Lk : ℕ} (input : Inputs ℝ B Hk G D Lq Lk) (b : Fin B)

theorem dq_magnitude (uncapped : input.softcap = 0) (i : Fin Lq) (h : Fin (Hk * G)) (d : Fin D) :
    input.scale.dq b i h d = ∑ j, scoreMagnitude input b h i j * |input.k b j (kvHead h) d| :=
  Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ =>
    congrArg (· * |input.k b j (kvHead h) d|) (scoreMagnitude_eq input b h i j uncapped)

theorem dk_magnitude (uncapped : input.softcap = 0) (j : Fin Lk) (g : Fin Hk) (d : Fin D) :
    input.scale.dk b j g d =
      overGroup g fun h => ∑ i, scoreMagnitude input b h i j * |input.q b i h d| := by
  rw [← overGroup_eq]
  exact Finset.sum_congr (s₁ := Finset.univ) rfl fun r _ => Finset.sum_congr (s₁ := Finset.univ) rfl
    fun i _ => congrArg (· * |input.q b i (queryHead g r) d|) (scoreMagnitude_eq input b _ i j uncapped)

theorem dv_magnitude (j : Fin Lk) (g : Fin Hk) (d : Fin D) :
    input.scale.dv b j g d =
      overGroup g fun h => ∑ i, probability input b h i j * |input.dout b i h d| := by
  rw [← overGroup_eq]
  exact Finset.sum_congr (s₁ := Finset.univ) rfl fun r _ => Finset.sum_congr (s₁ := Finset.univ) rfl
    fun i _ => congrArg (· * |input.dout b i (queryHead g r) d|) (probability_eq input b _ i j)

end

/-! ### Input ranges -/

theorem pre_expected : PreExpected := by
  intro B Hk G D Lq Lk input
  dsimp only [spec]
  norm_num [Numerics.sigmaRange]

theorem domain_expected : DomainExpected := by
  intro B Hk G D Lq Lk input uncapped plain
  rw [pre_expected, dq_dk_dv_pre_expected]
  have capped : input.flash.softcap = 0 := uncapped
  have slopes : input.flash.alibi_slopes = none := plain
  have scale : accumScale input.flash = input.scale_softmax := ite_eq_left capped
  rw [scale]
  simp only [SettingsInRange, capped, slopes]
  constructor
  · rintro ⟨q, k, v, s, o, t, m, few⟩
    refine ⟨fun zero => ?_, q, k, v, ⟨s, by norm_num, .inl trivial, fun _ given => nomatch given⟩, o, t, m,
      fun b => (few b).1, fun b => (few b).2, fun _ _ _ _ _ => trivial⟩
    have positive : (0 : ℝ) < 1 / 2 ^ 126 := by positivity
    linarith [s.1]
  · rintro ⟨-, q, k, v, ⟨s, -⟩, o, t, m, x, y, -⟩
    exact ⟨q, k, v, s, o, t, m, fun b => ⟨x b, y b⟩⟩

theorem tolerance_domain_expected : ToleranceDomainExpected := by
  intro B Hk G D Lq Lk
  refine ⟨fun input => and_congr Iff.rfl ?_, rfl, rfl, rfl⟩
  simp only [Inputs.ProbabilityInRange, probability_eq]
  norm_num

/-- Every key is seen, and every score is 4608. -/
def largeInput : Inputs ℝ 1 2 1 128 128 128 where
  q _ _ _ _ := 6
  k _ _ _ _ := 6
  v _ _ _ _ := 0
  scale_softmax := 1
  softcap := 0
  alibi_slopes := none
  window_size_left := -1
  window_size_right := -1
  dout _ _ _ _ := 6
  softmax_lse _ _ _ := 0
  delta _ _ _ := 0

theorem large_probability (b h i j) : probability largeInput b h i j = Real.exp 4608 := by
  have sees : Sees (largeInput.problem b) i j :=
    ⟨fun wide => absurd wide (show ¬(0 : ℤ) ≤ -1 by decide),
      fun wide => absurd wide (show ¬(0 : ℤ) ≤ -1 by decide)⟩
  have value : score (largeInput.problem b) h i j = 4608 := by
    have product : dotProduct (largeInput.problem b) h i j = ∑ _ : Fin 128, (6 : ℝ) * 6 := rfl
    have capped : softcapped 0 (1 * dotProduct (largeInput.problem b) h i j) - 0 = 4608 := by
      rw [product, softcapped, ite_eq_left rfl]
      norm_num
    exact capped
  rw [probability, ite_eq_left sees, value]
  exact congrArg Real.exp (sub_zero _)

theorem large_gradient : (2 : ℝ) ^ 128 < 128 * (Real.exp 4608 * 6) := by
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have growth : (2 : ℝ) ^ 128 ≤ Real.exp 4608 :=
    calc (2 : ℝ) ^ 128 ≤ Real.exp 1 ^ 128 := by gcongr
      _ = Real.exp 128 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp 4608 := Real.exp_le_exp.mpr (by norm_num)
  linarith [Real.exp_pos (4608 : ℝ)]

theorem lse_range_alone : LseRangeAlone := by
  have within : (spec 1 2 1 128 128 128).Pre () largeInput := by
    refine (pre_expected _ _ _ _ _ _ _).mpr ?_
    norm_num [largeInput]
  refine ⟨largeInput, within, (domain_expected _ _ _ _ _ _ _ rfl rfl).mp within, rfl, rfl, rfl, rfl,
    fun b j g d => ?_, fun b j h d => ?_, fun small => ?_⟩
  · have gradient : ((spec 1 2 1 128 128 128).f_math () largeInput).dv b j g d =
        128 * (Real.exp 4608 * 6) := by
      refine ((result_expected 1 2 1 128 128 128 largeInput b d rfl).2 j g).2.trans ?_
      rw [← overGroup_eq]
      simp only [large_probability]
      simp [largeInput]
    exact gradient ▸ large_gradient
  · have gradient : ((flashSpec 1 2 1 128 128 128).f_math (fun _ _ _ _ _ => 0) largeInput.flash).dv b j h d =
        128 * (Real.exp 4608 * 6) := by
      refine (dk_dv_expected 1 2 1 128 128 1 _ _ _ largeInput.flash b j h d).2.trans ?_
      have same (i) : Flash2.probability largeInput.flash b h i j = Real.exp 4608 :=
        large_probability b h i j
      simp only [same]
      simp [Inputs.flash, largeInput]
    exact gradient ▸ large_gradient
  · have bound := small 0 0 0 0
    rw [probability_eq, large_probability] at bound
    linarith [Real.add_one_le_exp (4608 : ℝ)]

/-! ### Launch and layout -/

theorem launch_expected : LaunchExpected := by
  intro B Hk G D Lq Lk
  refine ⟨_, rfl, rfl, fun env input => ?_⟩
  expand_launch
  simp only [AttnFwd.rowPlace, AttnFwd.SmallStorage, StorageServed]
  read_conditions
  try compare_conditions

def sampleEnv : SourceEnv where
  value name := ((AttnFwd.constants vars ++ [("stride_qb", 32768), ("stride_qh", 16384),
    ("stride_qm", 128), ("stride_kb", 32768), ("stride_kh", 16384), ("stride_kn", 128),
    ("stride_vb", 32768), ("stride_vh", 16384), ("stride_vn", 128), ("stride_dqb", 32768),
    ("stride_dqh", 16384), ("stride_dqm", 128), ("stride_dkb", 32768), ("stride_dkh", 16384),
    ("stride_dkn", 128), ("stride_dvb", 32768), ("stride_dvh", 16384), ("stride_dvn", 128),
    ("stride_dob", 32768), ("stride_doh", 16384), ("stride_dom", 128), ("stride_lse_b", 256),
    ("stride_lse_h", 128), ("stride_delta_b", 256), ("stride_delta_h", 128), ("max_seqlen_q", 128),
    ("max_seqlen_k", 128), ("gridDim.x", 2), ("gridDim.y", 2), ("gridDim.z", 1)]).lookup name).getD 0
  array _ _ := 0

def sampleInput : Inputs ℝ 1 2 1 128 128 128 where
  toBatchAttn := AttnFwd.sampleInput
  dout _ _ _ _ := 0
  softmax_lse _ _ _ := Real.log 128
  delta _ _ _ := 0

theorem sample_probability (b h i j) : probability sampleInput b h i j = Real.exp (0 - Real.log 128) := by
  obtain ⟨sees, value⟩ := AttnFwd.sample_score b h i j
  rw [probability, ite_eq_left (show Sees (sampleInput.problem b) i j from sees)]
  exact congrArg (fun x => Real.exp (x - Real.log 128)) value

theorem launch_exists : LaunchExists := by
  obtain ⟨layout, given, -, launches⟩ := launch_expected 1 2 1 128 128 128
  refine ⟨layout, sampleEnv, sampleInput, given, (launches _ _).mpr ?_, (and_congr (pre_expected _ _ _ _ _ _ _) Iff.rfl).mpr ?_,
    by decide, by decide⟩
  · dsimp only [sampleInput, AttnFwd.sampleInput]
    simp only [Shared.Flag, GridIs, Unused, tileCount, AttnFwd.rowPlace, AttnFwd.SmallStorage, StorageServed]
    decide +kernel
  · refine ⟨?_, fun b h i j => ?_⟩
    · have small : Real.log 128 ≤ 584 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have large : 0 ≤ Real.log 128 := Real.log_nonneg (by norm_num)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun b h i => ⟨?_, small⟩, ?_⟩ <;>
        norm_num [sampleInput, AttnFwd.sampleInput]
      linarith
    · rw [probability_eq, sample_probability]
      exact (Real.exp_le_one_iff.mpr (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 128 by norm_num)])).trans
        (by norm_num)

theorem layout_expected : LayoutExpected := by
  intro B Hk G D Lq Lk
  refine ⟨_, rfl, rfl, ?_⟩
  intro env input
  refine ⟨by passes_at 6, by derives_at 7; rfl, fun b i h d => by reads_at 0; rfl,
    fun b j g d => by reads_at 1; rfl, fun b j g d => by reads_at 2; rfl, fun b i h d => by reads_at 3; rfl,
    fun b i h => by reads_at 4; rfl, fun b i h => by reads_at 5; rfl,
    fun uncapped => ⟨fun b i h d => ?_, fun b j g d => ⟨?_, ?_⟩⟩⟩
  · writes_at 0 scaled by dq_magnitude input b uncapped i h d; rfl
  · writes_at 1 scaled by dk_magnitude input b uncapped j g d; rfl
  · writes_at 2 scaled by dv_magnitude input b j g d; rfl

theorem buffers_expected : BuffersExpected := by
  intro B Hk G D Lq Lk
  kernel_buffers

end AMDGPU.AITER.BwdNoncausal

end
