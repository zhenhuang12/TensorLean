import AMDGPU.Shared.KernelFlash2BwdSpec
import AMDGPU.Shared.KernelFlash2
import AMDGPU.Shared.KernelLayoutTactic

noncomputable section

namespace AMDGPU.Shared.Flash2

open Spec CUDA.flash_attention_2.src.csrc.flash_attn.src
open flash_bwd_launch_template

/-! ### Order of `dq_accum` -/

/-- The row and column with the digits of `m` and `n` at places of their own. -/
theorem accumPlace_digits (tiles m n : ℤ) (low : 0 ≤ m) (high : m < 32 * tiles) :
    accumPlace tiles m n =
      (m / 16 % 2 + 2 * (n / 8 % 4) + 8 * (n % 2) + 16 * (m / 8 % 2) + 32 * (m / 32),
        4 * (m % 8) + n / 2 % 4 + 32 * (n / 32)) := by
  have first : 0 ≤ n % 2 + 2 * (m / 8 % 2) + 4 * (m / 32) := by omega
  have last : n % 2 + 2 * (m / 8 % 2) + 4 * (m / 32) < 4 * tiles := by omega
  simp only [accumPlace, Int.add_mul_emod_self_left, Int.emod_eq_of_lt first last,
    Int.add_mul_ediv_left _ _ (show 4 * tiles ≠ 0 by omega), Int.ediv_eq_zero_of_lt first last]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

theorem row_digits {a b c d e a' b' c' d' e' : ℤ} (a_range : 0 ≤ a ∧ a < 2) (b_range : 0 ≤ b ∧ b < 4)
    (c_range : 0 ≤ c ∧ c < 2) (d_range : 0 ≤ d ∧ d < 2) (a_range' : 0 ≤ a' ∧ a' < 2)
    (b_range' : 0 ≤ b' ∧ b' < 4) (c_range' : 0 ≤ c' ∧ c' < 2) (d_range' : 0 ≤ d' ∧ d' < 2)
    (same : a + 2 * b + 8 * c + 16 * d + 32 * e = a' + 2 * b' + 8 * c' + 16 * d' + 32 * e') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
  omega

theorem accum_place_expected : AccumPlaceExpected := by
  intro tiles positive m n m' n' inside inside'
  rw [accumPlace_digits tiles m n (by omega) (by omega),
    accumPlace_digits tiles m' n' (by omega) (by omega)]
  refine ⟨by constructor <;> dsimp only <;> omega, fun same => ?_⟩
  have rows := congrArg Prod.fst same
  have columns := congrArg Prod.snd same
  dsimp only at rows columns
  obtain ⟨m16, n8, n1, m8, m32⟩ := row_digits (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) rows
  obtain ⟨m1, n2, n32⟩ : (m : ℤ) % 8 = m' % 8 ∧ (n : ℤ) / 2 % 4 = n' / 2 % 4 ∧
      (n : ℤ) / 32 = n' / 32 := by omega
  constructor <;> omega

theorem HasTile.naturals {env : SourceEnv} {tiles : ℕ} (tile : HasTile env tiles) :
    env.value "Kernel_traits.kBlockM" = (32 * tiles : ℕ) ∧
      env.value "Kernel_traits.AtomLayoutMdQ" = (2 : ℕ) ∧
      env.value "Kernel_traits.kNWarps" = (8 : ℕ) := by
  obtain ⟨-, blockM, rowAtoms, warps⟩ := tile
  exact ⟨by push_cast; exact blockM, rowAtoms, warps⟩

theorem accumOffset_eq {env : SourceEnv} {tiles : ℕ} (tile : HasTile env tiles) (b i h d : ℕ) :
    accumOffset env tiles b i h d =
      (paddedStart env b + (i : ℤ) / (32 * tiles) * (32 * tiles) +
        ((i : ℤ) % (32 * tiles) / 16 % 2 + 2 * ((d : ℤ) / 8 % 4) + 8 * ((d : ℤ) % 2) +
          16 * ((i : ℤ) % (32 * tiles) / 8 % 2) + 32 * ((i : ℤ) % (32 * tiles) / 32))) *
        (env.value "params.h" * env.value "params.d_rounded") + h * env.value "params.d_rounded" +
      (4 * ((i : ℤ) % (32 * tiles) % 8) + (d : ℤ) / 2 % 4 + 32 * ((d : ℤ) / 32)) := by
  have positive := tile.1
  rw [accumOffset, accumPlace_digits _ _ _ (Int.emod_nonneg _ (by omega))
    (Int.emod_lt_of_pos _ (by omega))]

/-- Closes the equation between a layout's offset in `dq_accum` and `accumOffset`. -/
macro "accum_order " tile:ident : tactic =>
  `(tactic| (
    obtain ⟨blockM, rowAtoms, warps⟩ := HasTile.naturals $tile
    rw [accumOffset_eq $tile]
    simp only [blockM, rowAtoms, warps, paddedStart]
    natural_division
    norm_num
    ring_nf
    try exact Or.inl trivial))

/-! ### Values -/

theorem dot_do_o_expected : DotDoOExpected := fun _ _ _ _ _ _ _ _ _ _ => rfl

theorem dot_do_o_state_expected : DotDoOStateExpected := by
  intro B H D seqlen_q clear state input b i h d
  constructor <;> intro flag <;> simp [flash_bwd_dot_do_o_kernel_spec, flag]

section Gradients

variable {B Hk G D Lk Nsplit : ℕ} {seqlen_q seqlen_k : Fin B → ℕ}
  (input : flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In ℝ B Hk G D Lk Nsplit seqlen_q seqlen_k)
  (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (j : Fin (seqlen_k b))

theorem probability_eq : (input.PdS b).2.1 h i j = probability input b h i j := by
  have value : (input.PdS b).2.1 h i j = if !flash.visible (input.problem b) h i j then 0 else
      Real.exp (flash.scores (input.problem b) h i j - input.softmax_lse b h i) := rfl
  rw [value, scores_expected, probability]
  by_cases sees : Sees (input.problem b) i j
  · simp [(visible_expected _ _ _ _ _ _ h i j).mpr sees, sees]
  · have hidden : flash.visible (input.problem b) h i j = false :=
      Bool.eq_false_iff.mpr fun visible => sees ((visible_expected _ _ _ _ _ _ h i j).mp visible)
    simp [hidden, sees]

theorem dscores_eq_deriv : flash.dscores (input.problem b) h i j =
    deriv (fun product => softcapped input.softcap (input.scale_softmax * product))
      (dotProduct (input.problem b) h i j) := by
  have slope := (dscores_expected _ _ _ _ _ (input.problem b) h i j).add_const
    (alibiBias (input.problem b) h i j)
  simp only [sub_add_cancel] at slope
  exact slope.deriv.symm

theorem productGradient_eq : (input.PdS b).2.2 h i j = productGradient input b h i j := by
  have value : (input.PdS b).2.2 h i j = (input.PdS b).2.1 h i j *
      (∑ d, input.dout b i h d * input.v b j (kvHead h) d - input.dsoftmax_sum b h i) *
      flash.dscores (input.problem b) h i j := rfl
  rw [value, probability_eq, dscores_eq_deriv, productGradient]

/-- A key outside the split contributes nothing to a sum over the split. -/
theorem in_split_term (s : Fin Nsplit) (value expected factor : ℝ) (same : value = expected) :
    (if !decide (Tensor.getOr input.keySplit j s = s) then 0 else value) * factor =
      open Classical in
      if ∀ inside : (j : ℕ) < Lk, input.keySplit ⟨j, inside⟩ = s then expected * factor else 0 := by
  have selected : Tensor.getOr input.keySplit j s = s ↔
      ∀ inside : (j : ℕ) < Lk, input.keySplit ⟨j, inside⟩ = s := by
    by_cases inside : (j : ℕ) < Lk <;> simp [Tensor.getOr, inside]
    rfl
  by_cases inSplit : ∀ inside : (j : ℕ) < Lk, input.keySplit ⟨j, inside⟩ = s
  · rw [ite_eq_left inSplit]
    simp [selected.mpr inSplit, same]
  · rw [ite_eq_right inSplit]
    simp [mt selected.mp inSplit]

end Gradients

theorem dq_accum_expected : DqAccumExpected := by
  intro B Hk G D Lk Nsplit seqlen_q seqlen_k state input s b i h d
  have value : (flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec (𝕜 := ℝ) B Hk G D Lk Nsplit
      seqlen_q seqlen_k).f_machine state input s b i h d = state s b i h d +
        (∑ j : Fin (seqlen_k b), (if !decide (Tensor.getOr input.keySplit j s = s) then 0
          else (input.PdS b).2.2 h i j) * input.k b j (kvHead h) d) / accumScale input := rfl
  rw [value, splitGradient]
  congr 2
  exact Finset.sum_congr rfl fun j _ => in_split_term input b j s _ _ _ (productGradient_eq input b h i j)

theorem dk_dv_expected : DkDvExpected := by
  intro B Hk G D Lk Nsplit seqlen_q seqlen_k state input b j h d
  constructor
  · exact Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
      congrArg (· * input.q b i h d) (productGradient_eq input b h i j)
  · exact Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
      congrArg (· * input.dout b i h d) (probability_eq input b h i j)

theorem convert_dq_expected : ConvertDqExpected := by
  intro Nsplit B H D seqlen_q input b i h d
  exact Finset.mul_sum _ _ _

/-! ### Magnitudes -/

section Magnitudes

variable {B Hk G D Lk Nsplit : ℕ} {seqlen_q seqlen_k : Fin B → ℕ}
  (input : flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In ℝ B Hk G D Lk Nsplit seqlen_q seqlen_k)
  (b : Fin B)

theorem productMagnitude_eq (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (j : Fin (seqlen_k b)) :
    (input.PdSScale b).2.2 h i j = productMagnitude input b h i j := by
  have value : (input.PdSScale b).2.2 h i j = (input.PdS b).2.1 h i j *
      (∑ d, |input.dout b i h d| * |input.v b j (kvHead h) d| + |input.dsoftmax_sum b h i|) *
      |flash.dscores (input.problem b) h i j| := rfl
  rw [value, probability_eq, dscores_eq_deriv, productMagnitude]

theorem dk_magnitude_eq (j : Fin (seqlen_k b)) (h : Fin (Hk * G)) (d : Fin D) :
    input.scale.dk b j h d = dkMagnitude input b j h d :=
  Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    congrArg (· * |input.q b i h d|) (productMagnitude_eq input b h i j)

theorem dv_magnitude_eq (j : Fin (seqlen_k b)) (h : Fin (Hk * G)) (d : Fin D) :
    input.scale.dv b j h d = dvMagnitude input b j h d :=
  Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    congrArg (· * |input.dout b i h d|) (probability_eq input b h i j)

theorem dq_magnitude_eq (state) (s : Fin Nsplit) (i : Fin (seqlen_q b)) (h : Fin (Hk * G))
    (d : Fin D) : input.dqScale state s b i h d = dqMagnitude input state s b i h d := by
  have value : input.dqScale state s b i h d = |state s b i h d| +
      (∑ j : Fin (seqlen_k b), (if !decide (Tensor.getOr input.keySplit j s = s) then 0
        else (input.PdSScale b).2.2 h i j) * |input.k b j (kvHead h) d|) / |accumScale input| := rfl
  rw [value, dqMagnitude]
  congr 2
  exact Finset.sum_congr rfl fun j _ => in_split_term input b j s _ _ _ (productMagnitude_eq input b h i j)

end Magnitudes

/-! ### Launches and input ranges -/

/-- Unfolds the shared conditions of the FlashAttention launches and compares them in order. -/
macro "launch_conditions" : tactic =>
  `(tactic| (
    expand_launch
    simp only [HeadRounded, HeadFits, QueryRows, RowsWithinTotal, accumRows, AccumTile, WithinLongest,
      WindowMatchesBuild, EvenHead, EvenBlocks]
    read_conditions
    try compare_conditions))

theorem dot_do_o_launch_expected : DotDoOLaunchExpected := by
  intro B H D seqlen_q clear
  cases clear <;> refine ⟨_, rfl, rfl, fun env state input => ⟨by passes_at 18, ?_⟩⟩ <;>
    launch_conditions

theorem dq_dk_dv_launch_expected : DqDkDvLaunchExpected := by
  intro B Hk G D Lk Nsplit seqlen_q seqlen_k
  refine ⟨_, rfl, rfl, fun env state input => ⟨by passes_at 28, by passes_at 29, ?_⟩⟩
  launch_conditions

theorem convert_dq_launch_expected : ConvertDqLaunchExpected := by
  intro Nsplit B H D seqlen_q
  refine ⟨_, rfl, rfl, fun env input => ?_⟩
  launch_conditions

theorem dot_do_o_pre_expected : DotDoOPreExpected := by
  intro B H D seqlen_q clear state input
  dsimp only [flash_bwd_dot_do_o_kernel_spec]
  compare_ranges

theorem dq_dk_dv_pre_expected : DqDkDvPreExpected := by
  intro B Hk G D Lk Nsplit seqlen_q seqlen_k state input
  dsimp only [flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec, SettingsInRange]
  simp only [and_assoc]
  compare_ranges

theorem convert_dq_pre_expected : ConvertDqPreExpected := by
  intro Nsplit B H D seqlen_q input
  dsimp only [flash_bwd_convert_dq_kernel_spec]
  compare_ranges

/-! ### Layouts -/

theorem dot_do_o_layout_expected : DotDoOLayoutExpected := by
  intro B H D seqlen_q clear
  cases clear <;> refine ⟨_, rfl, rfl, ?_⟩ <;> intro env tiles tile state input
  · refine ⟨fun b => by derives_at 2; rfl, by passes_at 3, by passes_at 4, ?_, ?_, ?_, ?_,
      fun b i h d => by simp⟩
    · intro b i h d
      reads_at 0; rfl
    · intro b i h d
      reads_at 1; rfl
    · intro b i h d
      reads_at 23; accum_order tile
    · intro b i h
      writes_at 0; rfl
  · refine ⟨fun b => by derives_at 2; rfl, by passes_at 3, by passes_at 4, ?_, ?_, ?_, ?_,
      fun b i h d _ => ?_⟩
    · intro b i h d
      reads_at 0; rfl
    · intro b i h d
      reads_at 1; rfl
    · intro b i h d
      reads_at 23; accum_order tile
    · intro b i h
      writes_at 0; rfl
    · writes_at 1; accum_order tile

theorem dq_dk_dv_layout_expected : DqDkDvLayoutExpected := by
  intro B Hk G D Lk Nsplit seqlen_q seqlen_k
  refine ⟨_, rfl, rfl, ?_⟩
  intro env tiles tile state input
  refine ⟨fun b => by derives_at 3; rfl, fun b => by derives_at 4; rfl, by derives_at 15; rfl,
    fun key => by derives_at 14; rfl, ?_, ?_, ?_, ?_, by passes_at 5, by passes_at 8, by passes_at 6,
    by passes_at 7,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b i h d
    reads_at 0; rfl
  · intro b j g d
    reads_at 1; rfl
  · intro b j g d
    reads_at 2; rfl
  · intro b i h d
    reads_at 10; rfl
  · intro b h
    refine reads_of 9 rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl rfl ?_ rfl rfl ?_)
    · exact optional_entries input.alibi_slopes b h
    · evaluate_layout
  · intro b i h
    reads_at 11; rfl
  · intro b i h
    reads_at 12; rfl
  · intro s b i h d
    reads_at 13; accum_order tile
  · intro s b i h d
    writes_at 0 scaled by dq_magnitude_eq input b state s i h d; accum_order tile
  · intro b j h d
    writes_at 1 scaled by dk_magnitude_eq input b j h d; rfl
  · intro b j h d
    writes_at 2 scaled by dv_magnitude_eq input b j h d; rfl

theorem convert_dq_layout_expected : ConvertDqLayoutExpected := by
  intro Nsplit B H D seqlen_q
  refine ⟨_, rfl, rfl, ?_⟩
  intro env tiles tile input
  refine ⟨fun b => by derives_at 1; rfl, by passes_at 3, by passes_at 2, ?_, ?_⟩
  · intro s b i h d
    reads_at 0; accum_order tile
  · intro b i h d
    writes_at 0 scaled by rfl; rfl

end AMDGPU.Shared.Flash2
