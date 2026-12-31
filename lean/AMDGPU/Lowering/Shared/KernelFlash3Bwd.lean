import AMDGPU.Lowering.Shared.KernelFlash3BwdSpec
import AMDGPU.Lowering.Shared.KernelFlash3
import AMDGPU.Lowering.Shared.KernelLayoutTactic

noncomputable section

namespace AMDGPU.Shared.Flash3

open Spec CUDA.flash_attention_3.src.hopper
open flash_bwd_preprocess_kernel flash_bwd_kernel_sm90 flash_bwd_postprocess_kernel

/-! ### Order of the accumulators -/

/-- The place with the digits of `m` and `n` apart. -/
theorem warpgroupPlace_digits (m n : ℕ) : warpgroupPlace m n =
    m % 64 / 16 * 128 + m % 8 * 16 + n % 8 / 2 * 4 + m % 16 / 8 * 2 + n % 2 + n / 8 * 512 := by
  simp only [warpgroupPlace]
  omega

theorem place_digits {a b c d e f a' b' c' d' e' f' : ℕ} (b_lt : b < 8) (c_lt : c < 4) (d_lt : d < 2)
    (e_lt : e < 2) (a_lt : a < 4) (b_lt' : b' < 8) (c_lt' : c' < 4) (d_lt' : d' < 2) (e_lt' : e' < 2)
    (a_lt' : a' < 4) (same : a * 128 + b * 16 + c * 4 + d * 2 + e + f * 512 =
      a' * 128 + b' * 16 + c' * 4 + d' * 2 + e' + f' * 512) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' := by
  omega

theorem warpgroup_place_expected : WarpgroupPlaceExpected := by
  intro m n m' n'
  rw [warpgroupPlace_digits, warpgroupPlace_digits]
  constructor
  · intro same
    obtain ⟨m16, m1, n2, m8, n1, n8⟩ := place_digits (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) same
    constructor <;> omega
  · rintro ⟨rows, rfl⟩
    have low : m % 8 = m' % 8 := by omega
    have middle : m % 16 = m' % 16 := by omega
    rw [rows, low, middle]

/-- Closes the equation between a layout's offset in an accumulator and `AccumTile.offset`, once the
orientation of the product is known. -/
macro "accumulator_order" : tactic =>
  `(tactic| (
    simp only [AccumTile.offset, dqTile, dkvTile, warpgroupPlace_digits, reduceIte, Bool.false_eq_true]
    natural_division
    ring))

macro "dq_order " env:ident rows:ident columns:ident groups:ident along:ident : tactic =>
  `(tactic| (
    by_cases swapped : SourceEnv.value $env "CollectiveMainloop.dQ_swapAB" ≠ 0
    · simp only [$rows:ident, $columns:ident, $groups:ident, $along:ident, eq_true swapped, decide_true, ite_true]
      accumulator_order
    · simp only [$rows:ident, $columns:ident, $groups:ident, $along:ident, eq_false swapped, decide_false, ite_false]
      accumulator_order))

macro "dkv_order " rows:ident columns:ident groups:ident along:ident : tactic =>
  `(tactic| (
    simp only [$rows:ident, $columns:ident, $groups:ident, $along:ident]
    accumulator_order))

/-! ### Preprocess -/

theorem preprocess_rows_expected : PreprocessRowsExpected := by
  intro B H D Dv Lq R NM state input b h i row after same inside
  have both : (i : ℕ) < input.seqlen_q[b] ∧ (i : ℕ) < Lq := ⟨inside, same ▸ row.isLt⟩
  have index : (⟨i, both.2⟩ : Fin Lq) = row := Fin.ext same
  refine ⟨?_, fun bottom => ?_, fun lse finite => ?_⟩
  · exact (dite_eq_left both).trans (by rw [index])
  · refine (dite_eq_left both).trans ?_
    rw [index]
    change (((WithBot.unbotD 0 (input.softmax_lse b h row)) / Real.log 2 : ℝ) : WithTop ℝ) = _
    rw [bottom, WithBot.unbotD_bot, zero_div]
  · refine (dite_eq_left both).trans ?_
    rw [index]
    change (((WithBot.unbotD 0 (input.softmax_lse b h row)) / Real.log 2 : ℝ) : WithTop ℝ) = _
    rw [finite, WithBot.unbotD_coe]

theorem preprocess_padding_expected : PreprocessPaddingExpected := by
  intro B H D Dv Lq R NM state input b h i after outside
  have not_both : ¬ ((i : ℕ) < input.seqlen_q[b] ∧ (i : ℕ) < Lq) := by
    rintro ⟨inside, inside'⟩
    exact outside.elim (not_le.mpr inside) (not_le.mpr inside')
  exact ⟨dite_eq_right not_both, dite_eq_right not_both⟩

theorem preprocess_state_expected : PreprocessStateExpected := by
  intro B H D Dv Lq R NM state input
  refine ⟨fun b h i d => ⟨fun clear => ?_, fun keep => ?_⟩, fun absent => ?_, fun old present => ?_⟩
  · simp [FlashAttnBwdPreprocess_spec, clear]
  · simp [FlashAttnBwdPreprocess_spec, keep]
  · simp [FlashAttnBwdPreprocess_spec, absent]
  · exact ⟨_, by simp only [FlashAttnBwdPreprocess_spec, present, Option.map_some]; rfl,
      fun _ _ _ => rfl⟩

theorem preprocess_layout_expected : PreprocessLayoutExpected := by
  intro B H D Dv Lq R NM
  refine ⟨_, rfl, rfl, ?_⟩
  intro env state input b h i row e d m
  refine ⟨by passes_at 10, by derives_at 3; rfl, by derives_at 9; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · reads_at 0; rfl
  · reads_at 1; rfl
  · reads_at 2; rfl
  · writes_at 0; rfl
  · writes_at 1; rfl
  · reads_at 6; rfl
  · writes_at 2; rfl
  · refine writes_of 3 rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl ?_ rfl ?_)
    · exact optional_entries₃ _ m b h
    · evaluate_layout; rfl

/-! ### Gradients -/

theorem gradients_state_expected : GradientsStateExpected := fun _ _ _ _ _ _ _ _ _ _ _ => rfl

/-- An optional tensor of each problem, its second dimension the problem's own. -/
theorem heads_first_entries {B l n : ℕ} {m : Fin B → ℕ}
    (tensor : Option ((b : Fin B) → Tensor ℝ [l, m b, n])) (b : Fin B) (i : Fin l) (j : Fin (m b))
    (k : Fin n) : tensor.entries b i j k = tensor.map fun given => given b i j k := by
  cases tensor <;> rfl

theorem rows_first_entries {B m n : ℕ} {l : Fin B → ℕ}
    (tensor : Option ((b : Fin B) → Tensor ℝ [l b, m, n])) (b : Fin B) (i : Fin (l b)) (j : Fin m)
    (k : Fin n) : tensor.entries b i j k = tensor.map fun given => given b i j k := by
  cases tensor <;> rfl

theorem gradients_layout_expected : GradientsLayoutExpected := by
  intro B Hk G D Dv NM NN seqlen_q seqlen_k
  refine ⟨_, rfl, rfl, ?_⟩
  intro env blockM blockN headDim warpgroups atomsM atomsN rowsM rowsN columns groups alongM alongN
    state input b h g i j d e
  have columns' : env.array "CollectiveMainloop.TileShape_MNK" (2 : ℕ) = headDim := columns
  refine ⟨by derives_at 3; rfl, by derives_at 4; rfl, by passes_at 5, by passes_at 6, by passes_at 7,
    by passes_at 8, by passes_at 9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · reads_at 0; rfl
  · reads_at 1; rfl
  · reads_at 2; rfl
  · reads_at 10; rfl
  · reads_at 11; rfl
  · reads_at 12; rfl
  · reads_at 13; dq_order env rowsM columns' groups alongM
  · writes_at 0; dq_order env rowsM columns' groups alongM
  · refine reads_of 14 rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl ?_ rfl ?_)
    · exact heads_first_entries _ b g j d
    · evaluate_layout; dkv_order rowsN columns' groups alongN
  · refine writes_of 1 rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl ?_ rfl ?_)
    · exact heads_first_entries _ b g j d
    · evaluate_layout; dkv_order rowsN columns' groups alongN
  · refine reads_of 15 rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl ?_ rfl ?_)
    · exact heads_first_entries _ b g j e
    · evaluate_layout; dkv_order rowsN columns' groups alongN
  · refine writes_of 2 rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl ?_ rfl ?_)
    · exact heads_first_entries _ b g j e
    · evaluate_layout; dkv_order rowsN columns' groups alongN
  · refine writes_of 3 rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl ?_ rfl ?_)
    · exact rows_first_entries _ b j g d
    · evaluate_layout; rfl
  · refine writes_of 4 rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl ?_ rfl ?_)
    · exact rows_first_entries _ b j g e
    · evaluate_layout; rfl

/-! ### Postprocess -/

theorem postprocess_expected : PostprocessExpected := fun _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem postprocess_layout_expected : PostprocessLayoutExpected := by
  intro B H L D seqlen_q
  refine ⟨_, rfl, rfl, ?_⟩
  intro env tile rows columns width warpgroups transposed state input b h i d
  refine ⟨by passes_at 18, by derives_at 19; rfl, ?_, ?_⟩
  · reads_at 0
    obtain ⟨tileRows, tileColumns, orientation, tileWidth, tileWarpgroups⟩ := tile
    cases orientation
    · have straight : ¬ env.value "dQ_swapAB" ≠ 0 := by simpa using transposed
      simp only [rows, columns, width, warpgroups, eq_false straight, ite_false, blockStart]
      accumulator_order
    · have swapped : env.value "dQ_swapAB" ≠ 0 := by simpa using transposed
      simp only [rows, columns, width, warpgroups, eq_true swapped, ite_true, blockStart]
      accumulator_order
  · writes_at 0; rfl

end AMDGPU.Shared.Flash3
