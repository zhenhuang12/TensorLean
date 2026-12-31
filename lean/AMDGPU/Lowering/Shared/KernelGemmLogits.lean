import AMDGPU.Lowering.Shared.KernelGemmLogitsSpec
import AMDGPU.Lowering.Shared.KernelLayoutTactic

noncomputable section

namespace AMDGPU.Shared.Gemm

open Spec CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls
open sm90_fp8_mqa_logits sm90_fp8_paged_mqa_logits sm100_mqa_logits

/-! ### Values -/

section Values

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]

theorem getOr_eq {α : Type} {n : ℕ} (x : Tensor α [n]) (i : Fin n) {place : ℕ} (same : (i : ℕ) = place)
    (fill : α) : Tensor.getOr x place fill = x i := by
  subst same
  exact dite_eq_left i.isLt

omit [LinearOrder 𝕜] in
theorem getAtOr_row {m n : ℕ} (x : Tensor 𝕜 [m, n]) (i : Fin m) {place : ℕ} (same : (i : ℕ) = place)
    (j : Fin n) : Tensor.getAtOr x [place, j] 0 = x i j := by
  subst same
  simp [Tensor.getAtOr]

omit [LinearOrder 𝕜] in
theorem getAtOr_block {l m n : ℕ} (x : Tensor 𝕜 [l, m, n]) (i : Fin l) (j : Fin m) {block row : ℕ}
    (sameBlock : (i : ℕ) = block) (sameRow : (j : ℕ) = row) (k : Fin n) :
    Tensor.getAtOr x [block, row, k] 0 = x i j k := by
  subst sameBlock sameRow
  simp [Tensor.getAtOr]

/-- The score as the specifications write it. -/
def tensorScore {H D : ℕ} (query : Tensor 𝕜 [H, D]) (key : Tensor 𝕜 [D]) (weight : Tensor 𝕜 [H]) : 𝕜 :=
  Tensor.matmul (Tensor.relu (Tensor.matmul query key)) weight

theorem score_eq {H D : ℕ} (query : Tensor 𝕜 [H, D]) (key : Tensor 𝕜 [D]) (weight : Tensor 𝕜 [H])
    {query' : Tensor 𝕜 [H, D]} {key' : Tensor 𝕜 [D]} {weight' : Tensor 𝕜 [H]} (queries : query = query')
    (keys : key = key') (weights : weight = weight') :
    tensorScore query key weight = headScore query' key' weight' := by
  subst queries keys weights
  rfl

theorem pagedMqaLogits_eq {B Nn H D NP BS MB L : ℕ} (input : PagedMqaLogitsIn 𝕜 B Nn H D NP BS MB)
    (b : Fin B) (t : Fin Nn) (p : Fin L) (slot : Fin MB) (page : Fin NP) (row : Fin BS)
    (sameSlot : (slot : ℕ) = p / BS) (sameRow : (row : ℕ) = p % BS)
    (samePage : input.block_table b slot = page) :
    pagedMqaLogits input b t p = headScore (input.q b t) (input.kv_cache page row) (input.weights b t) := by
  refine score_eq _ _ _ rfl (funext fun d => getAtOr_block input.kv_cache page row ?_ sameRow d) rfl
  exact (congrArg Int.toNat ((getOr_eq (input.block_table b) slot sameSlot 0).trans samePage)).symm

end Values

theorem logits_expected : LogitsExpected := by
  intro 𝕜 _ _ Sq H D Skv L logits input i c
  constructor
  · intro j same inside
    refine (ite_eq_left (same ▸ inside)).trans ?_
    exact score_eq _ _ _ rfl (funext fun d => getAtOr_row input.kv j same d) rfl
  · intro outside
    exact ite_eq_right (Nat.not_lt.mpr outside)

theorem paged_logits_expected : PagedLogitsExpected := by
  intro 𝕜 _ _ B Nn H D NP BS MB L S SPLIT logits input b t last p isLast after pagesEnd splitsEnd
  have length : Tensor.getOr (input.context_lens b) (Nn - 1) 0 = input.context_lens b last :=
    getOr_eq _ last (by omega) 0
  have value : after b t p = if (p : ℕ) < pagesEnd then pagedMqaLogits input.toPagedMqaLogitsIn b t p
      else if (p : ℕ) < splitsEnd then pageZeroLogits input.toPagedMqaLogitsIn b t p
      else logits b t p := by
    simp only [pagesEnd, splitsEnd, blocksFor, ← length]
    rfl
  rw [value]
  refine ⟨fun slot page row sameSlot sameRow samePage inside => ?_,
    fun page row first sameRow past inside => ?_, fun past past' => ?_⟩
  · rw [ite_eq_left inside]
    exact pagedMqaLogits_eq _ b t p slot page row sameSlot sameRow samePage
  · rw [ite_eq_right (Nat.not_lt.mpr past), ite_eq_left inside]
    exact score_eq _ _ _ rfl (funext fun d => getAtOr_block input.kv_cache page row first sameRow d) rfl
  · rw [ite_eq_right (Nat.not_lt.mpr past), ite_eq_right (Nat.not_lt.mpr past')]

theorem sm100_logits_expected : Sm100LogitsExpected := by
  intro 𝕜 _ _ Sq H D Skv L S NQB R SPLIT BQ logits input r c row sameRow after
  have start := getOr_eq input.cu_seq_len_k_start row sameRow 0
  have stop := getOr_eq input.cu_seq_len_k_end row sameRow 0
  have value : after r c = if input.cu_seq_len_k_start row + (c : ℕ) < input.cu_seq_len_k_end row then
      if (r : ℕ) < Sq then
        tensorScore (H := H) (D := D) (fun h d => Tensor.getAtOr input.q [r, h, d] 0)
          (fun d => Tensor.getAtOr input.kv [input.cu_seq_len_k_start row + (c : ℕ), d] 0)
          fun h => Tensor.getAtOr input.weights [r, h] 0
      else 0
    else logits r c := by
    rw [← start, ← stop]
    rfl
  rw [value]
  refine ⟨fun j same inside => ⟨fun real => ?_, fun padding => ?_⟩, fun outside =>
    ite_eq_right (Nat.not_lt.mpr outside)⟩
  · rw [ite_eq_left (same ▸ inside), ite_eq_left real]
    have place : (row : ℕ) = r := by omega
    exact score_eq _ _ _ (funext fun h => funext fun d => getAtOr_block input.q row h place rfl d)
      (funext fun d => getAtOr_row input.kv j same d)
      (funext fun h => getAtOr_row input.weights row place h)
  · rw [ite_eq_left (same ▸ inside), ite_eq_right (Nat.not_lt.mpr padding)]

theorem sm100_paged_logits_expected : Sm100PagedLogitsExpected := by
  intro 𝕜 _ _ Sq H D NP BS MB L S SPLIT logits input t n p
  constructor
  · intro slot page row sameSlot sameRow samePage inside
    exact (ite_eq_left inside).trans
      (pagedMqaLogits_eq input.toPagedMqaLogitsIn t n p slot page row sameSlot sameRow samePage)
  · intro outside
    exact ite_eq_right (Nat.not_lt.mpr outside)

/-! ### Layouts -/

theorem dequantizes_of {State In Out β : Type} {layout : Spec.Layout State In Out} {env : SourceEnv}
    {state : State} {input : In} {index : List ℕ} {value : β} {number : ℚ} (position : ℕ)
    {view : TensorLayout (State × In)} {stored : Layout.Expr} {entry : view.α}
    (found : layout.inputs[position]? = some view) (scalar : view.f_layout.isNone)
    (storedEntry : entryAt? view.shape view.var index = some stored)
    (valueEntry : entryAt? view.shape (view.tensor (state, input)) index = some entry)
    (same : view.α = β) (valueEq : cast same entry = value)
    (storedEq : scaledValue env stored = number) :
    Dequantizes layout env state input index value number :=
  ⟨view, List.mem_of_getElem? found, scalar, by rw [storedEntry, Option.map_some, storedEq], same,
    by rw [valueEntry, Option.map_some, valueEq]⟩

/-- `dequantizes_at n` proves `Dequantizes` with the entry at position `n` of the inputs. -/
macro "dequantizes_at " position:num : tactic =>
  `(tactic| exact dequantizes_of $position rfl rfl (by read_entry) (by read_entry) rfl rfl rfl)

theorem logits_layout_expected : LogitsLayoutExpected := by
  intro 𝕜 _ _ Sq H D Skv L
  refine ⟨_, rfl, rfl, ?_⟩
  intro env logits input i h d j c
  exact ⟨by passes_at 8, by passes_at 9, by passes_at 10, by passes_at 11, by reads_at 0; rfl,
    by dequantizes_at 1, by reads_at 4; rfl, by reads_at 5, by reads_at 6, by reads_at 7,
    by writes_at 0⟩

theorem paged_logits_layout_expected : PagedLogitsLayoutExpected := by
  intro 𝕜 _ _ B Nn H D NP BS MB L S SPLIT
  refine ⟨_, rfl, rfl, ?_⟩
  intro env logits input b t h d page j slot worker part p
  exact ⟨by passes_at 9, by passes_at 10, by passes_at 11, by passes_at 12, by passes_at 13,
    by passes_at 14, by passes_at 15, by reads_at 0; rfl, by dequantizes_at 1, by reads_at 4; rfl,
    by reads_at 5, by reads_at 6, by reads_at 7; rfl, by reads_at 8, by writes_at 0⟩

theorem sm100_logits_layout_expected : Sm100LogitsLayoutExpected := by
  intro 𝕜 _ _ Sq H D Skv L S NQB R SPLIT BQ
  refine ⟨_, rfl, rfl, ?_⟩
  intro env logits input i h d j worker part block r c
  exact ⟨by passes_at 13, by passes_at 14, by passes_at 15, by passes_at 16, by passes_at 17,
    by passes_at 18, by passes_at 19, by passes_at 22, by derives_at 20; rfl, by derives_at 21; rfl,
    by dequantizes_at 0, by dequantizes_at 1, by reads_at 2; rfl, by reads_at 7, by reads_at 8,
    by reads_at 9; rfl, by reads_at 10; rfl, by reads_at 11; rfl, by reads_at 12, by writes_at 0⟩

theorem sm100_paged_logits_layout_expected : Sm100PagedLogitsLayoutExpected := by
  intro 𝕜 _ _ Sq H D NP BS MB L S SPLIT
  refine ⟨_, rfl, rfl, ?_⟩
  intro env logits input t n h d page j slot worker part p
  exact ⟨by passes_at 12, by passes_at 13, by passes_at 14, by passes_at 15, by passes_at 16,
    by passes_at 17, by dequantizes_at 0, by dequantizes_at 1, by reads_at 2; rfl, by reads_at 7,
    by reads_at 8, by reads_at 9, by reads_at 10; rfl, by reads_at 11, by writes_at 0⟩

end AMDGPU.Shared.Gemm
