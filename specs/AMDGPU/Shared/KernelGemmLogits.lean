import AMDGPU.Shared.KernelGemmLogitsSpec
import AMDGPU.Shared.KernelGemmImpl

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

omit [LinearOrder 𝕜] in
theorem getAtOr_entry₃ {a b c : ℕ} (x : Tensor 𝕜 [a, b, c]) (i j k : ℕ) :
    Tensor.getAtOr x [i, j, k] 0 = entry₃ x i j k := by
  by_cases first : i < a <;> by_cases row : j < b <;> by_cases column : k < c <;>
    simp [Tensor.getAtOr, entry₃, entry₂, first, row, column]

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
    fun past inside => ?_, fun past past' => ?_⟩
  · rw [ite_eq_left inside]
    exact pagedMqaLogits_eq _ b t p slot page row sameSlot sameRow samePage
  · rw [ite_eq_right (Nat.not_lt.mpr past), ite_eq_left inside]
    exact score_eq _ _ _ rfl (funext fun d => getAtOr_entry₃ input.kv_cache 0 _ d) rfl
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

/-! ### Accepted inputs and launches -/

/-- Unfolds the precondition of a logits kernel and compares its conditions in order. -/
macro "compare_inputs" : tactic =>
  `(tactic| (
    dsimp only [sm90_fp8_mqa_logits_spec, sm90_fp8_paged_mqa_logits_spec, sm100_mqa_logits_spec,
      sm100_paged_mqa_logits_spec]
    compare_ranges))

theorem logits_pre_expected : LogitsPreExpected := by
  intro 𝕜 _ _ Sq H D Skv L logits input
  compare_inputs

theorem paged_logits_pre_expected : PagedLogitsPreExpected := by
  intro 𝕜 _ _ B Nn H D NP BS MB L S SPLIT logits input
  compare_inputs

theorem sm100_logits_pre_expected : Sm100LogitsPreExpected := by
  intro 𝕜 _ _ Sq H D Skv L S NQB R SPLIT BQ logits input
  compare_inputs

theorem sm100_paged_logits_pre_expected : Sm100PagedLogitsPreExpected := by
  intro 𝕜 _ _ Sq H D NP BS MB L S SPLIT logits input
  compare_inputs

/-- The launch of a logits kernel. -/
macro "logits_launch" : tactic =>
  `(tactic| (
    refine ⟨_, rfl, fun env logits input => ?_⟩
    expand_launch
    simp only [WorkersAre]
    read_conditions
    compare_conditions))

theorem logits_launch_expected : LogitsLaunchExpected := by
  intro 𝕜 _ _ Sq H D Skv L
  logits_launch

theorem paged_logits_launch_expected : PagedLogitsLaunchExpected := by
  intro 𝕜 _ _ B Nn H D NP BS MB L S SPLIT
  logits_launch

theorem sm100_logits_launch_expected : Sm100LogitsLaunchExpected := by
  intro 𝕜 _ _ Sq H D Skv L S NQB R SPLIT BQ
  logits_launch

theorem sm100_paged_logits_launch_expected : Sm100PagedLogitsLaunchExpected := by
  intro 𝕜 _ _ Sq H D NP BS MB L S SPLIT
  logits_launch

/-! ### Magnitudes and storage -/

section Magnitudes

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]

theorem logits_magnitude_eq {Sq H D Skv L : ℕ} (input : MqaLogitsIn 𝕜 Sq H D Skv) (logits : Tensor 𝕜 [Sq, L])
    (i : Fin Sq) (c : Fin L) :
    mqaLogits input.abs (fun i c => |logits i c|) i c = logitsMagnitude input logits i c :=
  ite_congr rfl (fun _ => score_eq _ _ _ rfl (funext fun _ => getAtOr_entry₂ _ _ _) rfl) fun _ => rfl

theorem paged_logits_magnitude_eq {B Nn H D NP BS MB L : ℕ} (SPLIT : ℕ)
    (input : PagedMqaLogitsIn 𝕜 B Nn H D NP BS MB) (logits : Tensor 𝕜 [B, Nn, L]) (b : Fin B) (t : Fin Nn)
    (p : Fin L) :
    (if (p : ℕ) < (Tensor.getOr (input.context_lens b) (Nn - 1) 0 + BS - 1) / BS * BS then
        pagedMqaLogits input.abs b t p
      else if (p : ℕ) < input.splits SPLIT b * SPLIT then pageZeroLogits input.abs b t p
      else |logits b t p|) = pagedLogitsMagnitude SPLIT input logits b t p :=
  ite_congr rfl (fun _ => score_eq _ _ _ rfl (funext fun _ => getAtOr_entry₃ _ _ _ _) rfl) fun _ =>
    ite_congr rfl (fun _ => score_eq _ _ _ rfl (funext fun _ => getAtOr_entry₃ _ _ _ _) rfl) fun _ => rfl

end Magnitudes

/-- Compares the box, the extents and the swizzle of a map with the expected ones. -/
macro "compare_map" : tactic =>
  `(tactic| (
    evaluate_storage
    simp [boxMap, keyRows, Shared.roundUp, add_sub_assoc]
    all_goals (split_ifs <;> first | (simp_all; done) | omega)))

/-- `reads_at n` for a tensor with a map. -/
macro "reads_boxes " position:num : tactic =>
  `(tactic| (refine reads_of $position rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry)
               (by compare_map) rfl rfl rfl rfl ?_)
             evaluate_layout))

/-- `maps_at n` proves `Maps` with the map at position `n` of the inputs. -/
macro "maps_at " position:num : tactic =>
  `(tactic| exact maps_of $position rfl rfl rfl (by compare_map))

/-! ### Layouts -/

theorem logits_layout_expected : LogitsLayoutExpected := by
  intro 𝕜 _ _ Sq H D Skv L
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  intro env logits input
  exact ⟨by passes_at 8, by passes_at 9, by passes_at 10, by passes_at 11,
    fun i h d => by reads_boxes 0; rfl,
    fun d j => by dequantizes_at 1, by maps_at 2, by maps_at 3, fun i h => by reads_boxes 4; rfl,
    fun i => by reads_at 5, fun i => by reads_at 6,
    fun i c => by reads_at 7, fun i c => by writes_stored 0 scaled by logits_magnitude_eq input logits i c⟩

theorem paged_logits_layout_expected : PagedLogitsLayoutExpected := by
  intro 𝕜 _ _ B Nn H D NP BS MB L S SPLIT
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  intro env logits input
  exact ⟨by passes_at 9, by passes_at 10, by passes_at 11, by passes_at 12, by passes_at 13,
    by passes_at 14, by passes_at 15, fun b t h d => by reads_boxes 0; rfl,
    fun d page j => by dequantizes_at 1, by maps_at 2,
    by maps_at 3, fun b t h => by reads_boxes 4; rfl, fun b t => by reads_at 5,
    fun b slot => by reads_at 6, fun worker part => by reads_at 7; rfl, fun b t p => by reads_at 8,
    fun b t p => by writes_stored 0 scaled by paged_logits_magnitude_eq SPLIT input.toPagedMqaLogitsIn logits b t p⟩

theorem sm100_logits_layout_expected : Sm100LogitsLayoutExpected := by
  intro 𝕜 _ _ Sq H D Skv L S NQB R SPLIT BQ
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  intro env logits input
  exact ⟨by passes_at 13, by passes_at 14, by passes_at 15, by passes_at 16, by passes_at 17,
    by passes_at 18, by passes_at 19, by passes_at 22, by derives_at 20; rfl, by derives_at 21; rfl,
    fun i h d => by dequantizes_at 0, fun d j => by dequantizes_at 1, by maps_at 3, by maps_at 4,
    by maps_at 5, by maps_at 6,
    fun i h => by reads_boxes 2; rfl, fun i => by reads_at 7, fun i => by reads_at 8,
    fun worker part => by reads_at 9; rfl, fun worker => by reads_at 10; rfl,
    fun part block => by reads_at 11; rfl, fun r c => by reads_at 12, fun r c => by writes_at 0⟩

theorem sm100_paged_logits_layout_expected : Sm100PagedLogitsLayoutExpected := by
  intro 𝕜 _ _ Sq H D NP BS MB L S SPLIT
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  intro env logits input
  exact ⟨by passes_at 12, by passes_at 13, by passes_at 14, by passes_at 15, by passes_at 16,
    by passes_at 17, fun t n h d => by dequantizes_at 0, fun d page j => by dequantizes_at 1, by maps_at 3,
    by maps_at 4, by maps_at 5,
    by maps_at 6, fun t n h => by reads_boxes 2; rfl, fun t n => by reads_at 7,
    fun t slot => by reads_at 8, fun t => by reads_at 9, fun worker part => by reads_at 10; rfl,
    fun t n p => by reads_at 11, fun t n p => by writes_at 0⟩

end AMDGPU.Shared.Gemm
