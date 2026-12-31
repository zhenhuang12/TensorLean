import AMDGPU.Shared.KernelGemmImplSpec
import AMDGPU.Shared.KernelGemm
import AMDGPU.Shared.KernelLayoutTactic

noncomputable section

namespace AMDGPU.Shared.Gemm

open Spec CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types

section Values

variable {𝕜 : Type} [Field 𝕜] {M N K G : ℕ} {Ks : Fin G → ℕ}

theorem added_result (fills : Bool) (alpha : 𝕜) (t : GemmType) (p : GemmIn 𝕜 M N K G Ks t)
    (old after : Fin (t.dGroups G) → Fin M → Fin N → 𝕜)
    (value : ∀ g m n, after g m n = old g m n + alpha * gemm t p g m n) :
    GemmResult true fills alpha t p old after := by
  intro g m n
  rw [ite_eq_left rfl, value, gemm_expected]

/-- The rows a kernel does not fill keep the old `D`. -/
theorem stored_result (fills : Bool) (alpha : 𝕜) (t : GemmType) (p : GemmIn 𝕜 M N K G Ks t)
    (old value : Tensor 𝕜 [t.dGroups G, M, N]) (keeps : fills = false ∨ t ≠ .mGroupedContiguous)
    (valueEq : ∀ g m n, value g m n = alpha * gemm t p g m n) :
    GemmResult false fills alpha t p old (stored t p value old) := by
  intro g m n
  have rows := stored_expected 𝕜 M N K G Ks t p value old g m n
  have unwritten : unwrittenRow fills alpha t p old g m n = old g m n := by
    cases t with
    | mGroupedContiguous =>
      obtain rfl := keeps.resolve_right (fun different => different rfl)
      rfl
    | _ => rfl
  rw [ite_eq_right Bool.false_ne_true, unwritten]
  exact ⟨fun writes => by rw [rows.1 writes, valueEq, gemm_expected], rows.2⟩

/-- A kernel that takes group 0 for padding fills every row. -/
theorem filled_result (alpha : 𝕜) (p : MGroupedContiguousIn 𝕜 M N K G)
    (old after : Fin 1 → Fin M → Fin N → 𝕜)
    (value : ∀ g m n, after g m n = alpha *
      pickedProduct p m (Tensor.asIndex? G (if p.blockGroup m < 0 then 0 else p.blockGroup m)) n) :
    GemmResult (Ks := Ks) false true alpha .mGroupedContiguous p old after := by
  intro g m n
  rw [ite_eq_right Bool.false_ne_true, value, pickedProduct_eq, blockGroup_eq]
  constructor
  · intro writes
    rw [ite_eq_right (Int.not_lt.mpr writes)]
    rfl
  · intro padding
    rw [ite_eq_left (Int.not_le.mp padding)]
    rfl

variable [LinearOrder 𝕜]

theorem product_magnitude (t : GemmType) (p : GemmIn 𝕜 M N K G Ks t) (g : Fin (t.dGroups G)) (m : Fin M)
    (n : Fin N) : gemm t (GemmIn.abs t p) g m n = product t (magnitudes t p) g m n := by
  rw [gemm_expected, magnitudes_expected]

/-- The magnitude of a kernel that keeps the padding, or has none. -/
theorem magnitude_eq (accumulate fills : Bool) (factor : 𝕜) (t : GemmType) (p : GemmIn 𝕜 M N K G Ks t)
    (old : Fin (t.dGroups G) → Fin M → Fin N → 𝕜) (g : Fin (t.dGroups G)) (m : Fin M) (n : Fin N)
    (plain : fills = false ∨ t ≠ .mGroupedContiguous) :
    (if accumulate then |old g m n| else 0) + factor * gemm t (GemmIn.abs t p) g m n =
      resultMagnitude accumulate fills factor t p old g m n := by
  rw [product_magnitude]
  cases t with
  | mGroupedContiguous =>
    obtain rfl := plain.resolve_right (fun different => different rfl)
    simp only [resultMagnitude, Bool.false_eq_true, false_and, ite_false]
    rfl
  | _ => rfl

/-- The magnitude of a kernel that fills the padding with group 0. -/
theorem filled_magnitude_eq (factor : 𝕜) (p : MGroupedContiguousIn 𝕜 M N K G) (old : Fin 1 → Fin M → Fin N → 𝕜)
    (g : Fin 1) (m : Fin M) (n : Fin N) :
    0 + factor * pickedProduct (GemmIn.abs (Ks := Ks) .mGroupedContiguous p) m (Tensor.asIndex? G
        (if p.blockGroup m < 0 then 0 else p.blockGroup m)) n =
      resultMagnitude (Ks := Ks) false true factor .mGroupedContiguous p old g m n := by
  rw [magnitudes_expected, pickedProduct_eq, blockGroup_eq]
  simp only [resultMagnitude, true_and, Bool.false_eq_true, ite_false]

end Values

/-- Compares the storage of a map with the expected one, choice by choice. -/
macro "compare_storage" : tactic =>
  `(tactic| (
    evaluate_storage
    try simp only [OperandMap.storage, RowsContiguous, mapStorage, resultSizes, List.drop, List.map,
      ite_false, mul_one, ite_true, Bool.false_eq_true, ne_eq, ite_not, min_of_lt]
    all_goals first
      | rfl
      | (split_ifs <;> first | rfl | (simp_all; done))))

/-- `reads_at n` for a tensor with a map. -/
macro "reads_stored " position:num : tactic =>
  `(tactic| (refine reads_of $position rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry)
               (by compare_storage) rfl rfl rfl rfl ?_)
             evaluate_layout))

/-- `writes_at n scaled by same` for a tensor with a map or a tolerance. -/
macro "writes_stored " position:num " scaled " "by " same:term : tactic =>
  `(tactic| (refine writes_of $position rfl (places_scaled_of rfl rfl (by read_entry) (by read_entry)
               (by read_entry) (by read_entry) (by compare_storage) rfl rfl $same rfl ?_)
             evaluate_layout))

/-- Unfolds the shared conditions of an expanded GEMM launch and compares them in order. -/
macro "gemm_conditions" : tactic =>
  `(tactic| (
    simp only [KindArguments, SizesAre, gemmSize, SizesPositive]
    read_conditions
    try compare_conditions))

/-- The kind, the sizes and the number of groups, by their positions in the inputs. -/
macro "gemm_arguments " kind:num rows:num columns:num depth:num groups:num : tactic =>
  `(tactic| exact ⟨by passes_at $kind, by derives_at $rows; rfl, by derives_at $columns; rfl,
      by derives_at $depth; rfl, by passes_at $groups⟩)

theorem range_numbers {𝕜 : Type} [Field 𝕜] : (32 * Numerics.sigmaRange : 𝕜) = 192 := by
  norm_num [Numerics.sigmaRange]

/-- Compares the launch of a GEMM of one kind with the expected one. -/
macro "gemm_launch " blocks:ident : tactic =>
  `(tactic| (
    expand_launch
    simp only [$blocks:ident, reduceCtorEq, false_implies, true_implies, true_and, or_false, false_or,
      or_true, or_self, CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types.GemmType.code]
    gemm_conditions
    done))

theorem getAtOr_entry₂ {α : Type} [Zero α] {a b : ℕ} (x : Tensor α [a, b]) (i j : ℕ) :
    Tensor.getAtOr x [i, j] 0 = entry₂ x i j := by
  by_cases row : i < a <;> by_cases column : j < b <;> simp [Tensor.getAtOr, entry₂, row, column]

theorem entry₃_at {α : Type} [Zero α] {a b c : ℕ} (x : Tensor α [a, b, c]) (i : Fin a) (j k : ℕ) :
    entry₃ x i j k = entry₂ (x i) j k :=
  dite_eq_left i.isLt

theorem entry₃_first {α : Type} [Zero α] {b c : ℕ} (x : Tensor α [1, b, c]) (j k : ℕ) :
    entry₃ x 0 j k = entry₂ (x 0) j k :=
  dite_eq_left Nat.one_pos

end AMDGPU.Shared.Gemm
