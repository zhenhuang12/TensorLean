import AMDGPU.Lowering.Shared.KernelGemmImplSpec
import AMDGPU.Lowering.Shared.KernelGemm
import AMDGPU.Lowering.Shared.KernelLayoutTactic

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
    (scaled : ∀ g m n, value g m n = alpha * gemm t p g m n) :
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
  exact ⟨fun writes => by rw [rows.1 writes, scaled, gemm_expected], rows.2⟩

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

end Values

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
