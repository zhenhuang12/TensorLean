import AMDGPU.Shared.KernelGemmSpec
import AMDGPU.Lowering.Shared.Indexing

noncomputable section

namespace AMDGPU.Shared.Gemm

open Spec CUDA.deepgemm.src.deep_gemm.include.deep_gemm
open common.types epilogue.operators

theorem gemm_type_expected : GemmTypeExpected := ⟨rfl, fun _ => rfl⟩

section Rows

variable {𝕜 : Type} [Field 𝕜] {M N K G : ℕ}

omit [Field 𝕜] in
theorem blockGroup_eq (p : MGroupedContiguousIn 𝕜 M N K G) (m : Fin M) :
    p.blockGroup m = rowGroup p m :=
  dite_eq_left (blockStart p.mk_alignment m).isLt

/-- A row times the `b` of a computed group, `0` when the number is no group's. -/
def pickedProduct (p : MGroupedContiguousIn 𝕜 M N K G) (m : Fin M) : Option (Fin G) → Tensor 𝕜 [N]
  | some g => fun n => ∑ k, p.a m k * p.b g n k
  | none => fun _ => 0

theorem pickedProduct_eq (p : MGroupedContiguousIn 𝕜 M N K G) (group : ℤ) (m : Fin M) (n : Fin N) :
    pickedProduct p m (Tensor.asIndex? G group) n = groupProduct p group m n := by
  cases found : Tensor.asIndex? G group with
  | none =>
    change (0 : 𝕜) = groupProduct p group m n
    unfold groupProduct
    symm
    refine Finset.sum_eq_zero fun g _ => ite_eq_right fun same => ?_
    have hit : Tensor.asIndex? G group = some g := by rw [as_index_expected]; exact same.symm
    rw [hit] at found
    cases found
  | some g =>
    have same : group = g := by rwa [as_index_expected] at found
    change ∑ k, p.a m k * p.b g n k = groupProduct p group m n
    unfold groupProduct
    symm
    refine (Finset.sum_eq_single g (fun other _ different => ite_eq_right fun same' => ?_)
      fun absent => absurd (Finset.mem_univ g) absent).trans (ite_eq_left same.symm)
    exact different (Fin.ext (by omega))

end Rows

theorem gemm_expected : GemmExpected := by
  intro 𝕜 _ M N K G Ks t p g m n
  cases t with
  | mGroupedContiguous =>
    refine Eq.trans ?_ (pickedProduct_eq p (rowGroup p m) m n)
    rw [← blockGroup_eq]
    cases found : Tensor.asIndex? G (p.blockGroup m) <;> simp only [gemm, found] <;> rfl
  | _ => rfl

theorem written_expected : WrittenExpected := by
  intro 𝕜 _ M N K G Ks t p g m n
  cases t with
  | mGroupedContiguous =>
    change decide (0 ≤ p.blockGroup m) = true ↔ 0 ≤ rowGroup p m
    rw [decide_eq_true_eq, blockGroup_eq]
  | mGroupedMasked => exact decide_eq_true_iff
  | _ => exact iff_of_true rfl trivial

theorem stored_expected : StoredExpected := by
  intro 𝕜 _ M N K G Ks t p value old g m n
  have rows := written_expected 𝕜 M N K G Ks t p g m n
  exact ⟨fun writes => ite_eq_left (rows.mpr writes), fun keeps => ite_eq_right (mt rows.mp keeps)⟩

theorem group_start_expected : GroupStartExpected := by
  intro G Ks
  constructor
  · simp [kStart]
  · intro g
    have before : (Finset.univ.filter (· < g.succ)) =
        insert g.castSucc (Finset.univ.filter (· < g.castSucc)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
      omega
    rw [kStart, before, Finset.sum_insert (by simp), add_comm, kStart]

theorem row_group_valid {G : ℕ} (group block : ℤ) :
    ((group = -1 ∨ 0 ≤ group ∧ group < G) ∧ (0 ≤ group → block = group)) ↔
      group = -1 ∨ ∃ g : Fin G, group = g ∧ block = g := by
  constructor
  · rintro ⟨padding | ⟨low, high⟩, same⟩
    · exact Or.inl padding
    · refine Or.inr ⟨⟨group.toNat, by omega⟩, ?_, ?_⟩ <;> simp [same low, low]
  · rintro (padding | ⟨g, same, block⟩)
    · exact ⟨Or.inl padding, fun low => by omega⟩
    · have := g.isLt
      exact ⟨Or.inr ⟨by omega, by omega⟩, fun _ => block.trans same.symm⟩

theorem valid_expected : ValidExpected := by
  intro 𝕜 _ M N K G Ks
  refine ⟨fun _ => trivial, fun p => and_congr_right fun _ => forall_congr' fun m => ?_,
    fun _ => Iff.rfl, fun _ => and_congr_right fun _ => forall_congr' fun g =>
      (Nat.dvd_iff_mod_eq_zero).symm, fun _ => trivial⟩
  rw [← blockGroup_eq]
  exact row_group_valid _ _

theorem within_expected : WithinExpected := by
  intro 𝕜 _ _ M N K G Ks t p r
  cases t <;> exact Iff.rfl

theorem magnitudes_expected : MagnitudesExpected := by
  intro 𝕜 _ _ M N K G Ks t p
  cases t <;> rfl

theorem if_accum_expected : IfAccumExpected := by
  intro accumulate a b
  cases accumulate <;> rfl

theorem epilogue_expected : EpilogueExpected := fun _ _ _ => ⟨rfl, rfl⟩

theorem sm100_operands_expected : Sm100OperandsExpected := by
  intro 𝕜 _ M N K G Ks t
  exact ⟨fun ⟨_, _⟩ ⟨_, _⟩ same => by cases same; rfl, fun ⟨p, e⟩ => ⟨⟨p, e⟩, rfl⟩⟩

end AMDGPU.Shared.Gemm
