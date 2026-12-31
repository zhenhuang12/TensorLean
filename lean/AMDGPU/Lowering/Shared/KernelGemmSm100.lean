import AMDGPU.Lowering.Shared.KernelGemmSm100Spec
import AMDGPU.Lowering.Shared.KernelGemmImpl

noncomputable section

namespace AMDGPU.Shared.Gemm

open Spec CUDA.deepgemm.src.deep_gemm.include.deep_gemm
open common.types epilogue.operators impls

/-! ### `sm100_bf16_gemm_impl` -/

theorem sm100_bf16_filled_eq {𝕜 : Type} [Field 𝕜] {M N K G : ℕ} (p : MGroupedContiguousIn 𝕜 M N K G)
    (g : Fin 1) (m : Fin M) (n : Fin N) : sm100_bf16_gemm.mGroupedWithPadding p g m n =
      pickedProduct p m (Tensor.asIndex? G (if p.blockGroup m < 0 then 0 else p.blockGroup m)) n := by
  cases found : Tensor.asIndex? G (if p.blockGroup m < 0 then 0 else p.blockGroup m) <;>
    simp only [sm100_bf16_gemm.mGroupedWithPadding, found] <;> rfl

theorem sm100_bf16_expected : Sm100Bf16Expected := by
  intro 𝕜 _ _ _ _ t M N K G Ks accumulate d input
  cases accumulate with
  | true => exact added_result true _ t input.problem d _ fun g m n => rfl
  | false =>
    obtain ⟨p, epilogue⟩ := input
    cases t with
    | mGroupedContiguous =>
      exact filled_result epilogue.alpha p d _ fun g m n =>
        congrArg (epilogue.alpha * ·) (sm100_bf16_filled_eq p g m n)
    | _ => exact stored_result true epilogue.alpha _ p d _ (Or.inr (by simp)) fun g m n => rfl

/-- The kind, the sizes and the number of groups, by their positions in the inputs. -/
macro "sm100_arguments " kind:num rows:num columns:num depth:num groups:num : tactic =>
  `(tactic| exact ⟨by passes_at $kind, by derives_at $rows; rfl, by derives_at $columns; rfl,
      by derives_at $depth; rfl, by passes_at $groups⟩)

theorem sm100_bf16_layout_expected : Sm100Bf16LayoutExpected := by
  intro 𝕜 _ _ _ _ t M N K G Ks accumulate
  constructor
  · cases t <;> cases accumulate <;> simp [sm100_bf16_gemm.sm100_bf16_gemm_impl_spec]
  · intro layout found env d input after
    cases t with
    | normal =>
      cases accumulate <;> obtain rfl := Option.some.inj found <;>
        exact ⟨by sm100_arguments 3 5 6 7 8, by passes_at 4, by passes_at 9, by passes_at 10,
          fun m n k => ⟨by reads_at 0; rfl, by reads_at 1; rfl⟩,
          rfl, fun g m n => ⟨by reads_at 2; rfl, by writes_at 0; rfl⟩⟩
    | kGroupedContiguous =>
      cases accumulate <;> obtain rfl := Option.some.inj found <;>
        exact ⟨by sm100_arguments 4 6 7 8 9, by passes_at 5, by passes_at 10, by passes_at 11,
          fun g m n k => ⟨by reads_at 0; rfl, by reads_at 1; rfl, by derives_at 2⟩,
          rfl, fun g m n => ⟨by reads_at 3; rfl, by writes_at 0; rfl⟩⟩
    | batched =>
      cases accumulate <;> obtain rfl := Option.some.inj found <;>
        exact ⟨by sm100_arguments 3 5 6 7 8, by passes_at 4, by passes_at 9, by passes_at 10,
          fun g m n k => ⟨by reads_at 0; rfl, by reads_at 1; rfl⟩,
          rfl, fun g m n => ⟨by reads_at 2; rfl, by writes_at 0; rfl⟩⟩
    | _ =>
      cases accumulate with
      | true => cases found
      | false =>
        obtain rfl := Option.some.inj found
        exact ⟨by sm100_arguments 5 7 8 9 10, by passes_at 6, by passes_at 11, by passes_at 12,
          fun g m n k => ⟨by reads_at 0; rfl, by reads_at 1; rfl, by reads_at 2, by passes_at 3⟩,
          rfl, fun g m n => ⟨by reads_at 4; rfl, by writes_at 0; rfl⟩⟩

/-! ### Groups given by their end offsets -/

theorem mPsumStart_eq {G : ℕ} (ends : Fin G → ℕ) (size : ℕ) (g : Fin G) :
    sm100_bf16_gemm.mPsumStart ends size g = psumStart ends size g := by
  by_cases first : (g : ℕ) = 0
  · simp [sm100_bf16_gemm.mPsumStart, psumStart, first]
  · simp only [sm100_bf16_gemm.mPsumStart, psumStart, first, Nat.pos_of_ne_zero first, dite_true,
      dite_false]
    rfl

open Classical in
theorem mgrouped_psum_expected : MGroupedPsumExpected := by
  intro 𝕜 _ _ _ _ M N K G d input m n after
  have hit (g : Fin G) : (sm100_bf16_gemm.mPsumStart input.grouped_layout input.block_m g ≤ m ∧
      (m : ℕ) < sm100_bf16_gemm.alignUp (input.grouped_layout g)
        (if input.ensure_zero_padding then input.block_m else 16)) ↔ PsumRow input g m := by
    rw [mPsumStart_eq]
    rfl
  exact ite_congr (propext (exists_congr fun g => decide_eq_true_iff.trans (hit g)))
    (fun _ => Finset.sum_congr rfl fun g _ =>
      ite_congr (propext (decide_eq_true_iff.trans (hit g))) (fun _ => rfl) fun _ => rfl)
    fun _ => rfl

open Classical in
theorem kgrouped_psum_expected : KGroupedPsumExpected := by
  intro 𝕜 _ _ _ _ M N K G accumulate d input g m n after
  have product : sm100_bf16_gemm.kPsumGemm input g m n = ∑ k : Fin K,
      if psumStart input.grouped_layout input.k_alignment g ≤ k ∧
        (k : ℕ) < roundUp (input.grouped_layout g) 64 then input.a k m * input.b k n else 0 := by
    rw [← mPsumStart_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
  rw [← product]
  cases accumulate
  · exact (zero_add _).symm
  · rfl

theorem psum_layout_expected : PsumLayoutExpected := by
  intro 𝕜 _ _ _ _ M N K G accumulate
  constructor
  · refine ⟨_, rfl, ?_⟩
    intro env d input g m n k
    exact ⟨by sm100_arguments 6 8 9 10 11, by passes_at 7, by passes_at 12, by passes_at 13,
      by passes_at 3, by passes_at 4, by reads_at 0; rfl, by reads_at 1; rfl, by reads_at 2,
      rfl, fun g m n => ⟨by reads_at 5; rfl, by writes_at 0; rfl⟩⟩
  · refine ⟨_, rfl, ?_⟩
    intro env d input g m n k
    exact ⟨by sm100_arguments 5 7 8 9 10, by passes_at 6, by passes_at 11, by passes_at 12,
      by passes_at 3, by reads_at 0; rfl, by reads_at 1; rfl, by reads_at 2,
      rfl, fun g m n => ⟨by reads_at 4; rfl, by writes_at 0; rfl⟩⟩

/-! ### `sm100_fp8_fp4_gemm_1d1d_impl` -/

theorem sm100_fp8_filled_eq {𝕜 : Type} [Field 𝕜] {M N K G : ℕ} (p : MGroupedContiguousIn 𝕜 M N K G)
    (g : Fin 1) (m : Fin M) (n : Fin N) : sm100_fp8_fp4_gemm_1d1d.mGroupedWithPadding p g m n =
      pickedProduct p m (Tensor.asIndex? G (if p.blockGroup m < 0 then 0 else p.blockGroup m)) n := by
  cases found : Tensor.asIndex? G (if p.blockGroup m < 0 then 0 else p.blockGroup m) <;>
    simp only [sm100_fp8_fp4_gemm_1d1d.mGroupedWithPadding, found] <;> rfl

theorem sfScale_eq {𝕜 : Type} [Field 𝕜] {R W : ℕ} (words : Tensor ℕ [R, W]) (size first row k : ℕ) :
    (sm100_fp8_fp4_gemm_1d1d.sfScale words size first row k : 𝕜) =
      packedScale 𝕜 (entry₂ words row) size first k := by
  rw [sm100_fp8_fp4_gemm_1d1d.sfScale, packedScale, getAtOr_entry₂, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

theorem sfStart_eq {G : ℕ} (Ks : Fin G → ℕ) (alignment size : ℕ) (g : Fin G) :
    sm100_fp8_fp4_gemm_1d1d.sfStart Ks alignment size g = scaleWordsBefore Ks alignment size g :=
  Finset.sum_filter _ _

theorem entry₃_row {b c a : ℕ} (x : Tensor ℕ [a, b, c]) (i : Fin a) (j : ℕ) :
    entry₃ x i j = entry₂ (x i) j :=
  funext fun k => entry₃_at x i j k

theorem entry₃_first_row {b c : ℕ} (x : Tensor ℕ [1, b, c]) (j : ℕ) : entry₃ x 0 j = entry₂ (x 0) j :=
  funext fun k => entry₃_first x j k

theorem sm100_fp8_expected : Sm100Fp8Expected := by
  intro 𝕜 _ _ _ _ t M N K G Ks GA GB KA accumulate d input first layer
  have operands : sm100_fp8_fp4_gemm_1d1d.Fp8Fp4In.dequant t input = withScales
      (fun g m k => packedScale 𝕜 (entry₃ input.sfa (layer g) m) GA (first GA g) k)
      (fun g n k => packedScale 𝕜 (entry₃ input.sfb (layer g) n) GB (first GB g) k) t
      input.codes.problem := by
    cases t <;>
      simp only [sm100_fp8_fp4_gemm_1d1d.Fp8Fp4In.dequant, withScales, sfScale_eq, sfStart_eq, layer,
        first, entry₃_row, entry₃_first_row, reduceCtorEq, ite_true, ite_false] <;> rfl
  rw [← operands]
  obtain ⟨⟨p, epilogue⟩, sfa, sfb⟩ := input
  cases accumulate with
  | true =>
    refine added_result true _ t _ d _ fun g m n => ?_
    cases epilogue <;> rfl
  | false =>
    cases t with
    | mGroupedContiguous =>
      refine filled_result epilogue.alpha _ d _ fun g m n => ?_
      rw [← sm100_fp8_filled_eq]
      cases epilogue <;> first | rfl | exact (one_mul _).symm
    | _ =>
      refine stored_result true epilogue.alpha _ _ d _ (Or.inr (by simp)) fun g m n => ?_
      cases epilogue <;> first | rfl | exact (one_mul _).symm

theorem sm100_fp8_layout_expected : Sm100Fp8LayoutExpected := by
  intro 𝕜 _ _ _ _ t M N K G Ks GA GB KA accumulate
  constructor
  · cases t <;> cases accumulate <;> simp [sm100_fp8_fp4_gemm_1d1d.sm100_fp8_fp4_gemm_1d1d_impl_spec]
  · intro layout found env d input after words
    cases t with
    | normal =>
      cases accumulate <;> obtain rfl := Option.some.inj found <;>
        exact ⟨by sm100_arguments 5 7 8 9 10, by passes_at 6, by passes_at 14, by passes_at 11,
          by passes_at 12, by passes_at 13,
          fun m n k => ⟨by reads_at 0; rfl, by reads_at 2; rfl⟩,
          fun g m word => by reads_at 1; rfl, fun g n word => by reads_at 3; rfl,
          rfl, fun g m n => ⟨by reads_at 4; rfl, by writes_at 0; rfl⟩⟩
    | kGroupedContiguous =>
      cases accumulate <;> obtain rfl := Option.some.inj found <;>
        exact ⟨by sm100_arguments 6 8 9 10 11, by passes_at 7, by passes_at 15, by passes_at 12,
          by passes_at 13, by passes_at 14,
          fun g m n k => ⟨by reads_at 0; rfl, by reads_at 2; rfl, by derives_at 4⟩,
          fun g m word => by reads_at 1; rfl, fun g n word => by reads_at 3; rfl,
          rfl, fun g m n => ⟨by reads_at 5; rfl, by writes_at 0; rfl⟩⟩
    | batched =>
      cases accumulate <;> obtain rfl := Option.some.inj found <;>
        exact ⟨by sm100_arguments 5 7 8 9 10, by passes_at 6, by passes_at 14, by passes_at 11,
          by passes_at 12, by passes_at 13,
          fun g m n k => ⟨by reads_at 0; rfl, by reads_at 2; rfl⟩,
          fun g m word => by reads_at 1; rfl, fun g n word => by reads_at 3; rfl,
          rfl, fun g m n => ⟨by reads_at 4; rfl, by writes_at 0; rfl⟩⟩
    | _ =>
      cases accumulate with
      | true => cases found
      | false =>
        obtain rfl := Option.some.inj found
        exact ⟨by sm100_arguments 7 9 10 11 12, by passes_at 8, by passes_at 16, by passes_at 13,
          by passes_at 14, by passes_at 15,
          fun g m n k => ⟨by reads_at 0; rfl, by reads_at 2; rfl, by reads_at 4, by passes_at 5⟩,
          fun g m word => by reads_at 1; rfl, fun g n word => by reads_at 3; rfl,
          rfl, fun g m n => ⟨by reads_at 6; rfl, by writes_at 0; rfl⟩⟩

end AMDGPU.Shared.Gemm
