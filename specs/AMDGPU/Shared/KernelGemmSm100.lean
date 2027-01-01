import AMDGPU.Shared.KernelGemmSm100Spec
import AMDGPU.Shared.KernelGemmImpl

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

theorem sm100_bf16_pre_expected : Sm100Bf16PreExpected := by
  intro 𝕜 _ _ _ _ t M N K G Ks accumulate d input
  cases accumulate <;>
    simp only [sm100_bf16_gemm.sm100_bf16_gemm_impl_spec, range_numbers, Bool.false_eq_true,
      false_implies, true_and, and_true, forall_const] <;> rfl

theorem sm100_bf16_launch_expected : Sm100Bf16LaunchExpected := by
  intro 𝕜 _ _ _ _ t M N K G Ks accumulate layout found env d input
  cases accumulate <;> cases t <;> first
    | (obtain rfl := Option.some.inj found; clear found; gemm_launch Sm100Blocks)
    | exact nomatch found

-- five kinds of GEMM, each with its maps
set_option maxHeartbeats 1600000 in
theorem sm100_bf16_layout_expected : Sm100Bf16LayoutExpected := by
  intro 𝕜 _ _ _ _ t M N K G Ks accumulate
  constructor
  · cases t <;> cases accumulate <;> simp [sm100_bf16_gemm.sm100_bf16_gemm_impl_spec]
  · intro layout found
    refine ⟨by cases t <;> cases accumulate <;> cases found <;> rfl, ?_⟩
    intro env d input after
    have old := fun g m n => magnitude_eq true true |input.epilogue.alpha| t input.problem d g m n
    have new := fun g m n => magnitude_eq false true |input.epilogue.alpha| t input.problem d g m n
    simp only [zero_add, ite_true, Bool.false_eq_true, ite_false] at old new
    cases t with
    | normal =>
      cases accumulate <;> obtain rfl := Option.some.inj found <;>
        exact ⟨by gemm_arguments 3 5 6 7 8, by passes_at 4, by passes_at 9, by passes_at 10,
          ⟨fun m k => by reads_stored 0; rfl,
            fun n k => by reads_stored 1; rfl⟩,
          rfl, fun g m n => ⟨by reads_stored 2; rfl, by first
            | (writes_stored 0 scaled by old g m n (Or.inr nofun); rfl)
            | (writes_stored 0 scaled by new g m n (Or.inr nofun); rfl)⟩⟩
    | kGroupedContiguous =>
      cases accumulate <;> obtain rfl := Option.some.inj found <;>
        exact ⟨by gemm_arguments 4 6 7 8 9, by passes_at 5, by passes_at 10, by passes_at 11,
          ⟨fun g m k => by reads_stored 0; rfl,
            fun g n k => by reads_stored 1; rfl,
            fun _ => by derives_at 2⟩,
          rfl, fun g m n => ⟨by reads_stored 3; rfl, by first
            | (writes_stored 0 scaled by old g m n (Or.inr nofun); rfl)
            | (writes_stored 0 scaled by new g m n (Or.inr nofun); rfl)⟩⟩
    | batched =>
      cases accumulate <;> obtain rfl := Option.some.inj found <;>
        exact ⟨by gemm_arguments 3 5 6 7 8, by passes_at 4, by passes_at 9, by passes_at 10,
          ⟨fun g m k => by reads_stored 0; rfl,
            fun g n k => by reads_stored 1; rfl⟩,
          rfl, fun g m n => ⟨by reads_stored 2; rfl, by first
            | (writes_stored 0 scaled by old g m n (Or.inr nofun); rfl)
            | (writes_stored 0 scaled by new g m n (Or.inr nofun); rfl)⟩⟩
    | mGroupedContiguous =>
      cases accumulate with
      | true => cases found
      | false =>
        obtain rfl := Option.some.inj found
        have filled := fun g m n => (congrArg (|input.epilogue.alpha| * ·)
          (sm100_bf16_filled_eq (GemmIn.abs (Ks := Ks) .mGroupedContiguous input.problem) g m n)).trans
          ((zero_add _).symm.trans (filled_magnitude_eq (Ks := Ks) _ input.problem d g m n))
        exact ⟨by gemm_arguments 5 7 8 9 10, by passes_at 6, by passes_at 11, by passes_at 12,
          ⟨fun m k => by reads_stored 0; rfl,
            fun g n k => by reads_stored 1; rfl,
            fun _ => by reads_at 2,
            by passes_at 3⟩,
          rfl, fun g m n => ⟨by reads_stored 4; rfl, by writes_stored 0 scaled by filled g m n; rfl⟩⟩
    | mGroupedMasked =>
      cases accumulate with
      | true => cases found
      | false =>
        obtain rfl := Option.some.inj found
        exact ⟨by gemm_arguments 5 7 8 9 10, by passes_at 6, by passes_at 11, by passes_at 12,
          ⟨fun g m k => by reads_stored 0; rfl,
            fun g n k => by reads_stored 1; rfl,
            fun _ => by reads_at 2,
            by passes_at 3⟩,
          rfl, fun g m n => ⟨by reads_stored 4; rfl,
            by writes_stored 0 scaled by new g m n (Or.inr nofun); rfl⟩⟩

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

theorem psum_pre_expected : PsumPreExpected := by
  intro 𝕜 _ _ _ _ M N K G
  constructor
  · intro d input
    simp only [← mPsumStart_eq]
    dsimp only [sm100_bf16_gemm.sm100_bf16_gemm_mgrouped_psum_spec]
    compare_ranges
  · intro accumulate d input
    simp only [← mPsumStart_eq]
    dsimp only [sm100_bf16_gemm.sm100_bf16_gemm_kgrouped_psum_spec]
    compare_ranges

theorem psum_launch_expected : PsumLaunchExpected := by
  intro 𝕜 _ _ _ _ M N K G accumulate launch
  constructor <;> refine ⟨_, rfl, fun env d input => ?_⟩ <;> dsimp only [launch] <;>
    gemm_launch Sm100Blocks

/-- `writes_at n` for a tensor with a map and no magnitude. -/
macro "writes_exactly " position:num : tactic =>
  `(tactic| (refine writes_of $position rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry)
               (by compare_storage) rfl rfl rfl rfl ?_)
             evaluate_layout))

theorem psum_layout_expected : PsumLayoutExpected := by
  intro 𝕜 _ _ _ _ M N K G accumulate
  constructor
  · refine ⟨_, rfl, rfl, ?_⟩
    intro env d input
    exact ⟨by gemm_arguments 6 8 9 10 11, by passes_at 7, by passes_at 12, by passes_at 13,
      by passes_at 3, by passes_at 4, fun m k => by reads_stored 0; rfl,
      fun g n k => by reads_stored 1; rfl, fun g => by reads_at 2,
      rfl, fun g m n => ⟨by reads_stored 5; rfl, by writes_exactly 0; rfl⟩⟩
  · refine ⟨_, rfl, rfl, ?_⟩
    intro env d input
    exact ⟨by gemm_arguments 5 7 8 9 10, by passes_at 6, by passes_at 11, by passes_at 12,
      by passes_at 3, fun m k => by reads_stored 0; rfl,
      fun n k => by reads_stored 1; rfl, fun g => by reads_at 2,
      rfl, fun g m n => ⟨by reads_stored 4; rfl, by writes_exactly 0; rfl⟩⟩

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

theorem sm100_fp8_operands_eq {𝕜 : Type} [Field 𝕜] {M N K G : ℕ} {Ks : Fin G → ℕ} {GA GB KA : ℕ}
    (t : GemmType) (input : sm100_fp8_fp4_gemm_1d1d.Fp8Fp4In 𝕜 M N K G Ks t GA GB KA) :
    input.dequant t = sm100Fp8Operands t input := by
  cases t <;>
    simp only [sm100_fp8_fp4_gemm_1d1d.Fp8Fp4In.dequant, sm100Fp8Operands, withScales, sfScale_eq,
      sfStart_eq, entry₃_row, entry₃_first_row, reduceCtorEq, ite_true, ite_false] <;> rfl

theorem sm100_fp8_expected : Sm100Fp8Expected := by
  intro 𝕜 _ _ _ _ t M N K G Ks GA GB KA accumulate d input
  rw [← sm100_fp8_operands_eq]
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

/-- The words of all groups are those before the end. -/
theorem allWords_eq {G : ℕ} (Ks : Fin G → ℕ) (alignment size : ℕ) :
    ∑ g, (((Ks g + alignment - 1) / alignment * alignment + 4 * size - 1 : ℕ) : ℤ) / (4 * (size : ℤ)) =
      (scaleWordsBefore Ks alignment size G : ℤ) := by
  rw [scaleWordsBefore, Nat.cast_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [g.isLt, blocksFor, roundUp]

theorem sm100_fp8_scales_expected : Sm100Fp8ScalesExpected := by
  intro 𝕜 _ _ t M N K G Ks GA GB KA input
  have grouped (size : ℕ) : ∑ g, ((Ks g + KA - 1) / KA * KA + 4 * size - 1) / (4 * size) =
      scaleWordsBefore Ks KA size G :=
    Finset.sum_congr rfl fun g _ => (ite_eq_left g.isLt).symm
  cases t <;> first
    | exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    | exact ⟨⟨rfl, rfl, grouped GA⟩, rfl, rfl, grouped GB⟩

theorem sm100_fp8_pre_expected : Sm100Fp8PreExpected := by
  intro 𝕜 _ _ _ _ t M N K G Ks GA GB KA accumulate d input
  rw [← sm100_fp8_operands_eq]
  cases accumulate <;>
    simp only [sm100_fp8_fp4_gemm_1d1d.sm100_fp8_fp4_gemm_1d1d_impl_spec, range_numbers,
      Bool.false_eq_true, false_implies, true_and, forall_const, Nat.zero_le, ite_true,
      ite_false] <;> rfl

theorem sm100_fp8_launch_expected : Sm100Fp8LaunchExpected := by
  intro 𝕜 _ _ _ _ t M N K G Ks GA GB KA accumulate layout found env d input
  cases accumulate <;> cases t <;> first
    | (obtain rfl := Option.some.inj found; clear found; gemm_launch Sm100Blocks)
    | exact nomatch found

/-- `reads_at n` for the scale words of an operand. -/
macro "reads_words " position:num : tactic =>
  `(tactic| (refine reads_of $position rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry)
               (by evaluate_storage; simp [wordStorage, Shared.roundUp, add_sub_assoc, allWords_eq])
               rfl rfl rfl rfl ?_)
             evaluate_layout))

/-- No entry of a list is the epilogue's multiplier. -/
macro "alpha_unbound" : tactic =>
  `(tactic| (
    dsimp only [AlphaUnbound]
    repeat refine List.forall_mem_cons.mpr ⟨by first
      | exact fun same => absurd (Layout.Expr.var.inj (Option.some.inj same)) (by decide)
      | exact fun same => (by cases same), ?_⟩
    exact fun _ member => absurd member List.not_mem_nil))

-- five kinds of GEMM, each with its maps
set_option maxHeartbeats 1600000 in
theorem sm100_fp8_layout_expected : Sm100Fp8LayoutExpected := by
  intro 𝕜 _ _ _ _ t M N K G Ks GA GB KA accumulate
  constructor
  · cases t <;> cases accumulate <;> simp [sm100_fp8_fp4_gemm_1d1d.sm100_fp8_fp4_gemm_1d1d_impl_spec]
  · intro layout found
    have grouped (size : ℕ) : scaleWordsBefore Ks KA size G =
        ∑ g, ((Ks g + KA - 1) / KA * KA + 4 * size - 1) / (4 * size) :=
      Finset.sum_congr rfl fun g _ => ite_eq_left g.isLt
    refine ⟨by
      cases t <;> cases accumulate <;> cases found <;>
        first | rfl | (simp only [sm100Fp8Inputs, ite_true, grouped]; rfl), ?_⟩
    intro env d input
    rw [← sm100_fp8_operands_eq]
    have old := fun g m n =>
      magnitude_eq true true |input.codes.epilogue.alpha| t (input.dequant t) d g m n
    have new := fun g m n =>
      magnitude_eq false true |input.codes.epilogue.alpha| t (input.dequant t) d g m n
    simp only [zero_add, ite_true, Bool.false_eq_true, ite_false] at old new
    dsimp only
    cases t with
    | normal =>
      cases accumulate <;> obtain rfl := Option.some.inj found <;>
        exact ⟨by gemm_arguments 5 7 8 9 10, by passes_at 6, by passes_at 14, by passes_at 11,
          by passes_at 12, by passes_at 13,
          ⟨fun m k => by reads_stored 0; rfl,
            fun n k => by reads_stored 2; rfl⟩,
          fun g m word => by reads_words 1; rfl, fun g n word => by reads_words 3; rfl, by alpha_unbound,
          rfl, fun g m n => ⟨by reads_stored 4; rfl, by first
            | (writes_stored 0 scaled by old g m n (Or.inr nofun); rfl)
            | (writes_stored 0 scaled by new g m n (Or.inr nofun); rfl)⟩⟩
    | kGroupedContiguous =>
      cases accumulate <;> obtain rfl := Option.some.inj found <;>
        exact ⟨by gemm_arguments 6 8 9 10 11, by passes_at 7, by passes_at 15, by passes_at 12,
          by passes_at 13, by passes_at 14,
          ⟨fun g m k => by reads_stored 0; rfl,
            fun g n k => by reads_stored 2; rfl,
            fun _ => by derives_at 4⟩,
          fun g m word => by reads_words 1; rfl, fun g n word => by reads_words 3; rfl, by alpha_unbound,
          rfl, fun g m n => ⟨by reads_stored 5; rfl, by first
            | (writes_stored 0 scaled by old g m n (Or.inr nofun); rfl)
            | (writes_stored 0 scaled by new g m n (Or.inr nofun); rfl)⟩⟩
    | batched =>
      cases accumulate <;> obtain rfl := Option.some.inj found <;>
        exact ⟨by gemm_arguments 5 7 8 9 10, by passes_at 6, by passes_at 14, by passes_at 11,
          by passes_at 12, by passes_at 13,
          ⟨fun g m k => by reads_stored 0; rfl,
            fun g n k => by reads_stored 2; rfl⟩,
          fun g m word => by reads_words 1; rfl, fun g n word => by reads_words 3; rfl, by alpha_unbound,
          rfl, fun g m n => ⟨by reads_stored 4; rfl, by first
            | (writes_stored 0 scaled by old g m n (Or.inr nofun); rfl)
            | (writes_stored 0 scaled by new g m n (Or.inr nofun); rfl)⟩⟩
    | mGroupedContiguous =>
      cases accumulate with
      | true => cases found
      | false =>
        obtain rfl := Option.some.inj found
        have filled := fun g m n => (congrArg (|input.codes.epilogue.alpha| * ·) (sm100_fp8_filled_eq
          (GemmIn.abs (Ks := Ks) .mGroupedContiguous (input.dequant .mGroupedContiguous)) g m n)).trans
          ((zero_add _).symm.trans
            (filled_magnitude_eq (Ks := Ks) _ (input.dequant .mGroupedContiguous) d g m n))
        exact ⟨by gemm_arguments 7 9 10 11 12, by passes_at 8, by passes_at 16, by passes_at 13,
          by passes_at 14, by passes_at 15,
          ⟨fun m k => by reads_stored 0; rfl,
            fun g n k => by reads_stored 2; rfl,
            fun _ => by reads_at 4,
            by passes_at 5⟩,
          fun g m word => by reads_words 1; rfl, fun g n word => by reads_words 3; rfl, by alpha_unbound,
          rfl, fun g m n => ⟨by reads_stored 6; rfl, by writes_stored 0 scaled by filled g m n; rfl⟩⟩
    | mGroupedMasked =>
      cases accumulate with
      | true => cases found
      | false =>
        obtain rfl := Option.some.inj found
        exact ⟨by gemm_arguments 7 9 10 11 12, by passes_at 8, by passes_at 16, by passes_at 13,
          by passes_at 14, by passes_at 15,
          ⟨fun g m k => by reads_stored 0; rfl,
            fun g n k => by reads_stored 2; rfl,
            fun _ => by reads_at 4,
            by passes_at 5⟩,
          fun g m word => by reads_words 1; rfl, fun g n word => by reads_words 3; rfl, by alpha_unbound,
          rfl, fun g m n => ⟨by reads_stored 6; rfl, by writes_stored 0 scaled by new g m n (Or.inr nofun); rfl⟩⟩

end AMDGPU.Shared.Gemm
