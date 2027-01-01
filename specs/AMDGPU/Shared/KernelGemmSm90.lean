import AMDGPU.Shared.KernelGemmSm90Spec
import AMDGPU.Shared.KernelGemmImpl

noncomputable section

namespace AMDGPU.Shared.Gemm

open Spec CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls

/-! ### `sm90_bf16_gemm_impl` -/

theorem sm90_filled_eq {𝕜 : Type} [Field 𝕜] {M N K G : ℕ} (p : MGroupedContiguousIn 𝕜 M N K G)
    (g : Fin 1) (m : Fin M) (n : Fin N) : sm90_bf16_gemm.mGroupedWithPadding p g m n =
      pickedProduct p m (Tensor.asIndex? G (if p.blockGroup m < 0 then 0 else p.blockGroup m)) n := by
  cases found : Tensor.asIndex? G (if p.blockGroup m < 0 then 0 else p.blockGroup m) <;>
    simp only [sm90_bf16_gemm.mGroupedWithPadding, found] <;> rfl

theorem sm90_bf16_expected : Sm90Bf16Expected := by
  intro 𝕜 _ _ t M N K G Ks accumulate d input
  cases accumulate with
  | true => exact added_result true 1 t input d _ fun g m n => by rw [one_mul]; rfl
  | false =>
    cases t with
    | mGroupedContiguous =>
      exact filled_result 1 input d _ fun g m n => by rw [one_mul]; exact sm90_filled_eq input g m n
    | _ => exact stored_result true 1 _ input d _ (Or.inr (by simp)) fun g m n => (one_mul _).symm

theorem sm90_bf16_pre_expected : Sm90Bf16PreExpected := by
  intro 𝕜 _ _ t M N K G Ks accumulate d input
  have within := within_expected 𝕜 M N K G Ks t input Numerics.sigmaRange
  cases accumulate <;>
    simp only [sm90_bf16_gemm.sm90_bf16_gemm_impl_spec, within, range_numbers, Bool.false_eq_true,
      false_implies, true_and, and_true, forall_const] <;> rfl

theorem sm90_bf16_launch_expected : Sm90Bf16LaunchExpected := by
  intro 𝕜 _ _ t M N K G Ks accumulate layout found env d input
  cases accumulate <;> cases t <;> first
    | (obtain rfl := Option.some.inj found; clear found; gemm_launch Sm90Blocks)
    | exact nomatch found

theorem sm90_bf16_layout_expected : Sm90Bf16LayoutExpected := by
  intro 𝕜 _ _ t M N K G Ks accumulate
  constructor
  · cases t <;> cases accumulate <;> simp [sm90_bf16_gemm.sm90_bf16_gemm_impl_spec]
  · intro layout found
    refine ⟨by cases t <;> cases accumulate <;> cases found <;> rfl, ?_⟩
    intro env d input after
    have old := fun g m n => magnitude_eq true true 1 t input d g m n
    have new := fun g m n => magnitude_eq false true 1 t input d g m n
    simp only [one_mul, zero_add, ite_true, Bool.false_eq_true, ite_false] at old new
    cases t with
    | normal =>
      cases accumulate <;> obtain rfl := Option.some.inj found
      · exact ⟨by gemm_arguments 3 5 6 7 8, by passes_at 4,
          ⟨fun m k => by reads_stored 0; rfl,
            fun n k => by reads_stored 1; rfl⟩, by simp,
          rfl, fun g m n => ⟨by reads_stored 2; rfl,
            by writes_stored 0 scaled by new g m n (Or.inr nofun); rfl⟩⟩
      · exact ⟨by gemm_arguments 3 5 6 7 8, by passes_at 4,
          ⟨fun m k => by reads_stored 0; rfl,
            fun n k => by reads_stored 1; rfl⟩, by simp,
          rfl, fun g m n => ⟨by reads_stored 2; rfl,
            by writes_stored 0 scaled by old g m n (Or.inr nofun); rfl⟩⟩
    | mGroupedContiguous =>
      cases accumulate with
      | true => cases found
      | false =>
        obtain rfl := Option.some.inj found
        have filled := fun g m n => (sm90_filled_eq (GemmIn.abs (Ks := Ks) .mGroupedContiguous input) g m n).trans
          (((one_mul _).symm.trans (zero_add _).symm).trans (filled_magnitude_eq (Ks := Ks) 1 input d g m n))
        exact ⟨by gemm_arguments 5 7 8 9 10, by passes_at 6,
          ⟨fun m k => by reads_stored 0; rfl,
            fun g n k => by reads_stored 1; rfl,
            fun _ => by reads_at 2,
            by passes_at 3⟩, by simp,
          rfl, fun g m n => ⟨by reads_stored 4; rfl, by writes_stored 0 scaled by filled g m n; rfl⟩⟩
    | mGroupedMasked =>
      cases accumulate with
      | true => cases found
      | false =>
        obtain rfl := Option.some.inj found
        exact ⟨by gemm_arguments 5 7 8 9 10, by passes_at 6,
          ⟨fun g m k => by reads_stored 0; rfl,
            fun g n k => by reads_stored 1; rfl,
            fun _ => by reads_at 2,
            by passes_at 3⟩, by simp,
          rfl, fun g m n => ⟨by reads_stored 4; rfl,
            by writes_stored 0 scaled by new g m n (Or.inr nofun); rfl⟩⟩
    | kGroupedContiguous =>
      cases accumulate <;> obtain rfl := Option.some.inj found
      · exact ⟨by gemm_arguments 4 6 7 8 9, by passes_at 5,
          ⟨fun g m k => by reads_stored 0; rfl,
            fun g n k => by reads_stored 1; rfl,
            fun _ => by derives_at 2⟩,
          fun _ => ⟨maps_of 13 rfl rfl rfl (by compare_storage), maps_of 14 rfl rfl rfl (by compare_storage)⟩,
          rfl, fun g m n => ⟨by reads_stored 3; rfl,
            by writes_stored 0 scaled by new g m n (Or.inr nofun); rfl⟩⟩
      · exact ⟨by gemm_arguments 4 6 7 8 9, by passes_at 5,
          ⟨fun g m k => by reads_stored 0; rfl,
            fun g n k => by reads_stored 1; rfl,
            fun _ => by derives_at 2⟩,
          fun _ => ⟨maps_of 13 rfl rfl rfl (by compare_storage), maps_of 14 rfl rfl rfl (by compare_storage)⟩,
          rfl, fun g m n => ⟨by reads_stored 3; rfl,
            by writes_stored 0 scaled by old g m n (Or.inr nofun); rfl⟩⟩
    | batched => cases accumulate <;> cases found

/-! ### `sm90_fp8_gemm_1d1d_impl` -/

theorem sm90_fp8_1d1d_operands_eq {𝕜 : Type} [Field 𝕜] {M N K G : ℕ} {Ks : Fin G → ℕ} (t : GemmType)
    (input : sm90_fp8_gemm_1d1d.Fp8In 𝕜 M N K G Ks t) (kinds : t = .normal ∨ t = .kGroupedContiguous) :
    input.dequant t = sm90Fp81d1dOperands t input := by
  rcases kinds with rfl | rfl <;>
    simp [sm90_fp8_gemm_1d1d.Fp8In.dequant, sm90Fp81d1dOperands, withScales, getAtOr_entry₂]

theorem sm90_fp8_1d1d_expected : Sm90Fp81d1dExpected := by
  intro 𝕜 _ _ t M N K G Ks d input kinds
  rw [← sm90_fp8_1d1d_operands_eq t input kinds]
  exact added_result false 1 t _ d _ fun g m n => by rw [one_mul]; rfl

theorem sm90_fp8_1d1d_scales_expected : Sm90Fp81d1dScalesExpected :=
  fun _ _ _ _ _ _ _ _ _ _ => ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem sm90_fp8_1d1d_pre_expected : Sm90Fp81d1dPreExpected := by
  intro 𝕜 _ _ t M N K G Ks d input
  by_cases kinds : t = .normal ∨ t = .kGroupedContiguous
  · rw [← sm90_fp8_1d1d_operands_eq t input kinds]
    simp only [sm90_fp8_gemm_1d1d.sm90_fp8_gemm_1d1d_impl_spec, range_numbers]
    rfl
  · exact iff_of_false (fun holds => kinds holds.1) fun holds => kinds holds.1

theorem sm90_fp8_1d1d_launch_expected : Sm90Fp81d1dLaunchExpected := by
  intro 𝕜 _ _ t M N K G Ks layout found env d input
  cases t <;> first
    | (obtain rfl := Option.some.inj found; clear found; gemm_launch Sm90Blocks)
    | exact nomatch found

/-- `reads_at n` for the scales of an operand. -/
macro "reads_scales " position:num : tactic =>
  `(tactic| (refine reads_of $position rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry)
               (by evaluate_storage; simp [scaleStorage, tileCount, Shared.roundUp, add_sub_assoc]) rfl rfl rfl rfl ?_)
             evaluate_layout))

theorem sm90_fp8_1d1d_layout_expected : Sm90Fp81d1dLayoutExpected := by
  intro 𝕜 _ _ t M N K G Ks
  constructor
  · cases t <;> simp [sm90_fp8_gemm_1d1d.sm90_fp8_gemm_1d1d_impl_spec]
  · intro layout found
    refine ⟨by cases t <;> cases found <;> rfl, ?_⟩
    intro env d input after
    have kinds : t = .normal ∨ t = .kGroupedContiguous := by
      cases t <;> first | exact Or.inl rfl | exact Or.inr rfl | cases found
    rw [← sm90_fp8_1d1d_operands_eq t input kinds]
    have old := fun g m n => magnitude_eq true false 1 t (input.dequant t) d g m n (Or.inl rfl)
    simp only [one_mul, ite_true] at old
    cases t with
    | normal =>
      obtain rfl := Option.some.inj found
      exact ⟨by gemm_arguments 5 6 7 8 9, ⟨fun m k => by reads_stored 0; rfl,
            fun n k => by reads_stored 2; rfl⟩,
        fun m block => by reads_scales 1; rfl, fun n block => by reads_scales 3; rfl,
        rfl, fun g m n => ⟨by reads_stored 4; rfl, by writes_stored 0 scaled by old g m n; rfl⟩⟩
    | kGroupedContiguous =>
      obtain rfl := Option.some.inj found
      exact ⟨by gemm_arguments 7 8 9 10 11,
        ⟨fun g m k => by reads_at 0; rfl,
            fun g n k => by reads_at 2; rfl,
            fun _ => by derives_at 4⟩,
        fun m block => by reads_scales 1; rfl, fun n block => by reads_scales 3; rfl,
        rfl, fun g m n => ⟨by reads_stored 6; rfl, by writes_stored 0 scaled by old g m n; rfl⟩⟩
    | _ => cases found

/-! ### `sm90_fp8_gemm_1d2d_impl` -/

theorem sm90_fp8_1d2d_operands_eq {𝕜 : Type} [Field 𝕜] {M N K G : ℕ} (t : GemmType)
    (input : sm90_fp8_gemm_1d2d.Fp8In 𝕜 M N K G t) (kinds : t ≠ .kGroupedContiguous) :
    input.dequant t = sm90Fp81d2dOperands t input := by
  cases t with
  | kGroupedContiguous => exact absurd rfl kinds
  | _ =>
    simp only [sm90_fp8_gemm_1d2d.Fp8In.dequant, sm90Fp81d2dOperands, withScales, getAtOr_entry₂,
      entry₃_at, entry₃_first]
    rfl

theorem sm90_fp8_1d2d_expected : Sm90Fp81d2dExpected := by
  intro 𝕜 _ _ t M N K G d input kinds
  rw [← sm90_fp8_1d2d_operands_eq t input kinds]
  exact stored_result false 1 t _ d _ (Or.inl rfl) fun g m n => (one_mul _).symm

theorem sm90_fp8_1d2d_scales_expected : Sm90Fp81d2dScalesExpected := by
  intro 𝕜 _ _ t M N K G input
  cases t <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem sm90_fp8_1d2d_pre_expected : Sm90Fp81d2dPreExpected := by
  intro 𝕜 _ _ t M N K G d input
  by_cases kinds : t = .kGroupedContiguous
  · exact iff_of_false (fun holds => holds.1 kinds) fun holds => holds.1 kinds
  · rw [← sm90_fp8_1d2d_operands_eq t input kinds]
    simp only [sm90_fp8_gemm_1d2d.sm90_fp8_gemm_1d2d_impl_spec]
    rfl

theorem sm90_fp8_1d2d_launch_expected : Sm90Fp81d2dLaunchExpected := by
  intro 𝕜 _ _ t M N K G layout found env d input
  cases t <;> first
    | (obtain rfl := Option.some.inj found; clear found; gemm_launch Sm90Blocks)
    | exact nomatch found

theorem sm90_fp8_1d2d_layout_expected : Sm90Fp81d2dLayoutExpected := by
  intro 𝕜 _ _ t M N K G
  constructor
  · cases t <;> simp [sm90_fp8_gemm_1d2d.sm90_fp8_gemm_1d2d_impl_spec]
  · intro layout found
    refine ⟨by cases t <;> cases found <;> rfl, ?_⟩
    intro env d input
    dsimp only
    have kinds : t ≠ .kGroupedContiguous := by
      rintro rfl
      cases found
    rw [← sm90_fp8_1d2d_operands_eq t input kinds]
    have new := fun g m n => magnitude_eq false false 1 t (input.dequant t) d g m n (Or.inl rfl)
    simp only [one_mul, zero_add, Bool.false_eq_true, ite_false] at new
    cases t with
    | normal =>
      obtain rfl := Option.some.inj found
      exact ⟨by gemm_arguments 5 6 7 8 9, ⟨fun m k => by reads_stored 0; rfl,
            fun n k => by reads_stored 2; rfl⟩,
        fun g m block => by reads_scales 1; rfl, fun g row block => by reads_at 3; exact (zero_add _).symm,
        rfl, fun g m n => ⟨by reads_stored 4; rfl, by writes_stored 0 scaled by new g m n; rfl⟩⟩
    | kGroupedContiguous => cases found
    | batched =>
      obtain rfl := Option.some.inj found
      exact ⟨by gemm_arguments 5 6 7 8 9, ⟨fun g m k => by reads_stored 0; exact add_assoc _ _ _,
            fun g n k => by reads_stored 2; exact add_assoc _ _ _⟩,
        fun g m block => by reads_scales 1; rfl, fun g row block => by reads_at 3; rfl,
        rfl, fun g m n => ⟨by reads_stored 4; rfl, by writes_stored 0 scaled by new g m n; rfl⟩⟩
    | _ =>
      obtain rfl := Option.some.inj found
      exact ⟨by gemm_arguments 7 8 9 10 11,
        ⟨by first | exact fun m k => by reads_stored 0; rfl | exact fun g m k => by reads_stored 0; rfl,
            fun g n k => by reads_stored 2; rfl,
            fun _ => by reads_at 4,
            by passes_at 5⟩,
        fun g m block => by reads_scales 1; rfl, fun g row block => by reads_at 3; rfl,
        rfl, fun g m n => ⟨by reads_stored 6; rfl, by writes_stored 0 scaled by new g m n; rfl⟩⟩

end AMDGPU.Shared.Gemm
