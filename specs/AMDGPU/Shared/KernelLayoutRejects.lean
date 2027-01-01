import AMDGPU.Shared.KernelRegistered

/-!
Layouts with a wrong view that the contracts must refuse although one dimension of the launch is `0`. A
contract that quantifies the indices of two tensors together says nothing of either one in such a launch.
-/

noncomputable section

namespace AMDGPU.Shared.Rejects

open Spec Gemm CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls

/-- The environment where only `name`, and the given names, have a value other than `0`.
The value is `7`, as layouts have `1` as a constant. -/
def marked (name : String) (given : List (String × ℤ) := []) : SourceEnv where
  value other := if other = name then 7 else (given.lookup other).getD 0
  array _ _ := 0

/-- `views` with view `j` in the place of view `k`. -/
def replaced {T : Type} (views : List (TensorLayout T)) (k j : ℕ) : List (TensorLayout T) :=
  match views[j]? with
  | some other => views.set k other
  | none => views

/-- The state and the launch argument of a specification. -/
abbrev StateOf {In Out State : Type} (_ : KernelSpec In Out State) : Type := State

abbrev InputOf {In Out State : Type} (_ : KernelSpec In Out State) : Type := In

/-- No view of the list has entry `index` at base `7`. -/
def Elsewhere {T : Type} (env : SourceEnv) (index : List ℕ) (views : List (TensorLayout T)) : Prop :=
  ∀ view ∈ views, baseAt env view index ≠ some 7

theorem elsewhere_of {T : Type} {env : SourceEnv} {index : List ℕ} {views : List (TensorLayout T)}
    (checked : (views.all fun view => decide (baseAt env view index ≠ some 7)) = true) :
    Elsewhere env index views :=
  fun view member => of_decide_eq_true (List.all_eq_true.mp checked view member)

namespace Batched

/-- No row of `a`: `b` remains. -/
theorem sm90_without_b :
    let spec := sm90_bmk_bnk_mn.sm90_bmn_bnk_mn_gemm_impl_spec (𝕜 := ℚ) 1 0 64 64
    let original : LayoutOf spec := spec.Layout.get rfl
    ¬ BatchedLayout (fun a b => (⟨a, b⟩ : sm90_bmk_bnk_mn.sm90_bmn_bnk_mn_gemm_impl_In ℚ 1 0 64 64))
      { original with inputs := replaced original.inputs 1 0 } := by
  intro spec original holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2.2 (marked "tensor_map_b") (fun _ _ => 0) (fun _ _ _ => 0) fun _ _ _ => 0).2.2 0 0 0
  have none_there : Elsewhere (marked "tensor_map_b") [0, 0, 0] (replaced original.inputs 1 0) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

/-- No row of `b`: `a` remains. -/
theorem sm90_without_a :
    let spec := sm90_bmk_bnk_mn.sm90_bmn_bnk_mn_gemm_impl_spec (𝕜 := ℚ) 1 64 0 64
    let original : LayoutOf spec := spec.Layout.get rfl
    ¬ BatchedLayout (fun a b => (⟨a, b⟩ : sm90_bmk_bnk_mn.sm90_bmn_bnk_mn_gemm_impl_In ℚ 1 64 0 64))
      { original with inputs := replaced original.inputs 0 1 } := by
  intro spec original holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2.2 (marked "tensor_map_a") (fun _ _ => 0) (fun _ _ _ => 0) fun _ _ _ => 0).2.1 0 0 0
  have none_there : Elsewhere (marked "tensor_map_a") [0, 0, 0] (replaced original.inputs 0 1) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

/-- No row of `a`: `b` remains. -/
theorem sm100_without_b :
    let spec := sm100_bmk_bnk_mn.sm100_bmn_bnk_mn_gemm_impl_spec (𝕜 := ℚ) 1 0 64 64
    let original : LayoutOf spec := spec.Layout.get rfl
    ¬ BatchedLayout (fun a b => (⟨a, b⟩ : sm100_bmk_bnk_mn.sm100_bmn_bnk_mn_gemm_impl_In ℚ 1 0 64 64))
      { original with inputs := replaced original.inputs 1 0 } := by
  intro spec original holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2.2 (marked "tensor_map_b") (fun _ _ => 0) (fun _ _ _ => 0) fun _ _ _ => 0).2.2 0 0 0
  have none_there : Elsewhere (marked "tensor_map_b") [0, 0, 0] (replaced original.inputs 1 0) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

/-- No row of `b`: `a` remains. -/
theorem sm100_without_a :
    let spec := sm100_bmk_bnk_mn.sm100_bmn_bnk_mn_gemm_impl_spec (𝕜 := ℚ) 1 64 0 64
    let original : LayoutOf spec := spec.Layout.get rfl
    ¬ BatchedLayout (fun a b => (⟨a, b⟩ : sm100_bmk_bnk_mn.sm100_bmn_bnk_mn_gemm_impl_In ℚ 1 64 0 64))
      { original with inputs := replaced original.inputs 0 1 } := by
  intro spec original holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2.2 (marked "tensor_map_a") (fun _ _ => 0) (fun _ _ _ => 0) fun _ _ _ => 0).2.1 0 0 0
  have none_there : Elsewhere (marked "tensor_map_a") [0, 0, 0] (replaced original.inputs 0 1) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

end Batched

namespace Sm90Bf16

/-- No group: `a` and the rows' groups remain. -/
theorem without_a :
    let spec :=
      sm90_bf16_gemm.sm90_bf16_gemm_impl_spec
        (𝕜 := ℚ) .mGroupedContiguous 1 64 64 0 (fun _ => 0) false
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ Sm90Bf16Layout ℚ .mGroupedContiguous 1 64 64 0 (fun _ => 0) false
      { original with inputs := replaced original.inputs 0 1 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "tensor_map_a") state input).2.2.1.1 0 0
  have none_there : Elsewhere (marked "tensor_map_a") [0, 0] (replaced original.inputs 0 1) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

theorem without_groups :
    let spec :=
      sm90_bf16_gemm.sm90_bf16_gemm_impl_spec
        (𝕜 := ℚ) .mGroupedContiguous 1 64 64 0 (fun _ => 0) false
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ Sm90Bf16Layout ℚ .mGroupedContiguous 1 64 64 0 (fun _ => 0) false
      { original with inputs := replaced original.inputs 2 1 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "grouped_layout") state input).2.2.1.2.2.1 0
  have none_there : Elsewhere (marked "grouped_layout") [0] (replaced original.inputs 2 1) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

end Sm90Bf16

namespace Sm100Bf16

/-- No group: `a` and the rows' groups remain. -/
theorem without_a :
    let spec :=
      sm100_bf16_gemm.sm100_bf16_gemm_impl_spec
        (𝕜 := ℚ) .mGroupedContiguous 1 64 64 0 (fun _ => 0) false
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ Sm100Bf16Layout ℚ .mGroupedContiguous 1 64 64 0 (fun _ => 0) false
      { original with inputs := replaced original.inputs 0 1 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "tensor_map_a") state input).2.2.2.2.1.1 0 0
  have none_there : Elsewhere (marked "tensor_map_a") [0, 0] (replaced original.inputs 0 1) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

theorem psum_without_a :
    let spec := sm100_bf16_gemm.sm100_bf16_gemm_mgrouped_psum_spec (𝕜 := ℚ) 1 64 64 0
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ PsumByRowsLayout ℚ 1 64 64 0
      { original with inputs := replaced original.inputs 0 1 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "tensor_map_a") state input).2.2.2.2.2.2.1 0 0
  have none_there : Elsewhere (marked "tensor_map_a") [0, 0] (replaced original.inputs 0 1) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

end Sm100Bf16

namespace Sm100Fp8

/-- No group: `a` and the rows' groups remain. -/
theorem without_a :
    let spec :=
      sm100_fp8_fp4_gemm_1d1d.sm100_fp8_fp4_gemm_1d1d_impl_spec
        (𝕜 := ℚ) .mGroupedContiguous 1 64 64 0 (fun _ => 0) 64 64 64 false
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ Sm100Fp8Layout ℚ .mGroupedContiguous 1 64 64 0 (fun _ => 0) 64 64 64 false
      { original with inputs := replaced original.inputs 0 2 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "tensor_map_a") state input).2.2.2.2.2.2.1.1 0 0
  have none_there : Elsewhere (marked "tensor_map_a") [0, 0] (replaced original.inputs 0 2) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

end Sm100Fp8

namespace Sm90Fp81d1d

/-- No row of `a`: the group still has `b`. -/
theorem without_b :
    let spec :=
      sm90_fp8_gemm_1d1d.sm90_fp8_gemm_1d1d_impl_spec
        (𝕜 := ℚ) .kGroupedContiguous 0 64 128 1 fun _ => 128
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ Sm90Fp81d1dLayout ℚ .kGroupedContiguous 0 64 128 1 (fun _ => 128)
      { original with inputs := replaced original.inputs 2 0 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "gmem_b_ptr") state input).2.1.2.1 0 0 ⟨0, by decide⟩
  have none_there : Elsewhere (marked "gmem_b_ptr") [0, 0, 0] (replaced original.inputs 2 0) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

end Sm90Fp81d1d

namespace Sm90Fp81d2d

/-- No column of the product: the groups' row counts remain. -/
theorem without_row_counts :
    let spec := sm90_fp8_gemm_1d2d.sm90_fp8_gemm_1d2d_impl_spec (𝕜 := ℚ) .mGroupedMasked 64 64 0 1
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ Sm90Fp81d2dLayout ℚ .mGroupedMasked 64 64 0 1
      { original with inputs := replaced original.inputs 4 0 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "grouped_layout") state input).2.1.2.2.1 0
  have none_there : Elsewhere (marked "grouped_layout") [0] (replaced original.inputs 4 0) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

end Sm90Fp81d2d

namespace Prenorm

/-- No row of `b`: `a` and the sums of squares remain. -/
theorem sm90_without_a :
    let spec := sm90_tf32_hc_prenorm_gemm.sm90_tf32_hc_prenorm_gemm_impl_spec (𝕜 := ℚ) 64 0 64 1
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : InputOf spec),
    ¬ PrenormLayout (𝕜 := ℚ) (M := 64) (N := 0) (K := 64) (S := 1) []
      { original with inputs := replaced original.inputs 0 1 } (spec.f_math ()) := by
  intro spec original input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2.2 (marked "tensor_map_a") input).2.2.2.2.1 0 0
  have none_there : Elsewhere (marked "tensor_map_a") [0, 0] (replaced original.inputs 0 1) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

theorem sm90_without_squares :
    let spec := sm90_tf32_hc_prenorm_gemm.sm90_tf32_hc_prenorm_gemm_impl_spec (𝕜 := ℚ) 64 0 64 1
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : InputOf spec),
    ¬ PrenormLayout (𝕜 := ℚ) (M := 64) (N := 0) (K := 64) (S := 1) []
      { original with outputs := replaced original.outputs 1 0 } (spec.f_math ()) := by
  intro spec original input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2.2 (marked "sqr_sum") input).2.2.2.2.2.2.2.2 0 0
  have none_there : Elsewhere (marked "sqr_sum") [0, 0] (replaced original.outputs 1 0) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

theorem sm100_without_a :
    let spec := sm100_tf32_hc_prenorm_gemm.sm100_tf32_hc_prenorm_gemm_impl_spec (𝕜 := ℚ) 64 0 64 1
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : InputOf spec),
    ¬ PrenormLayout (𝕜 := ℚ) (M := 64) (N := 0) (K := 64) (S := 1) [1]
      { original with inputs := replaced original.inputs 0 1 } (spec.f_math ()) := by
  intro spec original input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2.2 (marked "tensor_map_a") input).2.2.2.2.1 0 0
  have none_there : Elsewhere (marked "tensor_map_a") [0, 0] (replaced original.inputs 0 1) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

theorem sm100_without_squares :
    let spec := sm100_tf32_hc_prenorm_gemm.sm100_tf32_hc_prenorm_gemm_impl_spec (𝕜 := ℚ) 64 0 64 1
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : InputOf spec),
    ¬ PrenormLayout (𝕜 := ℚ) (M := 64) (N := 0) (K := 64) (S := 1) [1]
      { original with outputs := replaced original.outputs 1 0 } (spec.f_math ()) := by
  intro spec original input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2.2 (marked "sqr_sum") input).2.2.2.2.2.2.2.2 0 0
  have none_there : Elsewhere (marked "sqr_sum") [0, 0] (replaced original.outputs 1 0) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

end Prenorm

namespace Logits

/-- No key: the queries remain. -/
theorem sm90_without_queries :
    let spec := sm90_fp8_mqa_logits.sm90_fp8_mqa_logits_spec (𝕜 := ℚ) 1 32 64 0 64
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ LogitsLayout ℚ 1 32 64 0 64
      { original with inputs := replaced original.inputs 0 4 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2.2 (marked "tensor_map_q") state input).2.2.2.2.1 0 0 0
  have none_there : Elsewhere (marked "tensor_map_q") [0, 0, 0] (replaced original.inputs 0 4) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

/-- No page: the queries remain. -/
theorem sm90_paged_without_queries :
    let spec := sm90_fp8_paged_mqa_logits.sm90_fp8_paged_mqa_logits_spec (𝕜 := ℚ) 1 1 32 64 0 64 1 64 1 64
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ PagedLogitsLayout ℚ 1 1 32 64 0 64 1 64 1 64
      { original with inputs := replaced original.inputs 0 4 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2.2 (marked "tensor_map_q") state input).2.2.2.2.2.2.2.1 0 0 0 0
  have none_there : Elsewhere (marked "tensor_map_q") [0, 0, 0, 0] (replaced original.inputs 0 4) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

/-- No entry of the page tables: the weights remain. -/
theorem sm100_paged_without_weights :
    let spec := sm100_mqa_logits.sm100_paged_mqa_logits_spec (𝕜 := ℚ) 1 32 64 1 64 0 1 1 1
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ Sm100PagedLogitsLayout ℚ 1 32 64 1 64 0 1 1 1
      { original with inputs := replaced original.inputs 2 7 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2.2 (marked "tensor_map_weights") state input).2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 0
  have none_there : Elsewhere (marked "tensor_map_weights") [0, 0, 0] (replaced original.inputs 2 7) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

end Logits

namespace Flash2Bwd

def launched : SourceEnv :=
  marked "params.q_ptr" [("Kernel_traits.kBlockM", 32), ("Kernel_traits.AtomLayoutMdQ", 2),
    ("Kernel_traits.kNWarps", 8)]

/-- No key: the queries remain. -/
theorem without_queries :
    let spec :=
      CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec
        (𝕜 := ℝ) 1 1 1 64 0 1 (fun _ => 64) fun _ => 0
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ Flash2.DqDkDvLayout 1 1 1 64 0 1 (fun _ => 64) (fun _ => 0)
      { original with inputs := replaced original.inputs 0 1 } := by
  intro spec original state input holds
  have tile : Flash2.HasTile launched 1 :=
    ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 launched 1 tile state input).2.2.2.2.1 0 0 0 0
  have none_there : Elsewhere launched [0, 0, 0, 0] (replaced original.inputs 0 1) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

end Flash2Bwd

namespace Flash2Fwd

/-- No new key and no rotary table: the queries remain. -/
theorem without_queries :
    let spec :=
      CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template.flash_fwd_splitkv_kernel_spec
        (𝕜 := ℝ) 1 1 1 64 (fun _ => 64) 0 64 0 0 1 false
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ Flash2.SplitForwardLayout 1 1 1 64 (fun _ => 64) 0 64 0 0 1 false
      { original with inputs := replaced original.inputs 0 15 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "params.q_ptr") state input).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 0 0
  have none_there : Elsewhere (marked "params.q_ptr") [0, 0, 0, 0] (replaced original.inputs 0 15) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

end Flash2Fwd

namespace Aiter

/-- No key: the queries remain. -/
theorem forward_without_queries :
    let spec := AITER.AttnFwd.spec (𝕜 := ℝ) 1 1 1 64 64 0
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : InputOf spec),
    ¬ AITER.AttnFwd.KernelLayout 1 1 1 64 64 0
      { original with inputs := replaced original.inputs 0 1 } := by
  intro spec original input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "Q") input).2.2.1 0 0 0 0
  have none_there : Elsewhere (marked "Q") [0, 0, 0, 0] (replaced original.inputs 0 1) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

theorem backward_without_queries :
    let spec := AITER.BwdNoncausal.spec (𝕜 := ℝ) 1 1 1 64 64 0
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : InputOf spec),
    ¬ AITER.BwdNoncausal.KernelLayout 1 1 1 64 64 0
      { original with inputs := replaced original.inputs 0 1 } := by
  intro spec original input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "Q") input).2.2.1 0 0 0 0
  have none_there : Elsewhere (marked "Q") [0, 0, 0, 0] (replaced original.inputs 0 1) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

/-- No query: the keys remain. -/
theorem backward_without_keys :
    let spec := AITER.BwdNoncausal.spec (𝕜 := ℝ) 1 1 1 64 0 64
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : InputOf spec),
    ¬ AITER.BwdNoncausal.KernelLayout 1 1 1 64 0 64
      { original with inputs := replaced original.inputs 1 0 } := by
  intro spec original input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "K") input).2.2.2.1 0 0 0 0
  have none_there : Elsewhere (marked "K") [0, 0, 0, 0] (replaced original.inputs 1 0) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

end Aiter

namespace Flash3

/-- Keys without columns: the values remain. -/
theorem backward_without_values :
    let spec :=
      CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90.FlashAttnBwdSm90_spec
        (𝕜 := ℝ) 1 1 1 0 64 1 1 (fun _ => 64) fun _ => 64
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ Flash3.GradientsLayout 1 1 1 0 64 1 1 (fun _ => 64) (fun _ => 64)
      { original with inputs := replaced original.inputs 2 1 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "mainloop.tma_load_V") 0 0 0 0 0 0 rfl rfl rfl rfl rfl rfl state input).2.2.2.2.2.2.2.2.2.1
      0 0 0 0
  have none_there : Elsewhere (marked "mainloop.tma_load_V") [0, 0, 0, 0] (replaced original.inputs 2 1) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

/-- No query: the padded rows of the sums remain. -/
theorem preprocess_without_sums :
    let spec :=
      CUDA.flash_attention_3.src.hopper.flash_bwd_preprocess_kernel.FlashAttnBwdPreprocess_spec
        (𝕜 := ℝ) 1 1 64 64 0 64 1
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ Flash3.PreprocessLayout (𝕜 := ℝ) 1 1 64 64 0 64 1
      { original with inputs := replaced original.inputs 4 5 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "ptr_dPsum") state input).2.2.2.2.2.2.1 0 0 0
  have none_there : Elsewhere (marked "ptr_dPsum") [0, 0, 0] (replaced original.inputs 4 5) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

/-- No split: the output that is kept remains. -/
theorem combine_without_output :
    let spec :=
      CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel.FlashAttnFwdCombine_spec
        (𝕜 := ℝ) 1 1 64 (fun _ => 64) fun _ => 0
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ Flash3.CombineLayout 1 1 64 (fun _ => 64) (fun _ => 0)
      { original with inputs := replaced original.inputs 31 32 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "params.ptr_O") state input).2.2.2.2.1 0 0 0 0
  have none_there : Elsewhere (marked "params.ptr_O") [0, 0, 0, 0] (replaced original.inputs 31 32) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

/-- No new key and no rotary table: the queries' second factor remains. -/
theorem forward_without_qv :
    let spec :=
      CUDA.flash_attention_3.src.hopper.flash_fwd_kernel_sm90.FlashAttnFwdSm90_spec
        (𝕜 := ℝ) 1 1 1 64 64 0 0 (fun _ => 64) (fun _ => 64) (fun _ => 0) fun _ => 1
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ Flash3.ForwardLayout 1 1 1 64 64 0 0 (fun _ => 64) (fun _ => 64) (fun _ => 0) (fun _ => 1)
      { original with inputs := replaced original.inputs 1 0 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "mainloop.ptr_Qv") 0 0 0 0 rfl rfl rfl rfl state input).2.2.2.2.2.2.2.2.2.2.2.1
      0 0 0 0
  have none_there : Elsewhere (marked "mainloop.ptr_Qv") [0, 0, 0, 0] (replaced original.inputs 1 0) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member base

/-- The same launch, with the view of the sums in the place of that of the output. -/
theorem forward_without_output :
    let spec :=
      CUDA.flash_attention_3.src.hopper.flash_fwd_kernel_sm90.FlashAttnFwdSm90_spec
        (𝕜 := ℝ) 1 1 1 64 64 0 0 (fun _ => 64) (fun _ => 64) (fun _ => 0) fun _ => 1
    let original : LayoutOf spec := spec.Layout.get rfl
    ∀ (_ : StateOf spec) (_ : InputOf spec),
    ¬ Flash3.ForwardLayout 1 1 1 64 64 0 0 (fun _ => 64) (fun _ => 64) (fun _ => 0) (fun _ => 1)
      { original with outputs := replaced original.outputs 3 4 } := by
  intro spec original state input holds
  obtain ⟨view, member, base, -⟩ :=
    (holds.2 (marked "epilogue.ptr_O") 0 0 0 0 rfl rfl rfl rfl state input).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      0 0 0 0 0
  have none_there : Elsewhere (marked "epilogue.ptr_O") [0, 0, 0, 0, 0] (replaced original.outputs 3 4) :=
    elsewhere_of (by decide +kernel +zetaReduce)
  exact none_there view member (base.trans (by decide +kernel))

end Flash3

end AMDGPU.Shared.Rejects
