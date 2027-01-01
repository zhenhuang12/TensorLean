import AMDGPU.AITER.AttnFwd
import AMDGPU.Shared.KernelFlash2Fwd

/-!
The layout of `attn_fwd` says what `AttnFwd` expects of it, entry by entry.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwd

open Spec AMDGPU.Lowering AMDGPU.Shared AMDGPU.Shared.Flash2
open CUDA.flash_attention_2.src.csrc.flash_attn.src

theorem descriptor_expected : DescriptorExpected := ⟨rfl, rfl⟩

theorem target_descriptor_expected : TargetDescriptorExpected := by
  intro target
  cases target <;> rfl

theorem vars_fit : VarsFit := ⟨by decide, rfl⟩

theorem binding_expected : BindingExpected := ⟨rfl, by decide⟩

theorem divisibility_expected : DivisibilityExpected := by
  unfold DivisibilityExpected
  decide

theorem build_expected : BuildExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨_, rfl, by norm_num, by norm_num, by norm_num⟩, rfl⟩ <;>
    · unfold Fixed
      decide

theorem mem_spec_expected : MemSpecExpected := by
  intro 𝕜 _ _ _ target
  exact ⟨target_descriptor_expected target, rfl, divisibility_expected, rfl, rfl⟩

theorem sizes_expected : SizesExpected := fun _ _ _ _ => ⟨rfl, rfl⟩

/-- An entry of plain memory or a scalar whose expressions read no cluster has nothing to reject. -/
theorem unsupported_eq_nil {T : Type} {view : TensorLayout T} (box : view.box = none)
    (extent : view.extent = none) (swizzle : view.swizzle = none) (allocated : view.allocated = none)
    (var : anyEntry readsCluster view.shape view.var = false)
    (offsets : view.f_layout.any (anyEntry readsCluster view.shape) = false) : unsupported view = [] := by
  simp [unsupported, box, extent, swizzle, allocated, var, offsets]

theorem anyEntry_dim {α : Type} {test : α → Bool} {size : ℕ} {rest : Fin size → Shape}
    {x : (Shape.dim size rest).Tensor α} (none : ∀ i, anyEntry test (rest i) (x i) = false) :
    anyEntry test (.dim size rest) x = false :=
  List.any_eq_false.mpr fun i _ => by simp [none i]

theorem check_ok {S : MemSpec} {sizes : S.Sizes}
    {layout : Layout (S.State sizes) (S.In sizes) (S.Out sizes)}
    (given : (S.spec sizes).Layout = some layout) (inputs : ∀ view ∈ layout.inputs, unsupported view = [])
    (outputs : ∀ view ∈ layout.outputs, unsupported view = []) : S.check sizes = .ok () := by
  have none {T : Type} (side) (views : List (TensorLayout T)) (each : ∀ view ∈ views, unsupported view = []) :
      rejectionsIn side views = [] :=
    List.flatMap_eq_nil_iff.mpr fun place member => by
      rw [each _ (List.fst_mem_of_mem_zipIdx member), List.map_nil]
  have empty : layout.rejections = [] := by
    rw [Layout.rejections, none _ _ inputs, none _ _ outputs, List.append_nil]
  simp only [MemSpec.check, given, Layout.check, empty, ite_true]

/-- Closes `unsupported view = []` for a view of the layout. -/
macro "supported_entry" : tactic =>
  `(tactic| (
    refine unsupported_eq_nil rfl rfl rfl rfl ?_ ?_
    · first | rfl | (repeat refine anyEntry_dim fun _ => ?_) <;> rfl | decide
    · first | rfl | (repeat refine anyEntry_dim fun _ => ?_) <;> rfl))

theorem supported_expected : SupportedExpected := by
  intro 𝕜 _ _ _ sizes
  refine check_ok rfl ?_ ?_ <;> repeat' refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  all_goals first | exact fun _ member => nomatch member | supported_entry

theorem result_expected : ResultExpected := by
  intro B Hk G D Lq Lk input b i h
  have same (j) := visible_expected _ _ _ _ _ (input.problem b) h i j
  have row := masked_row (input.problem b) (flash.visible (input.problem b)) _ h i same
  exact ⟨fun d => Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ =>
    congrArg (· * input.v b j (kvHead h) d) (row.softmax_eq j), row.logsumexp_eq⟩

theorem pre_expected : PreExpected := by
  intro B Hk G D Lq Lk input
  dsimp only [spec]
  compare_ranges

theorem domain_expected : DomainExpected := by
  intro B Hk G D Lq Lk input
  rw [pre_expected, forward_pre_expected]
  constructor
  · rintro ⟨q, k, v, settings, few⟩
    exact ⟨⟨q, k, v, few⟩, settings⟩
  · rintro ⟨⟨q, k, v, few⟩, settings⟩
    exact ⟨q, k, v, settings, few⟩

theorem launch_expected : LaunchExpected := by
  intro B Hk G D Lq Lk
  refine ⟨_, rfl, rfl, fun env input => ?_⟩
  expand_launch
  simp only [rowPlace, SmallStorage, StorageServed]
  read_conditions
  try compare_conditions

/-- The values that a build fixes. -/
def constants (vars : List (String × SrcVar)) : List (String × ℤ) :=
  vars.filterMap fun entry => match entry.2 with
    | .compileTime k => some (entry.1, k)
    | _ => none

/-- Contiguous tensors of 1 batch and 2 heads of 128 rows. -/
def sampleEnv : SourceEnv where
  value name := ((constants vars ++ [("stride_qz", 32768), ("stride_qh", 16384), ("stride_qm", 128),
    ("stride_kz", 32768), ("stride_kh", 16384), ("stride_kn", 128), ("stride_vz", 32768),
    ("stride_vh", 16384), ("stride_vk", 128), ("stride_oz", 32768), ("stride_oh", 16384),
    ("stride_om", 128), ("stride_lse_z", 256), ("stride_lse_h", 128), ("gridDim.x", 2), ("gridDim.y", 1),
    ("gridDim.z", 1)]).lookup name).getD 0
  array _ _ := 0

def sampleInput : Inputs ℝ 1 2 1 128 128 128 where
  q _ _ _ _ := 0
  k _ _ _ _ := 0
  v _ _ _ _ := 0
  scale_softmax := 11863283 / 134217728
  softcap := 0
  alibi_slopes := none
  window_size_left := -1
  window_size_right := -1

theorem launch_exists : LaunchExists := by
  obtain ⟨layout, given, -, launches⟩ := launch_expected 1 2 1 128 128 128
  refine ⟨layout, sampleEnv, sampleInput, given, (launches _ _).mpr ?_, (pre_expected _ _ _ _ _ _ _).mpr ?_,
    by decide, by decide⟩
  · dsimp only [sampleInput]
    simp only [Shared.Flag, GridIs, Unused, tileCount, rowPlace, SmallStorage, StorageServed]
    decide +kernel
  · norm_num [sampleInput]

/-- Every key is seen, with the score 0. -/
theorem sample_score (b h i j) : Sees (sampleInput.problem b) i j ∧
    score (sampleInput.problem b) h i j = 0 := by
  refine ⟨⟨fun wide => absurd wide (show ¬(0 : ℤ) ≤ -1 by decide),
    fun wide => absurd wide (show ¬(0 : ℤ) ≤ -1 by decide)⟩, ?_⟩
  have product : dotProduct (sampleInput.problem b) h i j = ∑ _ : Fin 128, (0 : ℝ) * 0 := rfl
  have capped : softcapped 0 (11863283 / 134217728 * dotProduct (sampleInput.problem b) h i j) - 0 = 0 := by
    rw [product, softcapped, ite_eq_left rfl]
    simp
  exact capped

theorem layout_expected : LayoutExpected := by
  intro B Hk G D Lq Lk
  refine ⟨_, rfl, rfl, ?_⟩
  intro env input
  refine ⟨by passes_at 3, by derives_at 4; rfl, fun b i h d => by reads_at 0; rfl,
    fun b j g d => by reads_at 1; rfl, fun b j g d => by reads_at 2; rfl, fun b i h d => ?_,
    fun b i h => by writes_at 1; rfl⟩
  writes_at 0 scaled by outputMagnitude_eq _ _ _ h i d
    (visible_expected _ _ _ _ _ (input.problem b) h i); rfl

theorem buffers_expected : BuffersExpected := by
  intro B Hk G D Lq Lk
  kernel_buffers

end AMDGPU.AITER.AttnFwd

end
