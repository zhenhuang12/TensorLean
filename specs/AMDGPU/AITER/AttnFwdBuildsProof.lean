import AMDGPU.AITER.AttnFwdBuilds
import AMDGPU.AITER.AttnFwdLayout

/-! Proofs of the expected statements of `AttnFwdBuilds`. -/

noncomputable section

namespace AMDGPU.AITER.AttnFwd.Build

open Spec AMDGPU.Lowering

theorem square_expected : SquareExpected := fun _ _ _ _ => rfl

theorem bound_expected : BoundExpected := by
  intro build
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  iterate 5
    · intro name member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> rfl
  · intro name member
    obtain ⟨listed, free⟩ := List.mem_filter.mp member
    replace free : build.fixed name = none := of_decide_eq_true free
    have same (entries : List (String × SrcVar)) :
        (entries.map fun entry => (entry.1, (build.fixed entry.1).getD entry.2)).lookup name =
          entries.lookup name := by
      induction entries with
      | nil => rfl
      | cons entry entries ih =>
        rw [List.map_cons, List.lookup_cons, List.lookup_cons, ih]
        cases equal : name == entry.1
        · rfl
        · rw [← eq_of_beq equal, free]
          rfl
    have bound : ∃ var, AttnFwd.vars.lookup name = some var := by
      refine Option.ne_none_iff_exists'.mp fun missing => ?_
      obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp listed
      simpa using List.lookup_eq_none_iff.mp missing entry inside
    obtain ⟨var, bound⟩ := bound
    unfold Binding.ofVars Build.vars
    simp only [List.lookup_append, same AttnFwd.vars, bound, Option.some_or]

theorem tiled_descriptor_expected : TiledDescriptorExpected := rfl

theorem shared_descriptor_expected : SharedDescriptorExpected := rfl

theorem supported_expected : SupportedExpected :=
  fun _ 𝕜 _ _ _ sizes => AttnFwd.supported_expected 𝕜 sizes

end AMDGPU.AITER.AttnFwd.Build

end
