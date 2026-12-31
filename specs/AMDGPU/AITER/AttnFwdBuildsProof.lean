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

theorem private_descriptor_expected : PrivateDescriptorExpected := ⟨fun _ => ⟨rfl, rfl⟩, rfl, rfl⟩

theorem private_expected : PrivateExpected := by
  intro build privateBytes L before
  refine ⟨?_, rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun firmware entry memory waves start starts => ?_⟩
  · constructor <;> exact fun held =>
      { held with
        legal := { held.legal with }
        placed := fun sizes state input holds layout given =>
          { held.placed sizes state input holds layout given with } }
  · exact { starts with
      wave := fun group index =>
        { starts.wave group index with scratch := fun positive => absurd positive (Nat.lt_irrefl 0) } }

theorem private_verified_expected : PrivateVerifiedExpected := by
  intro build privateBytes target program entry verified
  have same := private_expected build privateBytes
  obtain ⟨L, before, pre⟩ := verified.satisfiable
  exact {
    supported := verified.supported
    satisfiable := ⟨L, before, (same L before).1.mpr pre⟩
    correct := fun firmware L before pre waves start starts =>
      verified.correct firmware L before ((same L before).1.mp pre) waves start
        ((same L before).2.2.2 firmware entry before start starts) }

theorem supported_expected : SupportedExpected :=
  fun _ 𝕜 _ _ _ sizes => AttnFwd.supported_expected 𝕜 sizes

end AMDGPU.AITER.AttnFwd.Build

end
