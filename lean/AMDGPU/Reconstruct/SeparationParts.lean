import AMDGPU.Reconstruct.Separation

/-!
The check of the stores of a run in parts: the places of each wave, and that no place occurs twice. Each part is one
evaluation in the kernel, and the parts of a certificate can be in different modules, so that none of them needs much
memory.
-/

namespace AMDGPU.Separation

open Symbolic

variable {waves : Nat} (G : Graph) (uniforms : Fin waves → Uniform) (forms : Fin waves → Log (Option Wide))
  (fuel : Nat) (tensors : List Tensor) (events : List Event) (place : Fin waves → Nat → Fin 64 → Nat × List Nat)

/-- Each lane of the wave stores nothing, or `place` names the element that each of its values goes to. -/
def wavePlaced (i : Fin waves) : Bool :=
  let list := globalPieces events
  (List.finRange list.length).all fun n => (List.finRange 64).all fun lane =>
    silent G (forms i) fuel list[n] lane ||
      pieceAt G (uniforms i).product (forms i) fuel tensors list[n] lane (place i n lane)

/-- No two values have the same place, those of lanes that store nothing included. -/
def placesDiffer : Bool :=
  fresh ((slots waves (globalPieces events).length).map fun slot =>
    key tensors (place slot.1 slot.2.1 slot.2.2)) 0

theorem check_of_waves (placed : ∀ i, wavePlaced G uniforms forms fuel tensors events place i = true)
    (differ : placesDiffer tensors events place = true) :
    check G uniforms forms fuel tensors events place = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun slot member => ?_, fresh_complete ?_ (by simp)⟩
  · obtain ⟨-, loud⟩ := List.mem_filter.mp member
    have here := List.all_eq_true.mp (List.all_eq_true.mp (placed slot.1) slot.2.1 (List.mem_finRange _))
      slot.2.2 (List.mem_finRange _)
    exact (Bool.or_eq_true_iff.mp here).resolve_left (by simpa using loud)
  · exact (fresh_sound differ).1.sublist (List.filter_sublist.map _)

end AMDGPU.Separation
