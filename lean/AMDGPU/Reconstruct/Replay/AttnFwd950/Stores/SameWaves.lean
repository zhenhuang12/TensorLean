import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.Forms

/-! The check fails if the last two waves have the numbers of the first two. The evaluation only needs the first value
of lane 0 of wave 2, whose address is not the one of the element that wave 0 stores. -/

namespace AMDGPU.Footprint.AttnFwd950

open Separation

set_option maxRecDepth 1000000

theorem same_waves_rejected :
    checkWith (tensors true) (fun i => place (Fin.ofNat 4 (i.val % 2))) = false := by
  rw [Bool.eq_false_iff]
  intro accepted
  have other : ((globalPieces (events true))[1]?.all fun piece => !silent (graph true) (forms true 2) 20 piece 0 &&
      !pieceAt (graph true) (uniforms true 2).product (forms true 2) 20 (tensors true) piece 0 (place 0 1 0)) = true := by
    kernel_rfl
  have inside : ((globalPieces (events true))[1]?).isSome = true := by kernel_rfl
  obtain ⟨piece, found⟩ := Option.isSome_iff_exists.mp inside
  rw [found, Option.all_some, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at other
  obtain ⟨_, found', same⟩ := ((decision_expected _ _ _ _ _ _ _ _).mp accepted).1 2 1 0 ⟨piece, found, other.1⟩
  cases found.symm.trans found'
  exact Bool.false_ne_true (other.2.symm.trans same)

end AMDGPU.Footprint.AttnFwd950
