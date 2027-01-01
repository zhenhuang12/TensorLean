import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Run

/-! Addresses in LDS, part 0. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second

set_option maxRecDepth 1000000

set_option maxHeartbeats 1000000 in
theorem places0 :
    placesOk graph tables.known 60 4 ((tables.places.drop (40 * 0)).take 40) = true := by
  refine placesOk_of_chunks 10 4 (by kernel_rfl) fun k small => ?_
  match k, small with
  | 0, _ => show _ = true; kernel_rfl
  | 1, _ => show _ = true; kernel_rfl
  | 2, _ => show _ = true; kernel_rfl
  | 3, _ => show _ = true; kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second
