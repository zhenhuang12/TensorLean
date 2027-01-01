import AMDGPU.Reconstruct.FootprintSound
import AMDGPU.Reconstruct.Replay.AttnFwd950.Lds.Later

/-! The LDS accesses of the captured `attn_fwd` kernel of gfx950, on both of its paths. -/

namespace AMDGPU.Footprint.AttnFwd950

open Symbolic

set_option maxRecDepth 1000000
set_option exponentiation.threshold 5000

theorem lds_checked : ∀ taken, check (List.ofFn facts) (graph taken) (events taken) (path taken).1.interval 32768 [6] =
    true :=
  fun taken => match taken with | true => first_checked | false => later_checked

theorem facts_hold {env : Env} {i : Fin 4}
    (items : ∀ lane : Fin 64, (env.regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * i.val + lane)) :
    (facts i).Holds env := by
  intro entry member
  obtain rfl := List.mem_singleton.mp member
  refine (Lanes.pack_eq fun lane => ?_).symm
  show _ = ((env.regs.vgpr 0)[lane]).toNat
  rw [items lane, BitVec.toNat_ofNat]
  have := i.isLt; have := lane.isLt
  exact (Nat.mod_eq_of_lt (by omega)).symm

end AMDGPU.Footprint.AttnFwd950
