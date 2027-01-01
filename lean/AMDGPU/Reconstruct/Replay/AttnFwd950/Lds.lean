import AMDGPU.Reconstruct.FootprintSound
import AMDGPU.Reconstruct.Replay.AttnFwd950.Paths

/-! The LDS accesses of the captured `attn_fwd` kernel of gfx950, on both of its paths. -/

namespace AMDGPU.Footprint.AttnFwd950

open Symbolic

set_option maxRecDepth 1000000
set_option exponentiation.threshold 5000

/-- Wave `i` has the work items from `64 * i` on. -/
def facts (i : Fin 4) : Known := [(.vgpr 0, Lanes.pack 64 fun lane => 64 * i.val + lane)]

theorem lds_checked : ∀ taken, check (List.ofFn facts) (graph taken) (events taken) (path taken).1.interval 32768 [6] =
    true := by
  have a : check (List.ofFn facts) first.1.regs.graph first.2 first.1.interval 32768 [6] = true := by kernel_rfl
  have b : check (List.ofFn facts) later.1.regs.graph later.2 later.1.interval 32768 [6] = true := by kernel_rfl
  exact fun taken => match taken with | true => a | false => b

/-- LDS of 32 KiB is needed, and the double stores are not overlooked. -/
theorem lds_rejected : check (List.ofFn facts) first.1.regs.graph first.2 first.1.interval 30000 [6] = false ∧
    check (List.ofFn facts) first.1.regs.graph first.2 first.1.interval 32768 [] = false := by
  constructor <;> kernel_rfl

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
