import AMDGPU.Symbolic.Contracts.BarrierSpec
import AMDGPU.Symbolic.Replay.Code.DqConvert942

/-!
The captured gfx942 `dq_convert` without a wait after its LDS loads. `ds_read_b32 v16` at word 194 is
outstanding at `s_barrier` at word 198, and `buffer_store_dword v16` at word 205 uses the register.
-/

namespace AMDGPU.Symbolic.Replay.DqConvert942

open Contracts

set_option maxRecDepth 1000000

/-- The run passes both barriers and refuses the store. -/
theorem refused : runWords .gfx942 words 1000 = .error (.hazard 205) := by decide +kernel

/-- `s_waitcnt lgkmcnt(0)` in place of the `s_nop` behind that barrier. This is not a captured object. It shows
that the missing wait is the only reason for the refusal at word 205. -/
theorem waited : runWords .gfx942 (words.set 199 0xbf8cc07f) 1000 ≠ .error (.hazard 205) := by
  intro same
  revert same
  decide +kernel

end AMDGPU.Symbolic.Replay.DqConvert942
