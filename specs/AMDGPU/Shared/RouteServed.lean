import Mathlib.Data.Nat.Notation

/-!
The launches for which the public entry points of AITER choose its assembly attention kernels
(`docs/amdgpu/differences/official-route.md`). The other ones go to Composable Kernel.
-/

namespace AMDGPU.Shared

/-- `flash_attn_forward`, of sequences of one length. `flash_attn_varlen_forward` has no such condition. -/
def AsmForwardChosen (varlen : Prop) (Lq : ℕ) : Prop := varlen ∨ 128 < Lq

/-- On gfx950 a batch of sequences of one length with at most 256 keys has one block of keys. -/
def OneBlock (gfx950 : Bool) (varlen : Prop) (Lk : ℕ) : Prop := gfx950 = true ∧ ¬varlen ∧ Lk ≤ 256

/-- `flash_attn_backward` and `flash_attn_varlen_backward`. -/
def AsmBackwardChosen (gfx950 : Bool) (varlen deterministic : Prop) (Lq Lk : ℕ) : Prop :=
  (varlen ∨ 16 < Lq) ∧ (¬deterministic ∨ OneBlock gfx950 varlen Lk)

end AMDGPU.Shared
