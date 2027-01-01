import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Tauto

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

/-- Of these, the launches of the objects with a fp32 accumulator, `a32`. -/
def AsmBackwardWide (gfx950 : Bool) (varlen deterministic : Prop) (Lq Lk : ℕ) : Prop :=
  (varlen ∨ 16 < Lq) ∧ ¬deterministic ∧ ¬OneBlock gfx950 varlen Lk

/-- And those of the objects with a bf16 accumulator, `a16`. -/
def AsmBackwardHalf (gfx950 : Bool) (varlen : Prop) (Lq Lk : ℕ) : Prop := 16 < Lq ∧ OneBlock gfx950 varlen Lk

/-- The two kinds of objects share the launches of the assembly kernels. -/
theorem asmBackwardChosen_iff (gfx950 : Bool) (varlen deterministic : Prop) (Lq Lk : ℕ) :
    AsmBackwardChosen gfx950 varlen deterministic Lq Lk ↔
      AsmBackwardWide gfx950 varlen deterministic Lq Lk ∨ AsmBackwardHalf gfx950 varlen Lq Lk := by
  unfold AsmBackwardChosen AsmBackwardWide AsmBackwardHalf OneBlock
  tauto

end AMDGPU.Shared
