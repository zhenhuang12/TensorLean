import AMDGPU.Reconstruct.CarrySpec
import AMDGPU.Semantics.MachineTransferSpec

/-! Expected statements for loads from global memory directly into LDS (`BUFFER_LOAD ... LDS`).

Such a load counts in `VM_CNT` (CDNA3 and CDNA4 ISA, section 4.4), and `S_BARRIER` does not wait for it.
The LDS bytes hold the loaded words once the wave has waited. `Plan.NextWith.fill` is the rule for it.
The bytes belong to the wave from the barrier interval of the load to the one of the wait, and no
other operation stores to them. -/

namespace AMDGPU.Plan

/-- Two waves load a word of their own from global memory into LDS and pass a barrier before the load
completes. They wait, pass another barrier, load the word of the other wave and store it. The launch is
correct on every target, and the load into LDS does cross the barrier. -/
def FillExpected : Prop := ∀ target : Target,
  ∃ (program : Program) (access : Access) (start : Machine Unit 2) (final : Memory),
    program 0 = some (.ldsLoad target 1 1 4, 1) ∧
    start.global.read 0 = 1 ∧ start.global.read 4 = 2 ∧
    (∃ bound, start.Correct program access final bound) ∧ final.read 8 = 2 ∧ final.read 12 = 1 ∧
    ∃ op, Crossed program start op ∧ op.space = .global ∧ op.StoresAt .lds 0

/-- Without the wait the other wave reads the word while it is being loaded, and the launch is not
correct for any final memory. -/
def FillUnwaitedExpected : Prop := ∀ target : Target,
  ∃ (program : Program) (access : Access) (start : Machine Unit 2),
    program 0 = some (.ldsLoad target 1 1 4, 1) ∧
    (∃ m, Machine.Reachable program start m ∧ m.Race) ∧
    ¬∃ final bound, start.Correct program access final bound

/-- `DS_READ_B64_TR_B8` is an LDS load for a plan. If its words are aligned, inside LDS and readable, the
wave continues with the bytes that the instruction selects from the planned LDS. -/
def ByteLoadNextExpected : Prop := ∀ (Group : Type) (waves : Nat) (P : Plan Group waves)
    (program : Program) (access : Access) (g : Group) (i : Fin waves) (x : Point) (target : Target)
    (dst addr : VReg) (offset size : Nat),
  let instr := Instr.dsReadTr8 target dst addr offset
  let address := fun lane : Fin 64 => (x.regs.vgpr addr)[lane].toNat + offset
  x.finished = false → program x.pc = some (instr, size) →
  (∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false) → x.regs.full = true →
  (∀ lane, address lane % 8 = 0 ∧ address lane + 8 ≤ access.ldsBytes) →
  (∀ lane, ∀ k < 8, P.Readable g i x (.bload ⟨dst, Vector.ofFn address, (device target).transpose8⟩)
    .lds (address lane + k)) →
  ∃ y, P.Next program access g i x y ∧ y.pc = x.pc + size ∧ ∀ (lane : Fin 64) (k : Fin 8),
    let source := (device target).transpose8 lane k
    wordByte ((y.regs.vgpr (dst + k.val / 4))[lane]) (k.val % 4) =
      P.ldsAt g (x.interval + 1) (address source.1 + source.2.val)

end AMDGPU.Plan
