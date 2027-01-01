import AMDGPU.Reconstruct.Plan
import AMDGPU.Reconstruct.WideAtomicSpec

/-! Expected statements for 64-bit atomic operations in a plan. `Plan.NextWith.atomic` accepts one when
each active lane has a cell of its own that nobody else accesses. The lane order does not show then: a
lane returns the value from the launch. Several updates of one cell need another argument, because the
returned values, and for `CMPSWAP_X2` the final value, depend on the order. -/

namespace AMDGPU.Plan

/-- A wave continues past a 64-bit atomic operation with the launch values of its cells. -/
def AtomicNextExpected : Prop := ∀ (Group : Type) (waves : Nat) (P : Plan Group waves)
    (C : Cells Group waves) (program : Program) (access : Access) (g : Group) (i : Fin waves) (x : Point)
    (op : WideAtomicOp) (first data compare : VReg) (address : Address) (location : Location)
    (queue : Queue) (size : Nat),
  let instr := Instr.wideAtomic op (some first) address data compare
  let Cell := fun (lane : Fin 64) place =>
    x.regs.exec[lane] = true ∧ (location.address 0)[lane] = some place
  x.finished = false → program x.pc = some (instr, size) →
  (∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false) →
  x.regs.locate address = some location → location.space = .global → location.queue = some queue →
  queue ≠ .flat → C.turns →
  (∀ lane place, Cell lane place → place % 8 = 0 ∧
    ∀ k < 8, access.readable (place + k) ∧ access.writable (place + k)) →
  (∀ lane other place, Cell lane place → Cell other place → lane = other) →
  (∀ lane place, Cell lane place → (∀ k < 8, C.solo (place + k) = some (g, i)) ∧
    P.globalEnd.read64 place = op.leaves x.regs data compare lane (P.globalStart.read64 place)) →
  ∃ y, P.NextWith C program access g i x y ∧ y.pc = x.pc + size ∧
    ∀ lane place, Cell lane place → y.regs.pairAt first lane = P.globalStart.read64 place

/-- Two waves with two lanes each update four adjacent cells and store what they found. Cell `c` starts
with `c` in its upper word and an all-ones lower word. Every lane adds 1, or replaces the value 0xffffffff
by 1. The other operations take 1 as their operand. All executions end with the same memory. -/
def SoloAtomicExpected : Prop := ∀ op : WideAtomicOp,
  ∃ (program : Program) (access : Access) (start : Machine Unit 2) (final : Memory),
    program 0 = some (.wideAtomic op (some 10) (.global 1 0) 4 8, 1) ∧
    (∃ bound, start.Correct program access final bound) ∧
    ∀ c < 4, start.global.read64 (8 * c) = BitVec.ofNat 64 (c * 2 ^ 32 + 0xffffffff) ∧
      final.read64 (32 + 8 * c) = start.global.read64 (8 * c) ∧
      final.read64 (8 * c) = match op with
        -- The operands of `ADD_F64` are denormal numbers, whose sum is that of their codes.
        | .add | .addF64 _ => BitVec.ofNat 64 ((c + 1) * 2 ^ 32)
        | .cmpswap => if c = 0 then 1 else start.global.read64 (8 * c)
        | .sub | .xor => BitVec.ofNat 64 (c * 2 ^ 32 + 0xfffffffe)
        | .smax | .umax | .or => start.global.read64 (8 * c)
        | .swap | .smin | .umin | .and | .dec => 1
        | .inc => 0

/-- Two lanes that replace 0 in one cell by different values leave either of them, so the launch is not
correct for any final memory. -/
def SharedAtomicExpected : Prop :=
  ∃ (program : Program) (access : Access) (start : Machine Unit 1),
    program 0 = some (.wideAtomic .cmpswap none (.global 1 0) 4 8, 1) ∧
    (∀ value : BitVec 64, value = 1 ∨ value = 2 → ∃ m, Machine.Reachable program start m ∧ m.Finished ∧
      m.global.read64 0 = value) ∧
    ¬∃ final bound, start.Correct program access final bound

end AMDGPU.Plan
