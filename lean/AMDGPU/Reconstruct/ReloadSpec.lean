import AMDGPU.Reconstruct.Plan

/-!
Expected rule of a plan for a scratch load that is issued while earlier scratch loads of the same registers are
outstanding. The machine side is `Semantics/MachineScratchSpec.lean`.
-/

namespace AMDGPU.Plan

/-- The step is one of the plan. After it the enabled lanes hold the words that this load reads, whatever the
earlier loads deliver, and the other lanes hold what the earlier loads leave. `Plan.Valid.correct` turns this into the
result of every execution. An operation counted in `LGKM_CNT` may not write the registers. -/
def ReloadExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (program : Program) (access : Access) (g : Group)
    (i : Fin waves) (x : Point) (count dst slot size : Nat), dst + count ≤ scratchReg → x.finished = false →
    program x.pc = some (.scratchLoad count dst slot, size) →
    (∀ op ∈ x.vm, ∃ first mask values, op = .deliver first mask values ∧
      (first + values.length ≤ scratchReg ∨ scratchReg ≤ first)) →
    (∀ op ∈ x.lgkm, op.hazard (.scratchLoad count dst slot) = false) →
    ∃ y, P.Next program access g i x y ∧ y.pc = x.pc + size ∧ y.lgkm = x.lgkm ∧
      (∃ op, y.vm = x.vm ++ [op]) ∧ y.regs.sgpr = x.regs.sgpr ∧
      ∀ (reg : Nat) (lane : Fin 64), (y.regs.vgpr reg)[lane] =
        if x.regs.exec[lane] ∧ dst ≤ reg ∧ reg < dst + count
        then (x.regs.vgpr (scratchReg + (slot + (reg - dst))))[lane] else (x.regs.vgpr reg)[lane]

/-- No step of a plan issues a scratch load of a register that an operation in `LGKM_CNT` or a flat
operation will write. -/
def ReloadLimitsExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (program : Program) (access : Access) (g : Group)
    (i : Fin waves) (x y : Point) (count dst slot size : Nat),
    program x.pc = some (.scratchLoad count dst slot, size) →
    (∃ op ∈ x.lgkm, op.hazard (.scratchLoad count dst slot) = true) → ¬P.Next program access g i x y

end AMDGPU.Plan
