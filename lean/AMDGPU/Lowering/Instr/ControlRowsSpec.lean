import AMDGPU.Lowering.Instr.CollectiveRowsSpec
import AMDGPU.Lowering.Instr.SyncSpec
import AMDGPU.Semantics.MachineLaunchSpec

/-!
The PTX special registers, `trap` and a guarded `bra`. The dispatch leaves the work-item number in
`VGPR0` and the workgroup number in SGPRs. The extents `%ntid` and `%nctaid` are kernel arguments, which
`LoadParamExpected` covers. AMD has no cluster on gfx942 and gfx950, so cluster numbers are those of a
cluster of one workgroup, constants or `%ctaid`.
-/

namespace AMDGPU.Lowering

inductive GridAxis | x | y | z
  deriving DecidableEq, Repr

def GridAxis.of (axis : GridAxis) (position : Dim3) : Nat :=
  match axis with
  | .x => position.x
  | .y => position.y
  | .z => position.z

/-- `mov.u32 dst, %tid`: a field of 10 bits. -/
def threadNumber (axis : GridAxis) (dst : Nat) (packed : VSrc) : Instr :=
  match axis with
  | .x => .vop2 .and dst (.scalar (.lit 0x3ff)) packed
  | .y => .vop3 .bfeU32 dst packed (.scalar (.lit 10)) (.scalar (.lit 10))
  | .z => .vop2 .lshrrev dst (.scalar (.lit 20)) packed

/-- `mov.u32 dst, %ctaid`. -/
def groupNumber (d : Dispatch) (axis : GridAxis) (dst : Nat) : Instr :=
  .vop1 .mov dst (.scalar (.reg (2 + d.preloadWords + match axis with | .x => 0 | .y => 1 | .z => 2)))

/-- `code` leaves `value` in the active lanes. -/
def Gives (code : List Instr) (r : Regs) (dst : Nat) (value : Fin 64 → Nat) : Prop :=
  ∃ r', Run code r r' ∧ (∀ lane : Fin 64, r.exec[lane] = true → (r'.vgpr dst)[lane].toNat = value lane) ∧
    (∀ lane : Fin 64, r.exec[lane] = false → (r'.vgpr dst)[lane] = (r.vgpr dst)[lane]) ∧
    Keeps r r' [dst] []

/-- `%tid`, `%ctaid` and `%laneid` at any place where the registers of the launch are still held and only
lanes with a work-item are active. `%tid.y` and `%tid.z` need the launch to supply them. -/
def SpecialRegisterExpected : Prop :=
  ∀ (d : Dispatch), d.Supported → ∀ (rest : Regs) (g : d.Group) (i : Fin d.waves) (r : Regs) (dst packed : Nat),
    let launch := d.regs rest g i
    r.vgpr packed = launch.vgpr 0 → (∀ k < 3, r.sgpr (2 + d.preloadWords + k) = launch.sgpr (2 + d.preloadWords + k)) →
    (∀ lane : Fin 64, r.exec[lane] = true → d.Active i lane) →
    (∀ axis : GridAxis, (axis = .y → 0 < d.itemDims) → (axis = .z → 1 < d.itemDims) →
      Gives [threadNumber axis dst (.vgpr packed)] r dst fun lane =>
        axis.of (d.workgroup.position (d.item i lane))) ∧
    (∀ axis : GridAxis, Gives [groupNumber d axis dst] r dst fun _ => axis.of (d.grid.position g)) ∧
    Gives [.mbcnt false dst (.scalar (.lit (-1))) (.scalar (.lit 0)),
      .mbcnt true dst (.scalar (.lit (-1))) (.vgpr dst), .vop2 .and dst (.scalar (.lit 31)) (.vgpr dst)] r dst
      fun lane => d.item i lane % 32

/-- `trap`: no step follows, and the machine reports the wave as faulty. -/
def TrapExpected : Prop :=
  ∀ (program : Program) (access : Access) (w : Wave) (id size : Nat), w.status = .running →
    program w.pc = some (.trap id, size) →
    w.Faulty program access ∧ ∀ w', ¬Machine.Issue program w w'

/-- `@p bra` where the lanes agree: `s_cbranch_*` jumps exactly when its condition holds. -/
def GuardedBranchExpected : Prop :=
  ∀ (program : Program) (w w' : Wave) (cond : Cond) (offset : Int) (size : Nat), w.status = .running →
    program w.pc = some (.cbranch cond offset, size) →
    let target := if cond.eval w.regs then ((w.pc + size : Nat) + offset).toNat else w.pc + size
    (Machine.Issue program w w' ↔ w' = { w with pc := target })

/-- `@p bra` where the lanes may differ: `EXEC` is saved and reduced to the lanes that jump. The others
follow with the complement. -/
def guardLanes (saved p : Nat) (jump : Bool) : List Instr :=
  if jump then [.smov64 saved (.reg execReg), .sand64 execReg (.reg saved) (.reg p)]
  else [.sop64 .andn2 execReg (.reg saved) (.reg p)]

/-- Both parts together are the lanes that were active, and each lane is in the part of its predicate. -/
def GuardLanesExpected : Prop :=
  ∀ (saved p : Nat) (r : Regs), saved + 1 < execReg → p + 1 < saved ∨ saved + 1 < p → p + 1 < execReg →
    ∃ r₁ r₂ : Regs, Run (guardLanes saved p true) r r₁ ∧ Run (guardLanes saved p false) r₁ r₂ ∧
      (∀ lane : Fin 64, r₁.exec[lane] = (r.exec[lane] && r.mask p lane)) ∧
      (∀ lane : Fin 64, r₂.exec[lane] = (r.exec[lane] && !r.mask p lane)) ∧
      (∀ lane : Fin 64, r₂.mask saved lane = r.exec[lane]) ∧
      Keeps r r₁ [] [saved, saved + 1, execReg, execReg + 1] ∧ Keeps r₁ r₂ [] [execReg, execReg + 1]

end AMDGPU.Lowering
