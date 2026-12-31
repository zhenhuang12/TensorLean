import AMDGPU.Semantics.MachineRun

/-!
Expected behaviour of flat memory operations: the window an address selects, the counters that cover
an operation, and the order of completion (CDNA3 and CDNA4 ISA, sections 10.2 and 10.3).
-/

namespace AMDGPU.Machine

/-- The 64-bit address of a lane. -/
def flatAddress (r : Regs) (addr : VReg) (offset : Nat) (lane : Fin 64) : BitVec 64 :=
  ((r.vgpr (addr + 1))[lane] ++ (r.vgpr addr)[lane]) + BitVec.ofNat 64 offset

/-- The upper half of an address selects the window. In the shared window the lower half is the LDS
address. Outside the shared and private windows the whole address is global. An operation has a
location only if all active lanes select one of these two memories, and faults otherwise. -/
def FlatWindowExpected : Prop :=
  ∀ (r : Regs) (target : Target) (addr offset : Nat),
    let window (lane : Fin 64) := (flatAddress r addr offset lane).extractLsb' 32 32
    let shared := ∀ lane : Fin 64, r.exec[lane] → window lane = (device target).sharedBase
    let global := ∀ lane : Fin 64, r.exec[lane] →
      window lane ≠ (device target).sharedBase ∧ window lane ≠ (device target).privateBase
    (r.locate (.flat target addr offset) = none ↔ ¬shared ∧ ¬global) ∧
    ∀ location, r.locate (.flat target addr offset) = some location →
      location.queue = some .flat ∧
      ((shared ∧ location.space = .lds ∧ ∀ lane : Fin 64, (location.address 0)[lane] =
          some ((flatAddress r addr offset lane).extractLsb' 0 32).toNat) ∨
        (global ∧ location.space = .global ∧ ∀ lane : Fin 64, (location.address 0)[lane] =
          some (flatAddress r addr offset lane).toNat))

/-- Loads and stores through a flat address are outstanding in the flat list. -/
def FlatEffectExpected : Prop :=
  ∀ (r : Regs) (target : Target) (count data addr offset next : Nat) (location : Location),
    r.locate (.flat target addr offset) = some location →
    (∃ op, (Instr.load count data (.flat target addr offset)).effect r next = .memory .flat op ∧
      op.space = location.space) ∧
    ∃ op, (Instr.store count data (.flat target addr offset)).effect r next = .memory .flat op ∧
      op.space = location.space

/-- A wait for zero on both counters covers flat operations. Whether any other wait passes does not
depend on them, so it says nothing about them. The end of the wave covers them too. -/
def FlatWaitExpected : Prop :=
  (∀ w : Wave, w.waited (some 0) (some 0) ↔ w.outstanding = []) ∧
  (∀ (w : Wave) (flat : List Pending) (vm lgkm : Option Nat), ¬(vm = some 0 ∧ lgkm = some 0) →
    (w.waited vm lgkm ↔ { w with flat := flat }.waited vm lgkm)) ∧
  ∀ (program : Program) (w w' : Wave), Issue program w w' → w'.status = .done → w.flat = []

/-- Any outstanding flat operation may be the next to complete, whatever was issued before it. -/
def FlatOrderExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (m : Machine Group waves)
    (g : Group) (i : Fin waves) (before : List Pending) (op : Pending) (after : List Pending),
    (m.wave g i).flat = before ++ op :: after → ∃ m', Step program m m' ∧
      (m'.wave g i).flat = before ++ after ∧ (m'.wave g i).vm = (m.wave g i).vm ∧
      (m'.wave g i).lgkm = (m.wave g i).lgkm

end AMDGPU.Machine
