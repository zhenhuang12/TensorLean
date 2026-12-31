import AMDGPU.Reconstruct.RunSpec

/-! Expected statements for LDS operations that a wave has outstanding when it passes a barrier.

`S_BARRIER` waits for no counter (CDNA3 and CDNA4 ISA, section 4.3), so such an operation completes
in a later barrier interval. `Plan.Carries` lists when a plan may allow it: a byte it stores still
belongs to the wave and keeps its value, and a byte it loads is written by nobody or by the wave
itself after a wait. -/

namespace AMDGPU.Plan

/-- An operation is outstanding in a workgroup whose waves have all passed a barrier. -/
def Crossed (program : Program) (start : Machine Unit 2) (op : Pending) : Prop :=
  ∃ m : Machine Unit 2, Machine.Reachable program start (m.openBarrier ()) ∧ (∀ i, (m.wave () i).status = .barrier) ∧
    ∃ i, op ∈ (m.wave () i).outstanding

/-- Two waves store to a word of their own in LDS, pass a barrier before the store completes, wait
and load the word, pass another barrier before the load completes, wait and overwrite the word. The
launch is correct, and the store and the load do cross. -/
def CarryExpected : Prop :=
  ∃ (program : Program) (access : Access) (start : Machine Unit 2) (final : Memory),
    (∃ bound, start.Correct program access final bound) ∧ final.read 0 = 1 ∧ final.read 4 = 2 ∧
    (∃ op, Crossed program start op ∧ op.StoresAt .lds 0) ∧
    ∃ op, Crossed program start op ∧ op.ReadsAt .lds 0

/-- The conditions are needed. If another wave stores to the byte in the next interval, the load
races with that store. -/
def CarryRaceExpected : Prop :=
  ∃ (program : Program) (access : Access) (start : Machine Unit 2),
    (∃ op, Crossed program start op ∧ op.ReadsAt .lds 0) ∧
    (∃ m, Machine.Reachable program start m ∧ m.Race) ∧
    ¬∃ final bound, start.Correct program access final bound

end AMDGPU.Plan
