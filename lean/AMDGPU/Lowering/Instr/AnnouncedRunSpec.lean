import AMDGPU.Lowering.Instr.ArriveRowSpec
import Mathlib.Logic.Relation

/-!
`cp.async.mbarrier.arrive` without `.noinc` in a run of the machine, next to the steps that PTX takes for it.

In PTX the instruction does not wait. It raises the pending count, and its arrival follows once the earlier copies of the thread are done.
The AMD row is `s_waitcnt`, which leaves the barrier alone. `AnnouncedRunExpected` gives a PTX execution for every run of the machine:
the thread issues the instruction in the step in which the wave leaves the row. The copies are done by then, and the arrival follows at
once. The barrier has the same phase at every step, so waits of other threads have the same results.

Before that step PTX lets a phase end while copies are outstanding, because the instruction has not been issued
(`PhaseMayEndExpected`). What PTX does rule out is that the thread, or whoever it tells, goes on after the instruction and the phase ends
before the copies. In the run of the machine no copy is left at that point.
-/

namespace AMDGPU.Lowering.Rows

/-- What the instruction concerns: the barrier, the copies of the thread that are not done, whether the instruction was issued, and its
arrivals that are still to come. -/
structure CopyBarrier where
  phase : Phase
  copies : Nat
  issued : Bool
  arrivals : Nat

/-- The steps of PTX (`ThreadStep.lean`, `.cpAsyncArrive`, and `performAsync` for its arrival). -/
inductive CopyBarrier.Step : CopyBarrier → CopyBarrier → Prop
  /-- Another thread arrives. -/
  | arrive {s} (count : Nat) (some_ : 0 < count) (most : count ≤ s.phase.pending) : Step s { s with phase := s.phase.arrive count }
  /-- Another thread raises the pending count by the same instruction. -/
  | raise {s} : Step s { s with phase := s.phase.announce }
  /-- A copy of the thread ends. -/
  | copy {s} (some_ : 0 < s.copies) : Step s { s with copies := s.copies - 1 }
  /-- The thread issues the instruction. -/
  | announce {s} (first : s.issued = false) :
      Step s { s with phase := s.phase.announce, issued := true, arrivals := s.arrivals + 1 }
  /-- The arrival of the instruction, after the copies. -/
  | land {s} (copies : s.copies = 0) (some_ : 0 < s.arrivals) (most : 1 ≤ s.phase.pending) :
      Step s { s with phase := s.phase.arrive 1, arrivals := s.arrivals - 1 }

/-- PTX has executions in which a phase ends while copies are outstanding that were issued before the instruction. -/
def PhaseMayEndExpected : Prop :=
  ∀ expected copies : Nat, 0 < expected →
    Relation.ReflTransGen CopyBarrier.Step ⟨Phase.init expected, copies, false, 0⟩ ⟨⟨1, expected, expected, 0⟩, copies, false, 0⟩

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- From step `from'` to step `k` the wave has passed the wait, with nothing outstanding. -/
def Passed (program : Program) (run : Nat → Machine Group waves) (g : Group) (i : Fin waves) (from' k : Nat) : Prop :=
  ∃ j, from' ≤ j ∧ j < k ∧ Machine.Issue program ((run j).wave g i) ((run (j + 1)).wave g i) ∧ ((run j).wave g i).outstanding = []

open Classical in
/-- The PTX state for step `k`. Operations of the wave count as copies. -/
noncomputable def ptxState (program : Program) (run : Nat → Machine Group waves) (phases : Nat → Phase) (g : Group) (i : Fin waves)
    (from' k : Nat) : CopyBarrier :=
  ⟨phases k, if Passed program run g i from' k then 0 else ((run k).wave g i).outstanding.length,
    decide (Passed program run g i from' k), 0⟩

/-- `phases` is the barrier at each step, which other threads change as PTX allows. The wave starts at the row with any
operations outstanding. Each step of the machine is then some steps of PTX, and the wave is in the row exactly until the instruction
is issued. -/
def AnnouncedRunExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (phases : Nat → Phase) (g : Group) (i : Fin waves) (pc size from' : Nat),
    (∀ k, (run k).Step program (run (k + 1))) → program pc = some (waitAll, size) →
    ((run from').wave g i).status = .running → ((run from').wave g i).pc = pc →
    (∀ k, from' ≤ k → 0 < (phases k).pending ∧ (phases (k + 1) = phases k ∨ phases (k + 1) = (phases k).announce ∨
      ∃ count, 0 < count ∧ count ≤ (phases k).pending ∧ phases (k + 1) = (phases k).arrive count)) →
    let state := ptxState program run phases g i from'
    ∀ k, from' ≤ k → Relation.ReflTransGen CopyBarrier.Step (state k) (state (k + 1)) ∧
      (Passed program run g i from' k ∨ ((run k).wave g i).status = .running ∧ ((run k).wave g i).pc = pc)

end AMDGPU.Lowering.Rows
