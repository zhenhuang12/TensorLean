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

The barrier may also count bytes (`mbarrier.expect_tx`). With bytes missing a phase stays open although all arrivals are in, and the
instruction may be issued then too. The row leaves the barrier alone, so the phase here is that of PTX with its count of bytes.
-/

namespace AMDGPU.Lowering.Rows

/-- The bound of PTX on a pending count and on the size of a count of bytes (`MBar.countMax`). -/
def Phase.countMax : Nat := 2 ^ 20 - 1

/-- What other threads and the ends of their copies can do to a barrier, where PTX defines it. -/
inductive Phase.Moves (p : Phase) : Phase → Prop
  | arrive (count : Nat) (some_ : 0 < count) (most : count ≤ p.pending) : Moves p (p.arrive count)
  /-- `cp.async.mbarrier.arrive` of another thread. -/
  | raise (room : p.pending + 1 ≤ countMax) : Moves p p.announce
  | expectTx (bytes : Nat) (room : (p.expectTx bytes).tx.natAbs ≤ countMax) : Moves p (p.expectTx bytes)
  | completeTx (bytes : Nat) (room : (p.completeTx bytes).tx.natAbs ≤ countMax) : Moves p (p.completeTx bytes)

/-- An arrival or a byte is missing. -/
def Phase.Open (p : Phase) : Prop := ¬(p.pending = 0 ∧ p.tx = 0)

/-- What the instruction concerns: the barrier, the copies of the thread that are not done, whether the instruction was issued, and its
arrivals that are still to come. -/
structure CopyBarrier where
  phase : Phase
  copies : Nat
  issued : Bool
  arrivals : Nat

/-- The steps of PTX (`ThreadStep.lean`, `.cpAsyncArrive`, and `performAsync` for its arrival). -/
inductive CopyBarrier.Step : CopyBarrier → CopyBarrier → Prop
  /-- Another thread, or the end of its copy. -/
  | other {s phase} (moves : s.phase.Moves phase) : Step s { s with phase }
  /-- A copy of the thread ends. -/
  | copy {s} (some_ : 0 < s.copies) : Step s { s with copies := s.copies - 1 }
  /-- The thread issues the instruction. -/
  | announce {s} (first : s.issued = false) (room : s.phase.pending + 1 ≤ Phase.countMax) :
      Step s { s with phase := s.phase.announce, issued := true, arrivals := s.arrivals + 1 }
  /-- The arrival of the instruction, after the copies. -/
  | land {s} (copies : s.copies = 0) (some_ : 0 < s.arrivals) (most : 1 ≤ s.phase.pending) :
      Step s { s with phase := s.phase.arrive 1, arrivals := s.arrivals - 1 }

/-- PTX leaves it undefined to issue the instruction here: the pending count has no room. -/
def CopyBarrier.Wrong (s : CopyBarrier) : Prop := s.issued = false ∧ Phase.countMax < s.phase.pending + 1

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
operations outstanding. Each step of the machine is then some steps of PTX, or PTX leaves it undefined to issue the instruction at that
time. The wave is in the row exactly until the instruction is issued. -/
def AnnouncedRunExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (phases : Nat → Phase) (g : Group) (i : Fin waves) (pc size from' : Nat),
    Machine.Trace program run → program pc = some (waitAll, size) →
    ((run from').wave g i).status = .running → ((run from').wave g i).pc = pc →
    (∀ k, from' ≤ k → (phases k).Open ∧ (phases (k + 1) = phases k ∨ (phases k).Moves (phases (k + 1)))) →
    let state := ptxState program run phases g i from'
    ∀ k, from' ≤ k → (Relation.ReflTransGen CopyBarrier.Step (state k) (state (k + 1)) ∨ (state k).Wrong) ∧
      (Passed program run g i from' k ∨ ((run k).wave g i).status = .running ∧ ((run k).wave g i).pc = pc)

end AMDGPU.Lowering.Rows
