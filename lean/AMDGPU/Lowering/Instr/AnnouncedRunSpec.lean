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
instruction may be issued then too. The row leaves the barrier alone, so the phase here is that of PTX with its count of bytes. A program that
announces each copy by `expect_tx` before it ends has a phase that misses something at every step, which is proved here (`PlannedRunExpected`).

With `.noinc` the instruction is an arrival of the phase. `NoincArriveExpected` has it for a barrier that counts bytes, where the word of AMD counts an
arrival for each copy that is announced (`Deferred`).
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

/-- What the others do in a program that announces each copy before it ends. `asked` has the sizes of the copies that are announced and not done. -/
inductive Phase.Planned (p : Phase) (asked : List Nat) : Phase → List Nat → Prop
  | arrive (count : Nat) (some_ : 0 < count) (most : count ≤ p.pending) : Planned p asked (p.arrive count) asked
  | raise (room : p.pending + 1 ≤ countMax) : Planned p asked p.announce asked
  | expectTx (bytes : Nat) (some_ : 0 < bytes) (room : (p.expectTx bytes).tx.natAbs ≤ countMax) : Planned p asked (p.expectTx bytes) (bytes :: asked)
  | completeTx (bytes : Nat) (announced : bytes ∈ asked) (room : (p.completeTx bytes).tx.natAbs ≤ countMax) :
      Planned p asked (p.completeTx bytes) (asked.erase bytes)

/-- An arrival or a byte is missing. -/
def Phase.Open (p : Phase) : Prop := ¬(p.pending = 0 ∧ p.tx = 0)

/-- A phase in which the missing bytes are those of the announced copies. -/
structure Phase.Counts (p : Phase) (asked : List Nat) : Prop where
  open_ : p.Open
  some_ : 0 < p.expected
  tx : p.tx = (asked.sum : Nat)
  sizes : ∀ bytes ∈ asked, 0 < bytes

/-- A new barrier is such a phase, each step leads to such a phase, and each step is one of PTX. -/
def PlannedExpected : Prop :=
  (∀ count, 0 < count → (Phase.init count).Counts []) ∧
    ∀ (p p' : Phase) (asked asked' : List Nat), p.Counts asked → p.Planned asked p' asked' → p'.Counts asked' ∧ p.Moves p'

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

/-- In step `k` the wave passes the row while neither an arrival nor a byte is missing. A phase gets there without ending only if a copy is done before its
`expect_tx`, and that comes as the last thing the phase misses. In PTX the arrival of the instruction then ends the phase, and the row does not. -/
def PassesFull (program : Program) (run : Nat → Machine Group waves) (phases : Nat → Phase) (g : Group) (i : Fin waves) (from' k : Nat) : Prop :=
  ¬Passed program run g i from' k ∧ Passed program run g i from' (k + 1) ∧ ¬(phases k).Open

/-- `phases` is the barrier at each step, which other threads and the ends of their copies change in any way that PTX allows. The wave starts at the row with
any operations outstanding. Each step of the machine is then some steps of PTX, or PTX leaves it undefined to issue the instruction at that time, or the
phase misses nothing at that time (`PassesFull`). The wave is in the row exactly until the instruction is issued. -/
def AnnouncedRunExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (phases : Nat → Phase) (g : Group) (i : Fin waves) (pc size from' : Nat),
    Machine.Trace program run → program pc = some (waitAll, size) → ((run from').wave g i).status = .running → ((run from').wave g i).pc = pc →
    (∀ k, from' ≤ k → phases (k + 1) = phases k ∨ (phases k).Moves (phases (k + 1))) →
    let state := ptxState program run phases g i from'
    ∀ k, from' ≤ k →
      (Relation.ReflTransGen CopyBarrier.Step (state k) (state (k + 1)) ∨ (state k).Wrong ∨ PassesFull program run phases g i from' k) ∧
      (Passed program run g i from' k ∨ ((run k).wave g i).status = .running ∧ ((run k).wave g i).pc = pc)

/-- In a program that announces each copy before it ends, a phase always misses something, so the last case does not occur. At step `from'` the barrier is any
phase of such a program, of which `asked` has the announced copies. -/
def PlannedRunExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (phases : Nat → Phase) (asked : Nat → List Nat) (g : Group) (i : Fin waves)
    (pc size from' : Nat), Machine.Trace program run → program pc = some (waitAll, size) →
    ((run from').wave g i).status = .running → ((run from').wave g i).pc = pc →
    (phases from').Counts (asked from') →
    (∀ k, from' ≤ k → (phases (k + 1) = phases k ∧ asked (k + 1) = asked k) ∨ (phases k).Planned (asked k) (phases (k + 1)) (asked (k + 1))) →
    let state := ptxState program run phases g i from'
    ∀ k, from' ≤ k → (Relation.ReflTransGen CopyBarrier.Step (state k) (state (k + 1)) ∨ (state k).Wrong) ∧
      (Passed program run g i from' k ∨ ((run k).wave g i).status = .running ∧ ((run k).wave g i).pc = pc)

/-- The premises of `PlannedRunExpected`, and with them those of `AnnouncedRunExpected`, hold of a run that ends, in which another thread announces a copy and its copy ends while the wave is at the row. At the last step the wave has passed
the row and has ended, and the phase has ended too. -/
def AnnouncedRunEndsExpected : Prop :=
  ∃ (program : Program) (run : Nat → Machine Unit 1) (phases : Nat → Phase) (asked : Nat → List Nat) (size : Nat), Machine.Trace program run ∧
    program 0 = some (waitAll, size) ∧ ((run 0).wave () 0).status = .running ∧ ((run 0).wave () 0).pc = 0 ∧ ((run 0).wave () 0).outstanding ≠ [] ∧
    (phases 0).Counts (asked 0) ∧
    (∀ k, (phases (k + 1) = phases k ∧ asked (k + 1) = asked k) ∨ (phases k).Planned (asked k) (phases (k + 1)) (asked (k + 1))) ∧
    (∃ k, asked k ≠ [] ∧ (phases k).pending = 0 ∧ ¬Passed program run () 0 0 k) ∧
    ∃ last, ∀ k, last ≤ k → run k = run last ∧ (run k).Finished ∧ Passed program run () 0 0 k ∧ (phases k).number = 1

/-- `cp.async.mbarrier.arrive.noinc` at a barrier that also counts bytes. `p` is the barrier of PTX and `q` is what the word stands for. `asked` are the copies that are
announced and not done, for each of which the word misses one arrival more. The wave starts with any operations outstanding, such as copies, and all of them are
complete in `before`. Each active lane arrives once, where PTX defines it. Without bytes `asked` is empty, and `q` is `p`. -/
def NoincArriveExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (dst : Option Nat) (limit addr place expected pc stop : Nat), PlacedAt program pc (arriveCode dst limit addr) stop →
    (start.wave g i).status = .running → (start.wave g i).pc = pc →
    let r := (start.wave g i).regs
    (∀ op ∈ (start.wave g i).outstanding, ∀ (q : Regs) views, (q.setAll (op.loaded views)).exec = q.exec ∧
      ∀ register ∈ [limit, addr], (q.setAll (op.loaded views)).vgpr register = q.vgpr register) →
    (∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr limit)[lane] = phaseLimit expected ∧ (r.vgpr addr)[lane].toNat = place) →
    Reaches program g i own start 3 stop fun m =>
      ∃ before after, Takes program start m before after ∧ (before.wave g i).outstanding.length = 1 ∧
        (∀ (p q : Phase) (asked : List Nat), Deferred p q asked → p.expected = expected → (∀ k < activeCount r, 0 < (p.arrivals k).pending) →
          ((before.lds g).read place).toNat = q.word →
            ((after.lds g).read place).toNat = (q.arrivals (activeCount r)).word ∧ Deferred (p.arrivals (activeCount r)) (q.arrivals (activeCount r)) asked ∧
              ∀ parity, (q.arrivals (activeCount r)).complete parity = (p.arrivals (activeCount r)).complete parity) ∧
        (∀ byte, byte < place ∨ place + 4 ≤ byte → after.lds g byte = before.lds g byte) ∧
        (∀ h, h ≠ g → after.lds h = before.lds h) ∧ after.global = before.global

end AMDGPU.Lowering.Rows
