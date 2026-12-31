import AMDGPU.Lowering.Instr.AmongSpec
import AMDGPU.Reconstruct.PipelineSpec

/-! Expected statements for executions of the machine whose waves synchronize by polled counters in LDS.

`PipelineSpec` is about a list of arrivals and waits for each wave. Here the waves run code. A certificate gives, for
each wave, a predicate `stage` that says how far the wave is in its list. It only has to look at the steps of one
wave at a time, with any contents of memory. The statement joins the waves. It covers every schedule, every order in
which operations complete and other workgroups. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- The counters of a workgroup: words of LDS that count arrivals modulo `2 * expected`, as in `PhaseSpec`. -/
structure Counters where
  number : Nat
  place : Nat → Nat
  expected : Nat → Nat

namespace Counters

variable (C : Counters)

def word (m : Machine Group waves) (g : Group) (o : Nat) : Nat := ((m.lds g).read (C.place o)).toNat

/-- The parity of the phase that a wave finds in the word. -/
def seen (m : Machine Group waves) (g : Group) (o : Nat) : Nat := if C.expected o ≤ C.word m g o then 1 else 0

def InRange (m : Machine Group waves) (g : Group) : Prop := ∀ o < C.number, C.word m g o < 2 * C.expected o

end Counters

/-- The list of each wave, and where in its code it is. In `stage i k t w` wave `i` has done `k` actions and keeps the
parity `t` from its last arrival. `fuel` bounds the steps to its next action. -/
structure Stages (waves : Nat) where
  counters : Counters
  prog : Fin waves → List Act
  stage : Fin waves → Nat → Nat → Wave → Prop
  fuel : Fin waves → Wave → Nat

def Stages.model (S : Stages waves) : Model (Fin waves) := ⟨S.prog, fun o _ => S.counters.expected o⟩

/-- What the completion of an operation of wave `i` does, when `k` actions are done. -/
inductive Turn (S : Stages waves) (g : Group) (i : Fin waves) (k t : Nat) (m m' : Machine Group waves) : Prop where
  /-- An operation on other memory. -/
  | other (same : ∀ o < S.counters.number, S.counters.word m' g o = S.counters.word m g o)
      (stage : S.stage i k t (m'.wave g i)) (less : S.fuel i (m'.wave g i) < S.fuel i (m.wave g i))
  | arrive (o amount : Nat) (known : o < S.counters.number) (act : S.model.act (i, k) = some (.arrive o amount))
      (value : S.counters.word m' g o = (S.counters.word m g o + amount) % (2 * S.counters.expected o))
      (same : ∀ o' < S.counters.number, o' ≠ o → S.counters.word m' g o' = S.counters.word m g o')
      (stage : S.stage i (k + 1) (S.counters.seen m g o) (m'.wave g i))
  /-- A look at the counter. The wave goes on if the phase has ended, and else goes back to look again. -/
  | read (o p : Nat) (known : o < S.counters.number)
      (act : S.model.act (i, k) = some (.parity o p) ∨ S.model.act (i, k) = some (.round o) ∧ p = t)
      (same : ∀ o' < S.counters.number, S.counters.word m' g o' = S.counters.word m g o')
      (over : S.counters.seen m g o ≠ p % 2 → S.stage i (k + 1) t (m'.wave g i))
      (again : S.counters.seen m g o = p % 2 → S.stage i k t (m'.wave g i))

/-- What a certificate shows for each wave alone. -/
structure Obeys (program : Program) (g : Group) (start : Machine Group waves) (S : Stages waves) : Prop where
  expected : ∀ o < S.counters.number, 0 < S.counters.expected o
  zero : ∀ o < S.counters.number, S.counters.word start g o = 0
  first : ∀ i, S.stage i 0 0 (start.wave g i)
  /-- An instruction does not take part in the synchronization before its operation completes. -/
  issue : ∀ i k t w w', S.stage i k t w → Machine.Issue program w w' → S.stage i k t w' ∧ S.fuel i w' < S.fuel i w
  complete : ∀ i k t m m' agent, start.Reachable program m → S.counters.InRange m g → S.stage i k t (m.wave g i) →
    Machine.Agent.Acts program m m' agent → agent.Serves g i → Turn S g i k t m m'
  /-- The wave has ended after its last action, or it can take a step. No wave stops at `s_barrier`. -/
  awake : ∀ i k t w, S.stage i k t w → (w.status = .done ∧ w.outstanding = [] ∧ (S.prog i).length ≤ k) ∨
    w.status = .running ∧ (w.outstanding ≠ [] ∨ ∃ w', Machine.Issue program w w')

/-- An execution of the machine. -/
structure Execution (program : Program) (start : Machine Group waves) (run : Nat → Machine Group waves) : Prop where
  start : run 0 = start
  step : ∀ k, (run k).Step program (run (k + 1))

/-- Every execution of the machine is one of the model. At each step the waves are where the model says and each
counter holds the number of arrivals. No plan is needed for this. -/
def FollowsExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (g : Group) (start : Machine Group waves)
    (S : Stages waves), Obeys program g start S → ∀ run, Execution program start run →
    ∃ follow : Nat → State (Fin waves), S.model.Run follow ∧ ∀ n,
      (∀ i, S.stage i ((follow n).pos i) ((follow n).ticket i) ((run n).wave g i)) ∧
      ∀ o < S.counters.number, S.counters.word (run n) g o = S.model.count (follow n) o % (2 * S.counters.expected o)

/-- If the lists have a plan, a wave that is past a wait has the arrivals of that phase behind it, in every reachable state
of the machine. The stages say where the wave is. -/
def PassedExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (g : Group) (start : Machine Group waves)
    (S : Stages waves) (P : Model.Plan (Fin waves)), Obeys program g start S → S.model.Scheduled P →
    ∀ m, start.Reachable program m → ∃ s : State (Fin waves), S.model.Reachable s ∧
      (∀ i, S.stage i (s.pos i) (s.ticket i) (m.wave g i)) ∧
      ∀ a b, S.model.Before P a b → s.Performed b → s.Performed a

/-- How an operation uses a byte. -/
inductive Use where
  | read | write | atomic
  deriving DecidableEq, Repr

def Use.of (op : Pending) (plain : Use) : Use := if op.isAtomic then .atomic else plain

/-- One of the uses changes the byte, and not both are atomic. -/
def Use.Clashes (a b : Use) : Prop := a ≠ .read ∧ ¬(a = .atomic ∧ b = .atomic)

/-- Wave `a.1` does its action `a.2` before the last action that `b.1` has done when it is at `b.2`. So the two waves are
never at these places at one time. -/
def Apart (M : Model (Fin waves)) (P : Model.Plan (Fin waves)) (a b : Event (Fin waves)) : Prop :=
  ∃ last, b.2 = last + 1 ∧ M.Before P a (b.1, last)

/-- Waves that take turns by polled counters do not race on LDS. `uses i k` lists the bytes that wave `i` may have
operations on after `k` actions. Where the uses of two waves clash, the plan has to put one wave past
its next action before the other gets there. -/
def SeparateExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (g : Group) (start : Machine Group waves)
    (S : Stages waves) (P : Model.Plan (Fin waves)) (uses : Fin waves → Nat → Nat → Use → Prop),
    Obeys program g start S → S.model.Scheduled P →
    (∀ i k t w, S.stage i k t w → ∀ op ∈ w.outstanding, ∀ byte,
      (op.WritesAt .lds byte → uses i k byte (.of op .write)) ∧ (op.ReadsAt .lds byte → uses i k byte (.of op .read))) →
    (∀ i j k l byte a b, i ≠ j → uses i k byte a → uses j l byte b → a.Clashes b →
      Apart S.model P (i, k) (j, l) ∨ Apart S.model P (j, l) (i, k)) →
    ∀ m, start.Reachable program m → ∀ i j, i ≠ j → ∀ a ∈ (m.wave g i).outstanding, ∀ b ∈ (m.wave g j).outstanding,
      ∀ byte, ¬a.Conflicts b .lds byte

/-- If the lists have a plan, an execution that cannot go on has ended all waves of the workgroup, and every fair one
comes to a state in which they have ended, and keeps it. Fairness is about the waves and the completion of memory
operations. It says nothing of the values that a loop reads. -/
def EndsExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (g : Group) (start : Machine Group waves)
    (S : Stages waves) (P : Model.Plan (Fin waves)), Obeys program g start S → S.model.Scheduled P →
    (∀ m, start.Reachable program m → (∀ m', ¬m.Step program m') → ∀ i, (m.wave g i).status = .done) ∧
    ∀ run, Execution program start run → Machine.Fair program run →
      ∃ n, ∀ k, n ≤ k → ∀ i, ((run k).wave g i).status = .done ∧ ((run k).wave g i).outstanding = []

end AMDGPU.Pipeline
