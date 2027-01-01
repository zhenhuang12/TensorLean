import AMDGPU.Lowering.Instr.AmongSpec
import AMDGPU.Reconstruct.PipelineSpec

/-! Expected statements for executions of the machine whose waves synchronize by polled counters.

`PipelineSpec` is about a list of arrivals and waits for each wave. Here the waves run code. A certificate gives, for
each wave, a predicate `stage` that says how far the wave is in its list. It only has to look at the steps of one
wave at a time, with any contents of memory. The statement joins the waves. It covers every schedule and every order in
which operations complete.

The waves may be those of one workgroup, with counters in LDS, as for an mbarrier. They may also belong to several workgroups, with
counters in global memory, as for a cluster barrier. Other waves take any steps that leave the counters alone. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {ι : Type}

/-- The counters: words that count arrivals modulo `2 * expected`, as in `PhaseSpec`. A counter is in the LDS of
a workgroup, or in global memory if `home` is `none`. -/
structure Counters (Group : Type) where
  number : Nat
  home : Nat → Option Group
  place : Nat → Nat
  expected : Nat → Nat

namespace Counters

variable (C : Counters Group)

/-- The memory that holds the counter. -/
def memory (m : Machine Group waves) (o : Nat) : Memory :=
  match C.home o with
  | none => m.global
  | some g => m.lds g

def word (m : Machine Group waves) (o : Nat) : Nat := ((C.memory m o).read (C.place o)).toNat

/-- The parity of the phase that a wave finds in the word. -/
def seen (m : Machine Group waves) (o : Nat) : Nat := if C.expected o ≤ C.word m o then 1 else 0

def InRange (m : Machine Group waves) : Prop := ∀ o < C.number, C.word m o < 2 * C.expected o

/-- No plain store to a counter in global memory waits for its write-back, so every workgroup finds the same word. -/
def Clean (m : Machine Group waves) : Prop := ∀ o < C.number, C.home o = none → ∀ k < 4, m.Settled (C.place o + k)

end Counters

/-- The waves, the list of each, and where in its code it is. In `stage i k t w` wave `i` has done `k` actions and keeps the
parity `t` from its last arrival. `fuel` bounds the steps to its next action. -/
structure Stages (Group : Type) (waves : Nat) (ι : Type) where
  counters : Counters Group
  site : ι → Group × Fin waves
  prog : ι → List Act
  stage : ι → Nat → Nat → Wave → Prop
  fuel : ι → Wave → Nat

def Stages.model (S : Stages Group waves ι) : Model ι := ⟨S.prog, fun o _ => S.counters.expected o⟩

/-- Wave `i` in a state of the machine. -/
abbrev Stages.wave (S : Stages Group waves ι) (m : Machine Group waves) (i : ι) : Wave := m.wave (S.site i).1 (S.site i).2

/-- What the completion of an operation of wave `i` does, when `k` actions are done. -/
inductive Turn (S : Stages Group waves ι) (i : ι) (k t : Nat) (m m' : Machine Group waves) : Prop where
  /-- An operation on other memory. -/
  | other (same : ∀ o < S.counters.number, S.counters.word m' o = S.counters.word m o)
      (stage : S.stage i k t (S.wave m' i)) (less : S.fuel i (S.wave m' i) < S.fuel i (S.wave m i))
  | arrive (o amount : Nat) (known : o < S.counters.number) (act : S.model.act (i, k) = some (.arrive o amount))
      (value : S.counters.word m' o = (S.counters.word m o + amount) % (2 * S.counters.expected o))
      (same : ∀ o' < S.counters.number, o' ≠ o → S.counters.word m' o' = S.counters.word m o')
      (stage : S.stage i (k + 1) (S.counters.seen m o) (S.wave m' i))
  /-- A look at the counter. The wave goes on if the phase has ended, and else goes back to look again. -/
  | read (o p : Nat) (known : o < S.counters.number)
      (act : S.model.act (i, k) = some (.parity o p) ∨ S.model.act (i, k) = some (.round o) ∧ p = t)
      (same : ∀ o' < S.counters.number, S.counters.word m' o' = S.counters.word m o')
      (over : S.counters.seen m o ≠ p % 2 → S.stage i (k + 1) t (S.wave m' i))
      (again : S.counters.seen m o = p % 2 → S.stage i k t (S.wave m' i))

/-- What a certificate shows for each wave alone. -/
structure Obeys (program : Program) (start : Machine Group waves) (S : Stages Group waves ι) : Prop where
  apart : Function.Injective S.site
  expected : ∀ o < S.counters.number, 0 < S.counters.expected o
  zero : ∀ o < S.counters.number, S.counters.word start o = 0
  clean : S.counters.Clean start
  first : ∀ i, S.stage i 0 0 (S.wave start i)
  /-- An instruction does not take part in the synchronization before its operation completes. -/
  issue : ∀ i k t w w', S.stage i k t w → Machine.Issue program w w' → S.stage i k t w' ∧ S.fuel i w' < S.fuel i w
  complete : ∀ i k t m m' agent, start.Reachable program m → S.counters.InRange m → S.counters.Clean m → S.stage i k t (S.wave m i) →
    Machine.Agent.Acts program m m' agent → agent.Serves (S.site i).1 (S.site i).2 →
    Turn S i k t m m' ∧ S.counters.Clean m'
  /-- Operations of other waves leave the counters alone. `AloneExpected` gives this for LDS. -/
  alone : ∀ m m' agent, start.Reachable program m → Machine.Agent.Acts program m m' agent →
    (∀ i, ¬agent.Serves (S.site i).1 (S.site i).2) →
    (∀ o < S.counters.number, S.counters.word m' o = S.counters.word m o) ∧ (S.counters.Clean m → S.counters.Clean m')
  /-- The wave has ended after its last action, or it can take a step. No wave stops at `s_barrier`. -/
  awake : ∀ i k t w, S.stage i k t w → (w.status = .done ∧ w.outstanding = [] ∧ (S.prog i).length ≤ k) ∨
    w.status = .running ∧ (w.outstanding ≠ [] ∨ ∃ w', Machine.Issue program w w')

/-- Counters in the LDS of workgroups all of whose waves take part are left alone by all other waves. -/
def AloneExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) (program : Program) (C : Counters Group)
    (site : ι → Group × Fin waves), (∀ o < C.number, ∃ g, C.home o = some g ∧ ∀ j, ∃ i, site i = (g, j)) →
    ∀ (m m' : Machine Group waves) agent, Machine.Agent.Acts program m m' agent → (∀ i, ¬agent.Serves (site i).1 (site i).2) →
      (∀ o < C.number, C.word m' o = C.word m o) ∧ (C.Clean m → C.Clean m')

/-- An execution of the machine: an infinite one, or one that ends and stays in its last state. -/
structure Execution (program : Program) (start : Machine Group waves) (run : Nat → Machine Group waves) : Prop where
  start : run 0 = start
  step : Machine.Trace program run

variable [Fintype ι] [DecidableEq ι]

/-- Every execution of the machine is one of the model. At each step the waves are where the model says and each
counter holds the number of arrivals. No plan is needed for this. -/
def FollowsExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) [Fintype ι] [DecidableEq ι] (program : Program)
    (start : Machine Group waves) (S : Stages Group waves ι), Obeys program start S → ∀ run, Execution program start run →
    ∃ follow : Nat → State ι, S.model.Run follow ∧ ∀ n,
      (∀ i, S.stage i ((follow n).pos i) ((follow n).ticket i) (S.wave (run n) i)) ∧
      ∀ o < S.counters.number, S.counters.word (run n) o = S.model.count (follow n) o % (2 * S.counters.expected o)

/-- If the lists have a plan, a wave that is past a wait has the arrivals of that phase behind it, in every reachable state
of the machine. The stages say where the wave is. -/
def PassedExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) [Fintype ι] [DecidableEq ι] (program : Program)
    (start : Machine Group waves) (S : Stages Group waves ι) (P : Model.Plan ι), Obeys program start S → S.model.Scheduled P →
    ∀ m, start.Reachable program m → ∃ s : State ι, S.model.Reachable s ∧
      (∀ i, S.stage i (s.pos i) (s.ticket i) (S.wave m i)) ∧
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
def Apart (M : Model ι) (P : Model.Plan ι) (a b : Event ι) : Prop :=
  ∃ last, b.2 = last + 1 ∧ M.Before P a (b.1, last)

/-- Waves that take turns by polled counters do not race. `uses i k` lists the bytes that wave `i` may have
operations on after `k` actions. Where the uses of two waves clash, the plan has to put one wave past
its next action before the other gets there. Waves of two workgroups have different LDS. -/
def SeparateExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) [Fintype ι] [DecidableEq ι] (program : Program)
    (start : Machine Group waves) (S : Stages Group waves ι) (P : Model.Plan ι) (uses : ι → Nat → Space → Nat → Use → Prop),
    Obeys program start S → S.model.Scheduled P →
    let Shared (space : Space) (i j : ι) := space = .lds → (S.site i).1 = (S.site j).1
    (∀ i k t w, S.stage i k t w → ∀ op ∈ w.outstanding, ∀ space byte,
      (op.WritesAt space byte → uses i k space byte (.of op .write)) ∧ (op.ReadsAt space byte → uses i k space byte (.of op .read))) →
    (∀ i j k l space byte a b, i ≠ j → Shared space i j → uses i k space byte a → uses j l space byte b → a.Clashes b →
      Apart S.model P (i, k) (j, l) ∨ Apart S.model P (j, l) (i, k)) →
    ∀ m, start.Reachable program m → ∀ i j, i ≠ j → ∀ a ∈ (S.wave m i).outstanding, ∀ b ∈ (S.wave m j).outstanding,
      ∀ space byte, Shared space i j → ¬a.Conflicts b space byte

/-- If the lists have a plan, an execution that cannot go on has ended all these waves, and every fair one
comes to a state in which they have ended, and keeps it. Fairness is about the waves and the completion of memory
operations. It says nothing of the values that a loop reads. -/
def EndsExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) [Fintype ι] [DecidableEq ι] (program : Program)
    (start : Machine Group waves) (S : Stages Group waves ι) (P : Model.Plan ι), Obeys program start S → S.model.Scheduled P →
    (∀ m, start.Reachable program m → (∀ m', ¬m.Step program m') → ∀ i, (S.wave m i).status = .done) ∧
    ∀ run, Execution program start run → Machine.Fair program run →
      ∃ n, ∀ k, n ≤ k → ∀ i, (S.wave (run k) i).status = .done ∧ (S.wave (run k) i).outstanding = []

end AMDGPU.Pipeline
