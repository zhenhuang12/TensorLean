import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation

/-! Expected statements for waves that synchronize by counters which they poll.

The code that stands for an mbarrier, a numbered barrier or a cluster barrier is an atomic arrival and a loop that
reads the counter (`Lowering/Instr/PhaseSpec`, `NamedBarrierSpec`, `PollSpec`). A turn of the loop that finds the phase
open changes nothing. So a schedule may spin forever, and the statement is about schedules that are fair to every
wave.

The conditions are those under which `Reconstruct/DlfDrf/SyncModel` shows that a PTX kernel does not
deadlock. They number the phase that each action belongs to. A loop of the kernel contributes its actions once for each
turn, so the statements hold for every number of turns. -/

namespace AMDGPU.Pipeline

inductive Act where
  /-- `amount` arrivals at the counter `o`. -/
  | arrive (o amount : Nat)
  /-- Read `o` until a phase of the parity `p` has ended. -/
  | parity (o p : Nat)
  /-- Read `o` until the phase in which the wave last arrived has ended. -/
  | round (o : Nat)
  deriving DecidableEq, Repr

def Act.counter : Act → Nat
  | .arrive o _ | .parity o _ | .round o => o

/-- What each wave does, and how many arrivals each phase of a counter takes. -/
structure Model (ι : Type) where
  prog : ι → List Act
  need : Nat → Nat → Nat

/-- An action: the wave and its position in the list. -/
abbrev Event (ι : Type) := ι × Nat

/-- How far each wave is, and the parity that it keeps from its last arrival. -/
structure State (ι : Type) where
  pos : ι → Nat
  ticket : ι → Nat

def State.start (ι : Type) : State ι := ⟨fun _ => 0, fun _ => 0⟩

def State.Performed {ι : Type} (s : State ι) (e : Event ι) : Prop := e.2 < s.pos e.1

instance {ι : Type} (s : State ι) (e : Event ι) : Decidable (s.Performed e) := inferInstanceAs (Decidable (_ < _))

namespace Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : Model ι)

def act (e : Event ι) : Option Act := (M.prog e.1)[e.2]?

def Arrives (o : Nat) (e : Event ι) : Prop := ∃ amount, M.act e = some (.arrive o amount)

def Waits (o : Nat) (e : Event ι) : Prop := (∃ p, M.act e = some (.parity o p)) ∨ M.act e = some (.round o)

/-- The arrivals of an action at `o`. -/
def amount (o : Nat) (e : Event ι) : Nat :=
  match M.act e with
  | some (.arrive o' amount) => if o' = o then amount else 0
  | _ => 0

def events : Finset (Event ι) := Finset.univ.biUnion fun i => (Finset.range (M.prog i).length).image (Prod.mk i)

/-- The arrivals at `o` so far. -/
def count (s : State ι) (o : Nat) : Nat := ∑ e ∈ M.events with s.Performed e, M.amount o e

/-- The arrivals that the first `phases` phases of `o` take. -/
def total (o phases : Nat) : Nat := ∑ j ∈ Finset.range phases, M.need o j

/-- The number of phases of `o` that have ended. -/
def ended (s : State ι) (o : Nat) : Nat := Nat.findGreatest (fun phases => M.total o phases ≤ M.count s o) (M.count s o)

/-- Wave `i` can do its next action. A wait can go on when the parity of the phase differs. -/
def Enabled (i : ι) (s : State ι) : Prop :=
  match M.act (i, s.pos i) with
  | some (.arrive _ _) => True
  | some (.parity o p) => M.ended s o % 2 ≠ p % 2
  | some (.round o) => M.ended s o % 2 ≠ s.ticket i % 2
  | none => False

/-- Wave `i` does its next action. An arrival returns the parity of the phase that it belongs to. -/
def advance (i : ι) (s : State ι) : State ι where
  pos := Function.update s.pos i (s.pos i + 1)
  ticket := match M.act (i, s.pos i) with
    | some (.arrive o _) => Function.update s.ticket i (M.ended s o % 2)
    | _ => s.ticket

def StepBy (i : ι) (s s' : State ι) : Prop := M.Enabled i s ∧ s' = M.advance i s

def Finished (s : State ι) : Prop := ∀ i, (M.prog i).length ≤ s.pos i

inductive Reachable : State ι → Prop where
  | start : Reachable (.start ι)
  | step {s s'} (i : ι) : Reachable s → M.StepBy i s s' → Reachable s'

/-- An execution. In a step without an action a wave does something else, such as a turn of its loop. -/
structure Run (run : Nat → State ι) : Prop where
  start : run 0 = .start ι
  step : ∀ k, run (k + 1) = run k ∨ ∃ i, M.StepBy i (run k) (run (k + 1))

/-- A wave whose next action stays possible does it at some time. -/
def Fair (run : Nat → State ι) : Prop :=
  ∀ i k, (∀ n, k ≤ n → M.Enabled i (run n)) → ∃ n, k ≤ n ∧ M.StepBy i (run n) (run (n + 1))

/-! ### The numbering -/

/-- The phase of its counter that each action belongs to, and how many phases of a counter end. -/
structure Plan (ι : Type) where
  num : Event ι → Nat
  phases : Nat → Nat

variable (P : Plan ι)

/-- The order that every execution keeps: the program order of a wave, and arrivals before a wait for their phase. -/
inductive Edge : Event ι → Event ι → Prop where
  | next {i k} : k + 1 < (M.prog i).length → Edge (i, k) (i, k + 1)
  | phase {a b o} : M.Arrives o a → M.Waits o b → P.num a = P.num b → Edge a b

abbrev Before : Event ι → Event ι → Prop := Relation.TransGen (M.Edge P)

/-- The conditions `Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`, `NoCircularWait` and `WellNumberedHB` of the
PTX model. -/
structure Scheduled : Prop where
  need : ∀ o phase, 0 < M.need o phase
  arrives : ∀ o e, M.Arrives o e → 0 < M.amount o e ∧ P.num e ≤ P.phases o
  /-- The arrivals of a phase that ends are as many as it takes. -/
  exact : ∀ o, ∀ phase < P.phases o, ∑ e ∈ M.events with P.num e = phase, M.amount o e = M.need o phase
  rest : ∀ o, ∑ e ∈ M.events with P.num e = P.phases o, M.amount o e < M.need o (P.phases o)
  enough : ∀ o e, M.Waits o e → P.num e < P.phases o
  /-- An arrival comes after those of the phase before. -/
  early : ∀ o a b, M.Arrives o a → M.Arrives o b → P.num b = P.num a + 1 → M.Before P a b
  /-- The phase after the one that a wave waits for does not end before the wave has seen the end of its own. -/
  lapping : ∀ o w, M.Waits o w → P.num w + 1 < P.phases o →
    ∃ a, M.Arrives o a ∧ P.num a = P.num w + 1 ∧ M.Before P w a
  acyclic : ∃ rank : Event ι → Nat, ∀ a b, M.Edge P a b → rank a < rank b
  /-- The wave has seen the end of the phase before, itself or through waves that it has waited for. -/
  parity : ∀ i k o p, M.act (i, k) = some (.parity o p) → p % 2 = P.num (i, k) % 2 ∧
    (P.num (i, k) = 0 ∨ ∃ w, M.Waits o w ∧ P.num (i, k) ≤ P.num w + 1 ∧
      ∃ earlier < k, w = (i, earlier) ∨ M.Before P w (i, earlier))
  round : ∀ i k o, M.act (i, k) = some (.round o) →
    ∃ before, k = before + 1 ∧ M.Arrives o (i, before) ∧ P.num (i, before) = P.num (i, k)

/-- The condition of this name in the PTX model. A wave that waits for a parity has waited itself for the phase before. `Scheduled.parity` also
accepts a wait of another wave that comes before, as `WellNumberedHB` does. -/
def WellNumbered : Prop :=
  ∀ i k o p, M.act (i, k) = some (.parity o p) → p % 2 = P.num (i, k) % 2 ∧
    (P.num (i, k) = 0 ∨ ∃ earlier < k, ∃ p', M.act (i, earlier) = some (.parity o p') ∧ P.num (i, k) ≤ P.num (i, earlier) + 1)

end Model

/-- No sequence of actions is longer than the lists. So there is none without end, whether fair or not. With `FinishesExpected` it can go on until
all have finished. This is `SyncModel.Terminates`, where a wave that looks at a phase in vain takes no step. -/
def BoundedExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Model ι) (run : Nat → State ι) (n : Nat), run 0 = .start ι →
    (∀ k < n, ∃ i, M.StepBy i (run k) (run (k + 1))) → n ≤ ∑ i, (M.prog i).length

/-- In every reachable state a wait is over only when all arrivals of its phase have been made, although the wave
sees no more than a parity. An arrival counts for the phase that the plan gives it. The order of the plan is
the order of time. -/
def OrderedExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Model ι) (P : Model.Plan ι), M.Scheduled P → ∀ s, M.Reachable s →
    (∀ o w, M.Waits o w → s.Performed w → P.num w < M.ended s o) ∧
    (∀ o a, M.Arrives o a → s.Performed a → P.num a ≤ M.ended s o) ∧
    (∀ i o amount, M.act (i, s.pos i) = some (.arrive o amount) → M.ended s o = P.num (i, s.pos i)) ∧
    ∀ a b, M.Before P a b → s.Performed b → s.Performed a

/-- A wave that waits for a phase that has ended can go on, and stays able to until it does. -/
def StableExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Model ι) (P : Model.Plan ι), M.Scheduled P → ∀ s, M.Reachable s →
    ∀ i, M.Enabled i s → ∀ j s', j ≠ i → M.StepBy j s s' → M.Enabled i s'

/-- From every reachable state some wave can go on until all have finished, and every fair execution finishes. -/
def FinishesExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Model ι) (P : Model.Plan ι), M.Scheduled P →
    (∀ s, M.Reachable s → ¬M.Finished s → ∃ i, M.Enabled i s) ∧
    ∀ run, M.Run run → M.Fair run → ∃ n, ∀ k, n ≤ k → M.Finished (run k)

/-- The conditions depend on how many arrivals a phase takes only for counters that are in use. So a plan for the lists of one kernel
serves for another with the same lists. -/
def TransportExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Model ι) (P : Model.Plan ι) (need : Nat → Nat → Nat), M.Scheduled P →
    (∀ o phase, 0 < need o phase) → (∀ o phase, (∃ e, M.Arrives o e) ∨ phase < P.phases o → need o phase = M.need o phase) →
    Model.Scheduled ⟨M.prog, need⟩ P

/-- Two waves that wait for each other before they arrive have no plan, and no execution of them finishes. -/
def CircularExpected : Prop :=
  let M : Model (Fin 2) := ⟨![[.parity 0 0, .arrive 1 1], [.parity 1 0, .arrive 0 1]], fun _ _ => 1⟩
  (∀ P, ¬M.Scheduled P) ∧ ∀ s, M.Reachable s → s.pos = fun _ => 0

/-- Without the condition on lapping: the second phase ends before the slow wave looks at the counter, which then has
the parity that it had at the start. The wave waits forever, in every execution that goes on from there. -/
def LappingExpected : Prop :=
  let M : Model (Fin 2) := ⟨![[.arrive 0 1, .arrive 0 1], [.parity 0 0]], fun _ _ => 1⟩
  (∀ P, ¬M.Scheduled P) ∧ ∃ s, M.Reachable s ∧ ¬M.Finished s ∧ ∀ i, ¬M.Enabled i s

end AMDGPU.Pipeline
