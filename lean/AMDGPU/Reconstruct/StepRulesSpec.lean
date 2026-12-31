import AMDGPU.Lowering.Instr.ArriveRowSpec
import AMDGPU.Reconstruct.PipelineRunSpec

/-! Expected statements that relate the steps of the machine to the rules of `CTAStep`, for waves that arrive at and wait for
polled counters.

The counter `o` stands for an `MBar`, a numbered barrier or a round of another barrier (`PhaseSpec`, `NamedBarrierSpec`). Its
state is a `Phase`, with the number of phases that have ended and the arrivals that the current one still needs. The rules
are `CTAStep.thread` for an arrival and for the end of a wait, and `CTAStep.barFire`, which the last arrival includes here.
`CTAStuck` asks for a state from which nothing goes on. A wave that polls always has a step, so the statement is about
the actions. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- The state of counter `o` after the actions that the waves have done. -/
def Stages.phase (S : Stages waves) (s : State (Fin waves)) (o : Nat) : Phase :=
  (Phase.init (S.counters.expected o)).arrivals (S.model.count s o)

/-- What the next action of a wave does to the counters, as a rule of PTX. -/
inductive Rule (S : Stages waves) (i : Fin waves) (s s' : State (Fin waves)) : Prop
  /-- `mbarrier.arrive`, `barrier.arrive` or the first half of `barrier.sync`. The phase ends with its last arrival. The wave
  keeps the parity of the phase that it has arrived in. -/
  | arrive (o amount : Nat) (act : S.model.act (i, s.pos i) = some (.arrive o amount))
      (phase : S.phase s' o = (S.phase s o).arrivals amount) (others : ∀ o' ≠ o, S.phase s' o' = S.phase s o')
      (ticket : s'.ticket i = (S.phase s o).number % 2)
  /-- `mbarrier.try_wait.parity` returns true. -/
  | wait (o p : Nat) (act : S.model.act (i, s.pos i) = some (.parity o p)) (complete : (S.phase s o).complete p = true)
      (phases : ∀ o, S.phase s' o = S.phase s o)
  /-- The second half of `barrier.sync`. -/
  | sync (o : Nat) (act : S.model.act (i, s.pos i) = some (.round o)) (complete : (S.phase s o).complete (s.ticket i) = true)
      (phases : ∀ o, S.phase s' o = S.phase s o)

/-- Every execution of the machine is a sequence of these rules, with other steps in between that change neither the counters
nor what the waves have done. The word of a counter is that of its phase at any time. No plan of the program is needed. -/
def StepRulesExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (g : Group) (start : Machine Group waves)
    (S : Stages waves), Obeys program g start S → (∀ o < S.counters.number, S.counters.expected o ≤ 2 ^ 20 - 1) →
    (∀ i, ∀ a ∈ S.prog i, a.counter < S.counters.number) →
    ∀ run, Execution program start run → ∃ follow : Nat → State (Fin waves), follow 0 = .start (Fin waves) ∧
      (∀ n i, S.stage i ((follow n).pos i) ((follow n).ticket i) ((run n).wave g i)) ∧
      (∀ n, ∀ o < S.counters.number, (S.phase (follow n) o).Valid ∧ S.counters.word (run n) g o = (S.phase (follow n) o).word) ∧
      (∀ n, (∃ i, (follow (n + 1)).pos = Function.update (follow n).pos i ((follow n).pos i + 1) ∧
          Rule S i (follow n) (follow (n + 1))) ∨ follow (n + 1) = follow n) ∧
      -- A deadlock lasts, and the waves in it never end.
      (∀ n, (∀ i, ¬S.model.Enabled i (follow n)) → ∀ k, n ≤ k → follow k = follow n ∧
        ∀ i, (follow n).pos i < (S.prog i).length → ((run k).wave g i).status = .running) ∧
      -- A fair execution ends all waves or comes to a deadlock.
      (Machine.Fair program run → ∃ n, (∀ k, n ≤ k → ∀ i, ((run k).wave g i).status = .done) ∨
        (∀ i, ¬S.model.Enabled i (follow n)) ∧ ∃ i, (follow n).pos i < (S.prog i).length)

/-- When a wave can go on: always for an arrival, and for a wait when PTX says that the phase is complete. -/
def EnabledExpected : Prop :=
  ∀ (waves : Nat) (S : Stages waves) (s : State (Fin waves)) (i : Fin waves) (o : Nat),
    0 < S.counters.expected o → S.counters.expected o ≤ 2 ^ 20 - 1 →
    (∀ amount, S.model.act (i, s.pos i) = some (.arrive o amount) → S.model.Enabled i s) ∧
    (∀ p, S.model.act (i, s.pos i) = some (.parity o p) → (S.model.Enabled i s ↔ (S.phase s o).complete p = true)) ∧
    (S.model.act (i, s.pos i) = some (.round o) → (S.model.Enabled i s ↔ (S.phase s o).complete (s.ticket i) = true)) ∧
    (S.phase s o).number = S.model.ended s o ∧ (S.phase s o).pending = S.counters.expected o - S.model.count s o % S.counters.expected o

end AMDGPU.Pipeline
