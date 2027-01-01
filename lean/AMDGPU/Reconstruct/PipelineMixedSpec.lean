import AMDGPU.Reconstruct.PipelineRunSpec

/-! Expected statements for waves that use `s_barrier` and polled counters in one program.

In `PipelineRunSpec` no wave stops at `s_barrier`. Here each workgroup has one more counter, which has no word in memory. A wave that reaches `s_barrier`
arrives at it and then waits for the phase to end, like `arrive` and `round` on a polled counter. The hardware opens the barrier when all
waves of the workgroup are there. So the lists and plans of `PipelineSpec` serve for both kinds together, as the PTX lists do for `bar.sync` and `mbarrier`. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {ι : Type}

/-- What a certificate shows for each wave alone. `gate g` is the counter of the barrier of workgroup `g`. Its number is beyond those in memory. -/
structure Mixes (program : Program) (start : Machine Group waves) (S : Stages Group waves ι) (gate : Group → Nat) : Prop where
  apart : Function.Injective S.site
  expected : ∀ o < S.counters.number, 0 < S.counters.expected o
  zero : ∀ o < S.counters.number, S.counters.word start o = 0
  clean : S.counters.Clean start
  first : ∀ i, S.stage i 0 0 (S.wave start i) ∧ (S.wave start i).status ≠ .barrier
  beyond : ∀ g, S.counters.number ≤ gate g
  distinct : Function.Injective gate
  /-- A phase of the barrier takes one arrival of each wave, and all waves of the workgroup are in the list. -/
  size : ∀ g, S.counters.expected (gate g) = waves
  whole : ∀ i j, ∃ i', S.site i' = ((S.site i).1, j)
  /-- A wave arrives at its own barrier and then waits. -/
  pair : ∀ i k g, S.model.Arrives (gate g) (i, k) → g = (S.site i).1 ∧ S.model.act (i, k) = some (.arrive (gate g) 1) ∧
    S.model.act (i, k + 1) = some (.round (gate g))
  /-- The waves of a workgroup have the same number of barriers. -/
  level : ∀ i j, (S.site i).1 = (S.site j).1 →
    (S.prog i).count (.arrive (gate (S.site i).1) 1) = (S.prog j).count (.arrive (gate (S.site i).1) 1)
  /-- An instruction takes part in the synchronization only if it is `s_barrier`. -/
  issue : ∀ i k t w w', S.stage i k t w → Machine.Issue program w w' →
    w'.status ≠ .barrier ∧ S.stage i k t w' ∧ S.fuel i w' < S.fuel i w ∨
    w'.status = .barrier ∧ S.model.act (i, k) = some (.arrive (gate (S.site i).1) 1) ∧ ∀ p, S.stage i (k + 1) p w'
  /-- After the barrier the wave goes on with its next instruction. -/
  release : ∀ i k t w, S.stage i k t w → w.status = .barrier → S.model.act (i, k) = some (.round (gate (S.site i).1)) ∧
    S.stage i (k + 1) t { w with status := .running }
  complete : ∀ i k t m m' agent, start.Reachable program m → S.counters.InRange m → S.counters.Clean m → S.stage i k t (S.wave m i) →
    Machine.Agent.Acts program m m' agent → agent.Serves (S.site i).1 (S.site i).2 →
    Turn S i k t m m' ∧ S.counters.Clean m'
  alone : ∀ m m' agent, start.Reachable program m → Machine.Agent.Acts program m m' agent →
    (∀ i, ¬agent.Serves (S.site i).1 (S.site i).2) →
    (∀ o < S.counters.number, S.counters.word m' o = S.counters.word m o) ∧ (S.counters.Clean m → S.counters.Clean m')
  awake : ∀ i k t w, S.stage i k t w → (w.status = .done ∧ w.outstanding = [] ∧ (S.prog i).length ≤ k) ∨
    w.status = .barrier ∨ w.status = .running ∧ (w.outstanding ≠ [] ∨ ∃ w', Machine.Issue program w w')

variable [Fintype ι] [DecidableEq ι]

/-- `PassedExpected` for such waves: a wave that is past a wait, of either kind, has the arrivals of that phase behind it. -/
def MixedPassedExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) [Fintype ι] [DecidableEq ι] (program : Program)
    (start : Machine Group waves) (S : Stages Group waves ι) (gate : Group → Nat) (P : Model.Plan ι), Mixes program start S gate → S.model.Scheduled P →
    ∀ m, start.Reachable program m → ∃ s : State ι, S.model.Reachable s ∧
      (∀ i, S.stage i (s.pos i) (s.ticket i) (S.wave m i)) ∧
      ∀ a b, S.model.Before P a b → s.Performed b → s.Performed a

/-- `SeparateExpected` for such waves. The order may come from barriers and from polled counters, and from both on one path. -/
def MixedSeparateExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) [Fintype ι] [DecidableEq ι] (program : Program)
    (start : Machine Group waves) (S : Stages Group waves ι) (gate : Group → Nat) (P : Model.Plan ι) (uses : ι → Nat → Space → Nat → Use → Prop),
    Mixes program start S gate → S.model.Scheduled P →
    let Shared (space : Space) (i j : ι) := space = .lds → (S.site i).1 = (S.site j).1
    (∀ i k t w, S.stage i k t w → ∀ op ∈ w.outstanding, ∀ space byte,
      (op.WritesAt space byte → uses i k space byte (.of op .write)) ∧ (op.ReadsAt space byte → uses i k space byte (.of op .read))) →
    (∀ i j k l space byte a b, i ≠ j → Shared space i j → uses i k space byte a → uses j l space byte b → a.Clashes b →
      Apart S.model P (i, k) (j, l) ∨ Apart S.model P (j, l) (i, k)) →
    ∀ m, start.Reachable program m → ∀ i j, i ≠ j → ∀ a ∈ (S.wave m i).outstanding, ∀ b ∈ (S.wave m j).outstanding,
      ∀ space byte, Shared space i j → ¬a.Conflicts b space byte

/-- `EndsExpected` for such waves: no wave is left at a barrier or in a loop that polls. -/
def MixedEndsExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) [Fintype ι] [DecidableEq ι] (program : Program)
    (start : Machine Group waves) (S : Stages Group waves ι) (gate : Group → Nat) (P : Model.Plan ι), Mixes program start S gate → S.model.Scheduled P →
    (∀ m, start.Reachable program m → (∀ m', ¬m.Step program m') → ∀ i, (S.wave m i).status = .done) ∧
    ∀ run, Execution program start run → Machine.Fair program run →
      ∃ n, ∀ k, n ≤ k → ∀ i, (S.wave (run k) i).status = .done ∧ (S.wave (run k) i).outstanding = []

/-- Waves that only poll are a special case, if the workgroups are whole. -/
def MixedPollsExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) [Fintype ι] [DecidableEq ι] (program : Program)
    (start : Machine Group waves) (S : Stages Group waves ι) (gate : Group → Nat), Obeys program start S → (∀ i j, ∃ i', S.site i' = ((S.site i).1, j)) →
    (∀ g, S.counters.number ≤ gate g ∧ S.counters.expected (gate g) = waves) → Function.Injective gate → (∀ i, ∀ a ∈ S.prog i, a.counter < S.counters.number) →
    Mixes program start S gate

end AMDGPU.Pipeline
