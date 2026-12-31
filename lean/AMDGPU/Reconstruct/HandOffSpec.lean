import AMDGPU.Reconstruct.PipelineRunSpec

/-! Expected statements for data that waves pass to each other by polled counters.

In PTX a copy engine writes shared memory and then completes its transaction on an mbarrier (`CTAStep.asyncComplete`). A thread for
which `mbarrier.try_wait` has returned true reads the bytes. Here a wave does the copy, waits for its own
operations and arrives. The statements say that nobody else touches bytes that the plan gives to a wave, which is what the
rows of `Lowering/Instr` ask for with `own`, and that the reader finds what the writer left. -/

namespace AMDGPU.Pipeline

variable {Group : Type} [DecidableEq Group] {waves : Nat} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `uses i k` lists the bytes that wave `i` may have operations on after `k` actions, as in `SeparateExpected`. Waves
outside the pipeline do not write bytes that it uses. -/
structure Covers (program : Program) (start : Machine Group waves) (S : Stages Group waves ι)
    (uses : ι → Nat → Space → Nat → Use → Prop) : Prop where
  own : ∀ i k t w, S.stage i k t w → ∀ op ∈ w.outstanding, ∀ space byte,
    (op.WritesAt space byte → uses i k space byte (.of op .write)) ∧ (op.ReadsAt space byte → uses i k space byte (.of op .read))
  outside : ∀ m, start.Reachable program m → ∀ h j, (∀ i, S.site i ≠ (h, j)) → ∀ op ∈ (m.wave h j).outstanding,
    ∀ i k space byte use, uses i k space byte use → (space = .lds → h = (S.site i).1) → ¬op.WritesAt space byte

/-- Where the uses of two waves clash, the plan puts one of them past its next action before the other gets there. -/
def Planned (S : Stages Group waves ι) (P : Model.Plan ι) (uses : ι → Nat → Space → Nat → Use → Prop) : Prop :=
  ∀ i j k l space byte a b, i ≠ j → (space = .lds → (S.site i).1 = (S.site j).1) → uses i k space byte a →
    uses j l space byte b → a.Clashes b → Apart S.model P (i, k) (j, l) ∨ Apart S.model P (j, l) (i, k)

/-- While a wave is at a place where it reads or writes a byte, a step that leaves the wave as it is leaves the byte as it
is. This is the condition `same` of `Lowering.Rows.RunsFrom`. A byte of LDS that the wave has no write outstanding
for has only one value that a load can return. -/
def OwnedExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) [Fintype ι] [DecidableEq ι] (program : Program)
    (start : Machine Group waves) (S : Stages Group waves ι) (P : Model.Plan ι) (uses : ι → Nat → Space → Nat → Use → Prop),
    Obeys program start S → S.model.Scheduled P → Covers program start S uses → Planned S P uses →
    ∀ m, start.Reachable program m → ∃ s : State ι, S.model.Reachable s ∧
      (∀ i, S.stage i (s.pos i) (s.ticket i) (S.wave m i)) ∧
      ∀ i space byte, uses i (s.pos i) space byte .read ∨ uses i (s.pos i) space byte .write →
        (∀ m', m.Step program m' → S.wave m' i = S.wave m i →
          m'.memory (S.site i).1 space byte = m.memory (S.site i).1 space byte) ∧
        (space = .lds → (∀ op ∈ (S.wave m i).outstanding, ¬op.WritesAt .lds byte) → ∀ cache value,
          m.Visible (S.site i).1 cache .lds byte value ↔ value = m.lds (S.site i).1 byte)

/-- Wave `i` writes a byte before its action `k`, the arrival. Wave `j` reads it after `l` actions, the last of which is a wait.
Every other write of the byte comes before those of `i` or after the reads of `j`. Then from the step at which `i` has arrived to
the last at which `j` reads, the byte is what `i` left. In LDS it is all that a load of `j` can return. -/
def HandOffExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) [Fintype ι] [DecidableEq ι] (program : Program)
    (start : Machine Group waves) (S : Stages Group waves ι) (P : Model.Plan ι) (uses : ι → Nat → Space → Nat → Use → Prop),
    Obeys program start S → S.model.Scheduled P → Covers program start S uses →
    ∀ run, Execution program start run → ∃ follow : Nat → State ι, S.model.Run follow ∧
      (∀ n i, S.stage i ((follow n).pos i) ((follow n).ticket i) (S.wave (run n) i)) ∧
      ∀ i k j l space byte, (space = .lds → (S.site i).1 = (S.site j).1) → uses j l space byte .read →
        Apart S.model P (i, k) (j, l) →
        (∀ h q use, uses h q space byte use → use ≠ .read → (space = .lds → (S.site h).1 = (S.site j).1) →
          h = i ∧ q ≤ k ∨ Apart S.model P (h, q) (i, k) ∨ h = j ∧ l < q ∨ Apart S.model P (j, l) (h, q)) →
        -- The reader is past its wait only after the writer has arrived.
        (∀ n, l ≤ (follow n).pos j → k < (follow n).pos i) ∧
        ∀ n later, k < (follow n).pos i → n ≤ later → (follow later).pos j ≤ l →
          (run later).memory (S.site j).1 space byte = (run n).memory (S.site j).1 space byte ∧
          (space = .lds → ∀ cache value, (run later).Visible (S.site j).1 cache .lds byte value ↔
            value = (run n).lds (S.site j).1 byte)

end AMDGPU.Pipeline
