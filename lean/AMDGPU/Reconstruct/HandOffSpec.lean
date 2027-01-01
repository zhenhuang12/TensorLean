import AMDGPU.Reconstruct.PipelineRunSpec
import AMDGPU.Semantics.MachineSpec
import AMDGPU.Semantics.SharingSpec

/-! Expected statements for data that waves pass to each other by polled counters.

In PTX a copy engine writes shared memory and then completes its transaction on an mbarrier (`CTAStep.asyncComplete`). A thread for
which `mbarrier.try_wait` has returned true reads the bytes. Here a wave does the copy, waits for its own
operations and arrives. The statements say that nobody else touches bytes that the plan gives to a wave, which is what the
rows of `Lowering/Instr` ask for with `own`, and that the reader finds what the writer left.

A copy to the shared memory of another CTA (`AsyncOp.smemCopy`) goes through global memory here. The reader's vector cache may keep old
bytes, so it reads with an atomic operation that adds 0, as the loop of `PollSpec` does. The writer's L2 cache has to write its stores
back before the arrival (`Machine.WriteBackExpected`), after which every workgroup finds them (`Machine.Settled`). A reader that uses
loads also needs an invalidation after its wait (`CrossGroupExpected`). -/

namespace AMDGPU.Pipeline

variable {Group : Type} [DecidableEq Group] {waves : Nat} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A byte of global memory that wave `i` hands to wave `j` in an execution. `i` has done `first n` actions at step `n` and arrives with
action `k`. `j` has done `second n`, and reads after `l` of them.
* At step `s` no store of `i` to the byte is outstanding until the arrival, and no other workgroup has one that is not written back.
* A write-back of `i` that was issued after `s` completes in step `b`, before the arrival.

Then every workgroup finds the byte from there to the last read of `j`. After an invalidation of `j` that was issued at step `a` or later,
when `j` was past its wait, and completes in step `c`, its loads return only this value. -/
def Handing (run : Nat → Machine Group waves) (i j : Group × Fin waves) (first second : Nat → Nat) (k l byte : Nat) : Prop :=
  ∀ s b, first s = k → (run s).Private i.1 byte →
    (∀ n, s ≤ n → first n = k → ∀ op ∈ ((run n).wave i.1 i.2).outstanding, ¬op.WritesAt .global byte) →
    .cacheControl .writeBack ∉ ((run s).wave i.1 i.2).outstanding → s ≤ b → first (b + 1) = k →
    (run b).Finishes (run (b + 1)) i.1 i.2 (.cacheControl .writeBack) →
    ∀ later, b < later → second later ≤ l →
      (run later).Settled byte ∧ (run later).global byte = (run s).global byte ∧
      ∀ a c, l ≤ second a → .cacheControl .invalidate ∉ ((run a).wave j.1 j.2).outstanding → a ≤ c → c < later →
        (run c).Finishes (run (c + 1)) j.1 j.2 (.cacheControl .invalidate) →
        ∀ value, (run later).Visible j.1 .vector .global byte value ↔ value = (run s).global byte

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

/-- An atomic operation that never changes the byte, such as one that adds 0. In global memory it works on the value of the machine where
every workgroup finds that one. -/
def Leaves (Group : Type) [DecidableEq Group] (waves : Nat) (op : Pending) (space : Space) (byte : Nat) : Prop :=
  (space = .global → ¬op.StoresAt .global byte) ∧
  ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion), m.Allows g op result →
    (space = .global → m.Settled byte) → (m.complete g i op rest result).memory g space byte = m.memory g space byte

/-- The same for readers that use such atomic operations, of which several waves may have some outstanding at one time. The bytes may be in
global memory and the waves in different workgroups. There the writer has written the byte back before it has arrived, and every
workgroup finds it from then on. -/
def RemoteExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) [Fintype ι] [DecidableEq ι] (program : Program)
    (start : Machine Group waves) (S : Stages Group waves ι) (P : Model.Plan ι) (uses : ι → Nat → Space → Nat → Use → Prop),
    Obeys program start S → S.model.Scheduled P → Covers program start S uses →
    ∀ run, Execution program start run → ∃ follow : Nat → State ι, S.model.Run follow ∧
      (∀ n i, S.stage i ((follow n).pos i) ((follow n).ticket i) (S.wave (run n) i)) ∧
      ∀ i k j l space byte use, (space = .lds → (S.site i).1 = (S.site j).1) → uses j l space byte use →
        Apart S.model P (i, k) (j, l) →
        (∀ h q use, uses h q space byte use → use ≠ .read → (space = .lds → (S.site h).1 = (S.site j).1) →
          h = i ∧ q ≤ k ∨ Apart S.model P (h, q) (i, k) ∨ h = j ∧ l < q ∨ Apart S.model P (j, l) (h, q) ∨
            ∀ t w, S.stage h q t w → ∀ op ∈ w.outstanding, op.WritesAt space byte → Leaves Group waves op space byte) →
        (∀ n, l ≤ (follow n).pos j → k < (follow n).pos i) ∧
        ∀ n later, k < (follow n).pos i → n ≤ later → (follow later).pos j ≤ l → (space = .global → (run n).Settled byte) →
          (run later).memory (S.site j).1 space byte = (run n).memory (S.site j).1 space byte ∧
          (space = .global → (run later).Settled byte)

/-- The same for bytes of global memory that wave `i` writes with plain stores and that wave `j`, in any workgroup, reads with loads.
Before its arrival `i` waits for its stores, writes them back and waits for that. After its wait `j` invalidates the L1 cache of its
workgroup. Then a load of `j` returns what `i` left, and nothing else. -/
def CrossGroupExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) [Fintype ι] [DecidableEq ι] (program : Program)
    (start : Machine Group waves) (S : Stages Group waves ι) (P : Model.Plan ι) (uses : ι → Nat → Space → Nat → Use → Prop),
    start.Launched → Obeys program start S → S.model.Scheduled P → Covers program start S uses →
    ∀ run, Execution program start run → ∃ follow : Nat → State ι, S.model.Run follow ∧
      (∀ n i, S.stage i ((follow n).pos i) ((follow n).ticket i) (S.wave (run n) i)) ∧
      ∀ i k j l byte, uses j l .global byte .read → Apart S.model P (i, k) (j, l) →
        (∀ h q use, uses h q .global byte use → use ≠ .read →
          h = i ∧ q ≤ k ∨ Apart S.model P (h, q) (i, k) ∨ h = j ∧ l < q ∨ Apart S.model P (j, l) (h, q)) →
        Handing run (S.site i) (S.site j) (fun n => (follow n).pos i) (fun n => (follow n).pos j) k l byte

/-- Adding 0 leaves all of memory, and each active lane gets the word that is in memory when the operation completes, whatever the L1 caches of the
workgroup hold. In global memory that needs a word whose stores by other workgroups are written back. -/
def AddZeroExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (r : Regs) (address : Address) (location : Location) (queue : Queue)
    (dst blank next : Nat), r.locate address = some location → location.queue = some queue →
    (∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr blank)[lane] = 0) →
    ∃ op, (Instr.atomic .add (some dst) address blank 0).effect r next = .memory queue op ∧
      (∀ space byte, Leaves Group waves op space byte) ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion), m.Allows g op result →
        ∀ (lane : Fin 64) place, r.exec[lane] = true → (location.address 0)[lane] = some place →
          (location.space = .global → ∀ k < 4, m.Current g (place + k)) →
          (((m.complete g i op rest result).wave g i).regs.vgpr dst)[lane] = (m.memory g location.space).read place

end AMDGPU.Pipeline
