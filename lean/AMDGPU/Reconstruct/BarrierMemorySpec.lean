import AMDGPU.Reconstruct.NumberedRunSpec
import AMDGPU.Semantics.MachineSpec

/-! Expected statements for the bytes that a warp hands to the other warps of its workgroup at a barrier without a thread count.

`barrier.sync` of PTX orders the memory of the threads that take part: what a warp has stored before it arrives, the others read once the round has ended. The
code of the arrival begins with no operation of the wave outstanding, so behind `s_waitcnt`. So the stores are complete, in LDS and in global memory,
before the round ends. All waves of a workgroup load through the same L1 cache, which drops a byte when a store of the workgroup to it completes. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- The wave `i` of `g` writes the byte, if at all, with the operations that it has at step `k` or issues until step `from'`, and nobody else writes it from
step `k` to step `later`. In global memory one of them is a store that is outstanding at step `k`, all of them are stores, and no other workgroup has written the
byte before without a write-back. -/
structure OneWriter (run : Nat → Machine Group waves) (g : Group) (i : Fin waves) (space : Space) (byte k from' later : Nat) : Prop where
  others : ∀ n, k ≤ n → n ≤ later → ∀ h j, (space = .lds → h = g) → (h, j) ≠ (g, i) ∨ from' ≤ n → ∀ op ∈ ((run n).wave h j).outstanding,
    ¬op.WritesAt space byte
  global : space = .global → (run k).Private g byte ∧ (∃ op ∈ ((run k).wave g i).outstanding, op.StoresAt .global byte) ∧
    ∀ n, k ≤ n → n < from' → ∀ op ∈ ((run n).wave g i).outstanding, op.WritesAt .global byte → op.StoresAt .global byte

/-- Every load of the workgroup returns what the wave has left. -/
def FindsIt (run : Nat → Machine Group waves) (g : Group) (space : Space) (byte from' later : Nat) : Prop :=
  (run later).memory g space byte = (run from').memory g space byte ∧
    ∀ value, (run later).Visible g .vector space byte value ↔ value = (run from').memory g space byte

/-- From a step at which nothing of the wave is outstanding. This holds for every kind of barrier. -/
def FoundLaterExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (g : Group) (i : Fin waves) (space : Space) (byte k from' later : Nat),
    Machine.Trace program run → k ≤ from' → from' ≤ later → ((run from').wave g i).outstanding = [] → OneWriter run g i space byte k from' later →
      FindsIt run g space byte from' later

/-- The premises hold of a store to global memory that changes the byte: one that is outstanding at step 0 and completes before step 1. -/
def OneWriterExpected : Prop :=
  ∃ (program : Program) (run : Nat → Machine Unit 1), Machine.Trace program run ∧ ((run 1).wave () 0).outstanding = [] ∧
    (∀ later, 1 ≤ later → OneWriter run () 0 .global 0 0 1 later) ∧ (run 1).global 0 ≠ (run 0).global 0

/-- If a round has ended between step `t` and step `n`, then before step `n` each warp has come to the code of its arrival in that round, or to the code for
its end. At that step `from'` all of its operations are complete. From step `n` on all loads of the workgroup find what it has written before. By
`BarrierRun.sync` a warp that is past its `barrier.sync` is at such a step `n`, with the step of its own arrival as `t`. -/
def BarrierHandOffExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (g : Group) (base warps : Nat) (site : Nat → Fin waves) (rounds : Nat → WarpRound),
    NumberedRun program run g base warps site → BarrierRun program run g base warps site rounds →
    ∀ t n, (rounds t).number < (rounds n).number → ∀ writer < warps, ∃ from' s, from' ≤ s ∧ s < n ∧ ((run from').wave g (site writer)).outstanding = [] ∧
      ((InCode program run g (site writer) base (·.arrive warps writer) from' s ∧ (rounds s).number = (rounds t).number ∧
          rounds (s + 1) = (rounds s).arrive warps writer) ∨
        InCode program run g (site writer) base (·.leave writer) from' s ∧ rounds (s + 1) = (rounds s).exit warps writer) ∧
      ∀ space byte k later, k ≤ from' → n ≤ later → OneWriter run g (site writer) space byte k from' later → FindsIt run g space byte from' later

end AMDGPU.Lowering.Rows
