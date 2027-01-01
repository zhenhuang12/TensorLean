import AMDGPU.Semantics.MachineCoherenceSpec
import AMDGPU.Semantics.MachineSpec
import Mathlib.Data.Countable.Defs

/-!
What one byte of global memory is for all workgroups, and what the dispatch leaves there. `MachineCoherenceSpec` has the steps one by
one. Here they are put together for a byte with one writer, with the release and the acquire that a reader in another workgroup needs.
-/

namespace AMDGPU.Machine

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- As long as the other workgroups have no operation that writes the byte, the last value of workgroup `g` is the only one that the
dispatch may leave, with or without a write-back. At a launch every byte is private to every workgroup (`settled_of_stale`). -/
def OneGroupExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (start m : Machine Group waves) (g : Group) (byte : Nat),
    start.Private g byte → Reachable program start m →
    (∀ seen, Reachable program start seen → Reachable program seen m → ∀ h i, h ≠ g → ∀ op ∈ (seen.wave h i).outstanding,
      ¬op.WritesAt .global byte) →
    m.Private g byte ∧ ∀ memory, m.Leaves memory → memory byte = m.global byte

/-- Workgroup `g` has written the byte back in `m₁`: one of its waves completes a write-back that was issued after the last store of the
byte. Nobody else has a store of it that is not written back. -/
structure Released (program : Program) (m m₁ : Machine Group waves) (g : Group) (byte : Nat) : Prop where
  launched : ∃ start, start.Launched ∧ Reachable program start m
  mine : m.Private g byte
  back : ∃ (j : Fin waves) (before : Machine Group waves), .cacheControl .writeBack ∉ (m.wave g j).outstanding ∧
    Undisturbed program byte m before ∧ ∃ after, before.Finishes after g j (.cacheControl .writeBack) ∧ Undisturbed program byte after m₁

/-- Workgroup `h` has dropped old values of the byte in `m₁`: one of its waves completes an invalidation that was issued after `m`, in
which every workgroup found the byte behind the L1 caches. -/
structure Acquired (program : Program) (m m₁ : Machine Group waves) (h : Group) (byte : Nat) : Prop where
  launched : ∃ start, start.Launched ∧ Reachable program start m
  drop : ∃ (j : Fin waves) (before : Machine Group waves), .cacheControl .invalidate ∉ (m.wave h j).outstanding ∧
    Undisturbed program byte m before ∧ ∃ after, before.Finishes after h j (.cacheControl .invalidate) ∧ Undisturbed program byte after m₁

/-- After the release every atomic operation finds the byte, and only it is left after the dispatch. After the acquire the loads of the
workgroup return it too, or the value of a store that is outstanding. -/
def ReleaseAcquireExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (m m₁ : Machine Group waves) (g : Group) (byte : Nat),
    Released program m m₁ g byte →
    m₁.Settled byte ∧ m₁.global byte = m.global byte ∧ (∀ memory, m₁.Leaves memory → memory byte = m.global byte) ∧
    (∀ h op result, m₁.Allows h op result → m₁.found h op result .global byte = m.global byte) ∧
    ∀ m₂ h, Acquired program m₁ m₂ h byte → ∀ value, m₂.Visible h .vector .global byte value →
      value = m.global byte ∨ ∃ g i, ∃ op ∈ (m₂.wave g i).outstanding, op.Early .global byte value

/-- One word between two workgroups, with the samples of `MachineCoherenceSpec`. Workgroup 0 has stored 1 over 0 and written it back. A load
of workgroup 1 may still return 0. After its invalidation it returns 1. The dispatch leaves 1 even without the write-back. -/
def SampleSharedExpected : Prop :=
  let released := sampleControl 0 .writeBack
  let acquired := after released 1 (.cacheControl .invalidate)
  (∀ value, released.Visible 1 .vector .global 0 value ↔ value = 0 ∨ value = 1) ∧
  (∀ value, acquired.Visible 1 .vector .global 0 value ↔ value = 1) ∧
  ∀ memory, sampleStored.Leaves memory ∨ acquired.Leaves memory → memory 0 = 1

/-- A fair execution exists from every state. It goes on forever, or it stops where no agent can step. So statements about all fair
executions of a program speak of at least one. -/
def FairRunExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Countable Group] (waves : Nat) (program : Program) (start : Machine Group waves),
    ∃ run : Nat → Machine Group waves, run 0 = start ∧ (∀ k, run (k + 1) = run k ∨ (run k).Step program (run (k + 1))) ∧ Fair program run

end AMDGPU.Machine
