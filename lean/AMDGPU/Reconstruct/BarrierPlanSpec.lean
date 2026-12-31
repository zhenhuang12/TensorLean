import AMDGPU.Reconstruct.BarrierLoopSpec
import AMDGPU.Symbolic.Meaning.Grids

/-! Expected statement for a plan from a check of LDS accesses, when the number of operations depends on the inputs.
What a wave issues may depend on what it has read from LDS, and thus on stores of all waves in earlier intervals.
The plan is built interval by interval. -/

namespace AMDGPU.Timeline

open Symbolic

variable {Group : Type} {waves : Nat}

/-- What the waves issue, with the barrier interval of each operation, when LDS starts interval `t` with
`lds t`. -/
abbrev Issued (Group : Type) (waves : Nat) := Group → Fin waves → (Nat → Memory) → List (Nat × Pending)

/-- An operation depends on LDS only as it was up to the interval in which it is issued. -/
def Issued.Causal (issued : Issued Group waves) : Prop := ∀ g i (lds lds' : Nat → Memory) interval,
  (∀ t ≤ interval, lds t = lds' t) →
    (issued g i lds).filter (fun entry => entry.1 == interval) = (issued g i lds').filter fun entry => entry.1 == interval

/-- The accesses of one operation are in `uses`, for the interval in which it is issued. The lanes of a store give each
byte one value. -/
structure Matches (entry : Nat × Pending) (uses : List (Use waves)) : Prop where
  reads : ∀ read ∈ entry.2.reads, read.1 = .lds → ∃ use ∈ uses, use.writes = false ∧
    use.first ≤ entry.1 ∧ entry.1 ≤ use.last ∧ ∀ k < entry.2.size, use.bytes.testBit (read.2 + k) = true
  stores : ∀ store ∈ entry.2.stores .lds, ∃ use ∈ uses, use.writes = true ∧
    use.first ≤ entry.1 ∧ entry.1 ≤ use.last ∧ ∀ k < entry.2.size, use.bytes.testBit (store.1 + k) = true
  single : ∀ a ∈ entriesOf entry.2 .lds, ∀ b ∈ entriesOf entry.2 .lds, ∀ byte, At a byte → At b byte →
    byteOf a byte = byteOf b byte

/-- The list has the accesses of each wave, one operation after the other. -/
structure Issued.Listed (issued : Issued Group waves) (g : Group) (count : Nat) (uses : List (Use waves)) : Prop where
  within : ∀ i lds, ∀ entry ∈ issued g i lds, entry.1 < count
  operations : ∀ i lds, ∃ parts : List (List (Use waves)), List.Forall₂ Matches (issued g i lds) parts ∧
    parts.flatten = uses.filter (·.wave = i)

/-- What the waves store when LDS is `lds`. -/
def Issued.stores (issued : Issued Group waves) (lds : Group → Nat → Memory) : Stores Group waves where
  global w := (issued w.1 w.2 (lds w.1)).flatMap fun entry => entriesOf entry.2 .global
  lds g interval i := ((issued g i (lds g)).filter fun entry => entry.1 == interval).flatMap fun entry =>
    entriesOf entry.2 .lds

/-- If the check accepts the accesses, there is a contents of LDS for every interval such that the plan of the
stores issued with it has just that contents, no byte of LDS has two writers in an interval, and no load reads a
byte that is stored in the same interval. `StoredPlanExpected` then gives `OpValid` and `Covered` for LDS. -/
def PlanExpected : Prop := ∀ (Group : Type) (waves : Nat) (issued : Issued Group waves) (uses : Group → List (Use waves))
    (count : Group → Nat) (global : Memory) (lds : Group → Memory),
  issued.Causal → (∀ g, issued.Listed g (count g) (uses g)) → (∀ g, check (count g) (uses g) = true) →
    ∃ content : Group → Nat → Memory,
      let stores := issued.stores content
      (stores.plan global lds).ldsAt = content ∧ (∀ g interval, OneWriter (stores.lds g interval)) ∧
      ∀ g i, ∀ entry ∈ issued g i (content g), ∀ read ∈ entry.2.reads, read.1 = .lds →
        stores.Unwritten g entry.1 read.2 entry.2.size .lds

end AMDGPU.Timeline
