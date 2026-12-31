import AMDGPU.Reconstruct.Plan

/-! Expected statement for a check of all LDS accesses of a workgroup over its barrier intervals. An
access counts in every interval from its issue to the wait that covers it, so the check also decides the
conditions of `Plan.Next.carry` and `Plan.NextWith.carry`. A pipeline that fills one buffer while it reads
another passes. One that waits for too little does not. -/

namespace AMDGPU.Timeline

/-- The bytes of one access. It is outstanding from interval `first` to interval `last`. -/
structure Use (waves : Nat) where
  wave : Fin waves
  first : Nat
  last : Nat
  writes : Bool
  /-- Bit `n` stands for byte `n`. -/
  bytes : Nat
  /-- What a write leaves. The check does not look at it. -/
  value : Nat → BitVec 8 := fun _ => 0

variable {waves : Nat}

def Use.live (use : Use waves) (interval : Nat) : Bool :=
  Nat.ble use.first interval && Nat.ble interval use.last

/-- Accesses of one interval, given the bytes that earlier ones wrote and read. -/
def scan : List (Use waves) → (written read : Nat) → Bool
  | [], _, _ => true
  | use :: rest, written, read =>
    (written &&& use.bytes).beq 0 && match use.writes with
      | true => (read &&& use.bytes).beq 0 && scan rest (written ||| use.bytes) read
      | false => scan rest written (read ||| use.bytes)

/-- No two accesses that are outstanding in one interval share a byte that one of them writes. -/
def check (intervals : Nat) (uses : List (Use waves)) : Bool :=
  (List.range intervals).all fun interval => scan (uses.filter (·.live interval)) 0 0

/-- What the check decides, in both directions. It accepts exactly the lists in which no two entries of a common
interval have a common byte that one of them writes. -/
def DecisionExpected : Prop := ∀ (waves intervals : Nat) (uses : List (Use waves)),
  check intervals uses = true ↔
    ∀ (m n : Nat) (a b : Use waves), m < n → uses[m]? = some a → uses[n]? = some b →
      ∀ interval < intervals, a.first ≤ interval → interval ≤ a.last → b.first ≤ interval → interval ≤ b.last →
        a.writes = true ∨ b.writes = true → ∀ byte, ¬(a.bytes.testBit byte = true ∧ b.bytes.testBit byte = true)

/-- The write to a byte in an interval. -/
def writer (uses : List (Use waves)) (interval byte : Nat) : Option (Use waves) :=
  uses.find? fun use => use.live interval && (use.writes && use.bytes.testBit byte)

/-- LDS at the start of each interval. -/
def lds (uses : List (Use waves)) (start : Memory) : Nat → Memory
  | 0 => start
  | interval + 1 => fun byte =>
    match writer uses interval byte with
    | some use => use.value byte
    | none => lds uses start interval byte

/-- The LDS of workgroup `g` in the plan is the one that the accesses give. -/
structure Follows {Group : Type} (P : Plan Group waves) (g : Group) (uses : List (Use waves)) :
    Prop where
  owner : ∀ interval byte, P.ldsOwner g interval byte = (writer uses interval byte).map (·.wave)
  lds : ∀ interval, P.ldsAt g interval = lds uses (P.ldsAt g 0) interval

/-- The access is one of LDS and touches only the listed bytes. A write leaves the listed values. -/
structure Use.Describes (use : Use waves) (global : Memory) (op : Pending) : Prop where
  reads : ∀ entry ∈ op.reads, entry.1 = .lds → use.writes = false ∧
    ∀ k < op.size, use.bytes.testBit (entry.2 + k) = true
  writes : ∀ entry ∈ op.puts global .lds, use.writes = true ∧
    ∀ k < op.size, use.bytes.testBit (entry.1 + k) = true ∧
      wordByte entry.2 k = use.value (entry.1 + k)

/-- After a successful check the plan accepts each access where it is issued and at every barrier that it
crosses. Two accesses of one interval never write one byte, which `ValidWith.filled_once` asks for. -/
def CheckExpected : Prop := ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (g : Group)
    (uses : List (Use waves)) (intervals : Nat),
  check intervals uses = true → Follows P g uses →
  (∀ use ∈ uses, ∀ op, use.Describes P.globalEnd op → ∀ interval < intervals, use.live interval = true →
    (∀ entry ∈ op.puts P.globalEnd .lds, ∀ k < op.size, P.Owned g use.wave interval .lds (entry.1 + k) ∧
      P.target g interval .lds (entry.1 + k) = wordByte entry.2 k) ∧
    ∀ entry ∈ op.reads, entry.1 = .lds → ∀ k < op.size, P.Free g interval .lds (entry.2 + k) ∧
      P.target g interval .lds (entry.2 + k) = P.view g interval .lds (entry.2 + k)) ∧
  (∀ use ∈ uses, ∀ op, use.Describes P.globalEnd op → ∀ interval, interval + 1 < intervals →
    use.live (interval + 1) = true → ∀ (C : Cells Group waves) outstanding,
      (op.isLate = true → ∀ byte, C.filled g (interval + 1) byte) →
        P.Carries C g use.wave interval outstanding op) ∧
  ∀ interval < intervals, (uses.filter (·.live interval)).Pairwise fun a b => ∀ byte,
    a.writes || b.writes → ¬(a.bytes.testBit byte = true ∧ b.bytes.testBit byte = true)

/-- Two waves and two buffers of 8 bytes. Each wave fills its half of the first buffer in interval 0 and of
the second in interval 1. Both read the whole first buffer in interval 2. `last₀` and `last₁` are the
intervals in which the waits for the two fills lie. -/
def swapping (last₀ last₁ : Nat) : List (Use 2) :=
  [⟨0, 0, last₀, true, 0x0f, fun _ => 0⟩, ⟨1, 0, last₀, true, 0xf0, fun _ => 0⟩,
    ⟨0, 1, last₁, true, 0x0f00, fun _ => 0⟩, ⟨1, 1, last₁, true, 0xf000, fun _ => 0⟩,
    ⟨0, 2, 2, false, 0xff, fun _ => 0⟩, ⟨1, 2, 2, false, 0xff, fun _ => 0⟩]

/-- The first fill may stay outstanding across one barrier. Across two it meets the reads of its buffer. A
new fill of the second buffer is accepted only when the earlier one has completed. -/
def ExamplesExpected : Prop :=
  check 3 (swapping 1 2) = true ∧ check 3 (swapping 2 2) = false ∧
    check 3 (swapping 1 2 ++ [⟨1, 2, 2, true, 0x0100, fun _ => 0⟩]) = false ∧
    check 3 (swapping 1 1 ++ [⟨1, 2, 2, true, 0x0100, fun _ => 0⟩]) = true

end AMDGPU.Timeline
