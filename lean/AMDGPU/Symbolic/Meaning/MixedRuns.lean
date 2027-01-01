import AMDGPU.Symbolic.Meaning.StoredWords

/-!
The plans of a symbolic run whose lanes may store different words to one LDS address. Memory decides which
word remains, and later intervals read it. A history gives LDS at the start of every interval, and `Lands`
says that each stored address holds one of the words stored there. There is one plan for each history.
Several waves may store to the words that `joint` lists by interval and address, if they store one number.
`MetaTheory.MixedRuns` proves that they are a family of `Plan.Choices`.
-/

namespace AMDGPU.Symbolic

/-- `after` is a memory that whole-word stores may leave. -/
structure Settles {ι : Type} (stores : ι → List Stored) (before after : Memory) : Prop where
  free : ∀ byte, (∀ i, ∀ entry ∈ stores i, ¬At entry byte) → after byte = before byte
  taken : ∀ i, ∀ entry ∈ stores i, ∃ j, ∃ last ∈ stores j, last.address = entry.address ∧
    ∀ k < 4, after (entry.address + k) = wordByte last.value k

/-- The stores are aligned words. -/
def Words {ι : Type} (stores : ι → List Stored) : Prop :=
  ∀ i, ∀ entry ∈ stores i, entry.size = 4 ∧ entry.address % 4 = 0

/-- All stores to a byte come from one of the writers. -/
def OneOwner {ι : Type} (stores : ι → List Stored) : Prop :=
  ∀ i j, ∀ a ∈ stores i, ∀ b ∈ stores j, ∀ byte, At a byte → At b byte → i = j

variable {Group : Type} {waves : Nat}

section

variable (launch : Launch Group waves) (G : Graph) (events : List Event)

/-- A wave when LDS of its workgroup has the history `lds`. -/
def historyEnv (g : Group) (i : Fin waves) (lds : Nat → Memory) : Env :=
  waveEnv launch.global (launch.regs g i) lds

/-- What a wave stores to LDS in an interval. -/
def historyStores (g : Group) (lds : Nat → Memory) (interval : Nat) (i : Fin waves) : List Stored :=
  ldsStoresIn (operations (historyEnv launch g i lds) G events) interval

/-- LDS words, by interval and address, that several waves may store to, and how many words each access
has in the interval. -/
structure Shares where
  At : Nat → Nat → Prop
  words : Nat → Nat := fun _ => 1

instance : CoeFun Shares fun _ => Nat → Nat → Prop := ⟨Shares.At⟩

/-- The cell of a byte is the aligned access that covers it. -/
def Shares.cell (joint : Shares) (interval byte : Nat) : Joint where
  address := 4 * (byte / 4 / joint.words interval * joint.words interval)
  width := 4 * joint.words interval

/-- The history may come about in an execution. -/
structure Lands (g : Group) (lds : Nat → Memory) : Prop where
  start : lds 0 = launch.lds g
  settles : ∀ interval,
    Settles (historyStores launch G events g lds interval) (lds interval) (lds (interval + 1))

/-- A history of every workgroup. -/
abbrev History : Type := { lds : Group → Nat → Memory // ∀ g, Lands launch G events g (lds g) }

def historyGlobal (lds : Group → Nat → Memory) (w : Group × Fin waves) : List Stored :=
  globalStoresIn (operations (historyEnv launch w.1 w.2 (lds w.1)) G events)

open Classical in
/-- The plan of an execution with this history. Nobody owns a joint word. -/
noncomputable def historyPlan (joint : Shares) (lds : Group → Nat → Memory) : Plan Group waves where
  globalStart := launch.global
  globalEnd := landed (historyGlobal launch G events lds) launch.global
  ldsAt := lds
  globalOwner := writer (historyGlobal launch G events lds)
  ldsOwner g interval byte := if joint interval (byte / 4 * 4) then none else
    writer (historyStores launch G events g (lds g) interval) byte

open Classical in
/-- Every LDS store may meet lanes with other values, and stores to joint words other waves too. -/
noncomputable def historyCells (joint : Shares) (lds : Group → Nat → Memory) : Cells Group waves where
  mixed _ _ _ := True
  joint _ interval byte := if joint interval (byte / 4 * 4) then some (joint.cell interval byte) else none
  joined g interval address value := joint interval address ∧
    ∃ i, ∃ entry ∈ historyStores launch G events g (lds g) interval i, entry.address = address ∧ entry.value = value

end

/-- LDS is only stored to in whole words. -/
def SymOp.storesWords : SymOp → Bool
  | .store .. => true
  | op => op.sparesLds

/-- A wave does not store twice to an LDS byte in one interval. -/
def StoresOnce (ops : List (Nat × Pending)) : Prop :=
  ops.Pairwise fun a b => a.1 = b.1 → ∀ byte, b.2.StoresAt .lds byte → ¬a.2.StoresAt .lds byte

end AMDGPU.Symbolic
