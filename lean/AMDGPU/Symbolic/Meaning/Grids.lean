import AMDGPU.Symbolic.Meaning.Steps

/-!
What the waves of a grid launch with, what they store, and the plan of these stores. The proofs are in
`MetaTheory.GridSoundVal`.
-/

namespace AMDGPU.Symbolic

section Stores

/-- The low `size` bytes of a word, stored from an address on. -/
structure Stored where
  address : Nat
  size : Nat
  value : Word

/-- An entry writes a byte. -/
def At (entry : Stored) (byte : Nat) : Prop :=
  entry.address ≤ byte ∧ byte < entry.address + entry.size

/-- The byte an entry writes. -/
def byteOf (entry : Stored) (byte : Nat) : BitVec 8 := wordByte entry.value (byte - entry.address)

/-- What an operation stores. -/
def entriesOf (op : Pending) (space : Space) : List Stored :=
  (op.stores space).map fun entry => ⟨entry.1, op.size, entry.2⟩

variable {ι : Type} (stores : ι → List Stored)

/-- No byte has two writers or gets two values. -/
def OneWriter : Prop := ∀ i j, ∀ a ∈ stores i, ∀ b ∈ stores j, ∀ byte, At a byte → At b byte →
  i = j ∧ byteOf a byte = byteOf b byte

open Classical in
/-- Memory after the stores. A byte that no store covers keeps its value. -/
noncomputable def landed (memory : Memory) : Memory := fun byte =>
  if h : ∃ value, ∃ i, ∃ entry ∈ stores i, At entry byte ∧ byteOf entry byte = value then h.choose
  else memory byte

open Classical in
noncomputable def writer (byte : Nat) : Option ι :=
  if h : ∃ i, ∃ entry ∈ stores i, At entry byte then some h.choose else none

end Stores

/-- What each wave stores, LDS by barrier interval. -/
structure Stores (Group : Type) (waves : Nat) where
  global : Group × Fin waves → List Stored
  lds : Group → Nat → Fin waves → List Stored

variable {Group : Type} {waves : Nat} {access : Access}

/-- The plan in which these stores are the only changes of memory. -/
noncomputable def Stores.plan (stores : Stores Group waves) (global : Memory)
    (lds : Group → Memory) : Plan Group waves where
  globalStart := global
  globalEnd := landed stores.global global
  ldsAt g := Nat.rec (lds g) fun interval memory => landed (stores.lds g interval) memory
  globalOwner := writer stores.global
  ldsOwner g interval := writer (stores.lds g interval)

/-- No store of the grid covers one of the `size` bytes that are read. LDS bytes are only compared with
the stores of the same workgroup and barrier interval. -/
def Stores.Unwritten (stores : Stores Group waves) (g : Group) (interval address size : Nat) :
    Space → Prop
  | .global => ∀ w, ∀ entry ∈ stores.global w, ∀ k < size, ¬At entry (address + k)
  | .lds => ∀ i, ∀ entry ∈ stores.lds g interval i, ∀ k < size, ¬At entry (address + k)

/-- A symbolic run of every wave from launch to the program end. A wave may end before the other waves
of its workgroup have passed all barriers, and a partial workgroup has absent waves. -/
structure WaveRuns (P : Plan Group waves) (program : Program) (access : Access)
    (start : Machine Group waves) (ops : Group → Fin waves → List (Nat × Pending))
    (barriers : Group → Nat) : Prop where
  global_start : P.globalStart = start.global
  lds_start : ∀ g, P.ldsAt g 0 = start.lds g
  /-- No cache holds a value from before the launch. -/
  stale_start : ∀ cache g byte value, ¬start.stale cache g byte value
  run : ∀ g i,
    start.wave g i = { regs := (start.wave g i).regs, pc := (start.wave g i).pc, status := .done } ∧
      ops g i = [] ∨
    start.wave g i = { regs := (start.wave g i).regs, pc := (start.wave g i).pc } ∧
      ∃ (p last : SymPoint) (env env' : Env),
        p.Describes env { regs := (start.wave g i).regs, pc := (start.wave g i).pc } ∧
        Reaches P program access g i p env (ops g i) last env' ∧
        last.finished = true ∧ env'.start + last.interval ≤ barriers g

/-- Every changed byte is stored by a listed operation, and accumulated words end with the operands of
the listed updates. The last two fields only matter for a plan with accumulated words. -/
structure Covered (P : Plan Group waves) (ops : Group → Fin waves → List (Nat × Pending))
    (barriers : Group → Nat) : Prop where
  global : ∀ byte, P.Plain .global byte → P.globalEnd byte = P.globalStart byte ∨
    ∃ g i, ∃ entry ∈ ops g i, entry.2.StoresAt .global byte
  lds : ∀ g interval, interval < barriers g → ∀ byte,
    P.ldsAt g (interval + 1) byte = P.ldsAt g interval byte ∨
      ∃ i, ∃ entry ∈ ops g i, entry.1 = interval ∧ entry.2.StoresAt .lds byte
  sums_apart : ∀ g i, ∀ entry ∈ ops g i, ∀ byte,
    entry.2.ReadsAt .global byte ∨ entry.2.StoresAt .global byte → P.Plain .global byte := by
      exact fun _ _ _ _ _ _ => rfl
  sums : ∀ [Fintype Group] word kind, word % 4 = 0 → P.globalSum word = some kind →
    P.globalEnd.read word = (∑ g, ∑ i, contributions word ((ops g i).map Prod.snd)).foldl kind.eval
      (P.globalStart.read word) := by
        intro _ _ _ _ sum; cases sum

/-- The environment of a wave at launch. -/
def launchEnv (P : Plan Group waves) (start : Machine Group waves) (g : Group) (i : Fin waves) :
    Env where
  regs := (start.wave g i).regs
  param _ := 0
  laneParam _ _ := 0
  global := P.globalStart
  final := P.globalEnd
  lds := P.ldsAt g
  start := 0

/-- How the waves of a grid launch: at `pc` with the known scalar registers, or absent. -/
structure Launched (P : Plan Group waves) (start : Machine Group waves) (pc : Nat)
    (known : List (SReg × Word)) : Prop where
  wave : ∀ g i, start.wave g i = { regs := (start.wave g i).regs, pc := (start.wave g i).pc
                                   status := .done } ∨
    start.wave g i = { regs := (start.wave g i).regs, pc := pc } ∧
      ∀ entry ∈ known, (start.wave g i).regs.sgpr entry.1 = entry.2
  global_start : P.globalStart = start.global
  lds_start : ∀ g, P.ldsAt g 0 = start.lds g
  stale_start : ∀ cache g byte value, ¬start.stale cache g byte value

/-- The waves that are not absent. -/
def Machine.Runs (start : Machine Group waves) (g : Group) (i : Fin waves) : Prop :=
  (start.wave g i).status = .running

open Classical in
/-- What the waves of a grid issue when each one follows the same symbolic run. -/
noncomputable def issuedBy (P : Plan Group waves) (start : Machine Group waves) (G : Graph)
    (events : List Event) (g : Group) (i : Fin waves) : List (Nat × Pending) :=
  if Machine.Runs start g i then operations (launchEnv P start g i) G events else []

open Classical in
/-- What the waves of a grid issue, from what a wave issues in its launch environment. -/
noncomputable def issuedByWave (P : Plan Group waves) (start : Machine Group waves)
    (issued : Env → List (Nat × Pending)) (g : Group) (i : Fin waves) : List (Nat × Pending) :=
  if Machine.Runs start g i then issued (launchEnv P start g i) else []

end AMDGPU.Symbolic
