import AMDGPU.Reconstruct.Commute
import AMDGPU.Reconstruct.Sums
import AMDGPU.Reconstruct.Waits
import AMDGPU.Semantics.SameNumber
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
A plan describes one program run wave by wave, each in program order with loads completing at
once. It fixes the memory every barrier interval starts with and which wave owns each written
byte. Waves may end early or be absent from the launch. Several waves may add to one word
atomically. `Plan.Valid` lists the checks. `AMDGPU.Reconstruct.Schedule` proves that they determine
every interleaved execution.
-/

namespace AMDGPU

structure Plan (Group : Type) (waves : Nat) where
  globalStart : Memory
  globalEnd : Memory
  /-- LDS at the start of each barrier interval. -/
  ldsAt : Group → Nat → Memory
  /-- The only wave that writes a byte. Bytes without an owner may be read by any wave. -/
  globalOwner : Nat → Option (Group × Fin waves)
  ldsOwner : Group → Nat → Nat → Option (Fin waves)
  /-- Global words, by address, that any wave may update with one kind of atomic operation. -/
  globalSum : Nat → Option Rmw := fun _ => none

/-- An LDS cell that several waves store to with accesses of its address and width, and the format in
which their values agree. -/
structure Joint where
  address : Nat
  width : Nat := 4
  number : Number := .fp32

namespace Joint

/-- The bytes of one entry of a store to the cell. -/
def size (cell : Joint) : Nat := min 4 cell.width

/-- The address of the word that contains a byte of the cell. -/
def word (cell : Joint) (byte : Nat) : Nat := cell.address + (byte - cell.address) / 4 * 4

theorem word_bounds {cell : Joint} {byte : Nat} (width : cell.width ≤ 4 ∨ 4 ∣ cell.width)
    (low : cell.address ≤ byte) (high : byte < cell.address + cell.width) :
    cell.word byte ≤ byte ∧ byte < cell.word byte + cell.size ∧ cell.address ≤ cell.word byte ∧
      cell.word byte + cell.size ≤ cell.address + cell.width := by
  simp only [word, size]; omega

theorem word_word (cell : Joint) (byte : Nat) : cell.word (cell.word byte) = cell.word byte := by
  simp only [word]; omega

/-- Two words of a cell that have a byte in common are the same. -/
theorem word_unique {cell : Joint} {a b byte : Nat} (first : cell.word a = a) (second : cell.word b = b)
    (lowA : a ≤ byte) (highA : byte < a + cell.size) (lowB : b ≤ byte) (highB : byte < b + cell.size) : a = b := by
  simp only [word, size] at *; omega

theorem word_same {cell : Joint} {byte other : Nat} (word : cell.word byte = byte) (low : byte ≤ other)
    (high : other < byte + cell.size) (inside : cell.address ≤ byte) : cell.word other = byte := by
  simp only [Joint.word, size] at *; omega

end Joint

/-- Global cells that several waves may store to, all with the same address and size. The memory
after the program holds one of the stored values there. `cell` gives the address and size of the
cell that a byte belongs to, and `writers address` the waves that store to a cell with their values.

The lanes of one LDS store may also have different values for one address. `mixed` lists the bytes
of such stores by workgroup and barrier interval. -/
structure Cells (Group : Type) (waves : Nat) where
  cell : Nat → Option (Nat × Nat) := fun _ => none
  writers : Nat → Group × Fin waves → Word → Prop := fun _ _ _ => False
  mixed : Group → Nat → Nat → Prop := fun _ _ _ => False
  /-- Whether waves issue flat operations. -/
  flats : Prop := False
  /-- LDS bytes, by workgroup and barrier interval, whose owner may enter the interval with a load of
  the earlier value outstanding. -/
  handed : Group → Nat → Nat → Prop := fun _ _ _ => False
  /-- LDS bytes, by workgroup and barrier interval, that a load from global memory into LDS writes. -/
  filled : Group → Nat → Nat → Prop := fun _ _ _ => False
  /-- Global bytes that one atomic operation of the given wave updates lane by lane. Nobody else
  accesses them. -/
  solo : Nat → Option (Group × Fin waves) := fun _ => none
  /-- Whether waves issue such atomic operations. -/
  turns : Prop := False
  /-- LDS cells, by workgroup and barrier interval, that several waves may store to, all with the same
  number. Nobody reads them in the interval. `joint` gives the cell of a byte, and `joined` lists the words
  that are stored at an address. A cell of 8 or 16 bytes has several. -/
  joint : Group → Nat → Nat → Option Joint := fun _ _ _ => none
  joined : Group → Nat → Nat → Word → Prop := fun _ _ _ _ => False

namespace Cells

variable {Group : Type} {waves : Nat}

/-- Every byte has at most one writer. -/
def none : Cells Group waves := {}

/-- Bytes that only one operation stores to in a barrier interval. -/
def Guarded (C : Cells Group waves) (g : Group) (interval byte : Nat) : Prop :=
  C.mixed g interval byte ∨ C.filled g interval byte

/-- A store of `size` bytes writes exactly one shared cell, with a value listed for the wave. -/
def Takes (C : Cells Group waves) (wave : Group × Fin waves) (size : Nat) (entry : Nat × Word) :
    Prop :=
  (∀ k < size, C.cell (entry.1 + k) = some (entry.1, size)) ∧ C.writers entry.1 wave entry.2

/-- The cell of a byte holds the value of one of its writers. -/
def Settled (C : Cells Group waves) (memory : Memory) (byte : Nat) : Prop :=
  ∃ address size wave value, C.cell byte = some (address, size) ∧ C.writers address wave value ∧
    ∀ k < size, C.cell (address + k) = some (address, size) ∧ memory
        (address + k) = wordByte value k

/-- An access of the store writes exactly one joint cell, and the entry is a word of it with a listed
value. -/
def Joins (C : Cells Group waves) (g : Group) (interval : Nat) (op : Pending) (entry : Nat × Word) : Prop :=
  ∃ cell, cell.width = op.width ∧ cell.word entry.1 = entry.1 ∧
    (∀ k < op.size, C.joint g interval (entry.1 + k) = some cell) ∧ C.joined g interval entry.1 entry.2 ∧
    ∀ index, (op.stores .lds)[index]? = some entry → ∃ value, op.access? index = some (cell.address, value)

/-- The values that the listed words give a joint cell. -/
def Lists (C : Cells Group waves) (g : Group) (interval : Nat) (cell : Joint) (value : BitVec 128) : Prop :=
  ∀ k, 4 * k < cell.width → C.joined g interval (cell.address + 4 * k) (value.extractLsb' (32 * k) 32)

/-- The word of a joint cell that contains the byte holds one of the listed values. -/
def Agreed (C : Cells Group waves) (g : Group) (interval : Nat) (memory : Memory) (byte : Nat) : Prop :=
  ∃ cell value, C.joint g interval byte = some cell ∧ C.joined g interval (cell.word byte) value ∧
    ∀ k < cell.size, C.joint g interval (cell.word byte + k) = some cell ∧
      memory (cell.word byte + k) = wordByte value k

end Cells

/-- A wave between two instructions, with every load already in its registers. -/
structure Point where
  regs : Regs
  pc : Nat
  interval : Nat := 0
  /-- Operations no wait has covered yet. -/
  vm : List Pending := []
  lgkm : List Pending := []
  /-- The flat operations issued so far. An outstanding one is also in `lgkm`. -/
  flat : List Pending := []
  issued : List Pending := []
  /-- Operations issued since the last barrier. -/
  recent : List Pending := []
  finished : Bool := false

/-- Whether an operation reads or writes LDS. A load from global memory into LDS does. -/
def Pending.usesLds : Pending → Bool
  | .fill _ => true
  | op => op.space = .lds

/-- The values an operation stores, when loads from global memory into LDS find `global`. -/
def Pending.puts (global : Memory) (space : Space) : Pending → List (Nat × Word)
  | .fill transfer => (Pending.fill transfer).arrived (fun _ _ => global) space
  | op => op.stores space

/-- The cells of different lanes do not overlap. -/
def Atomic.Apart (op : Atomic) : Prop :=
  ∀ a b x y, a ≠ b → op.address? a = some x → op.address? b = some y →
    x + op.size ≤ y ∨ y + op.size ≤ x

/-- The LDS operations that no wait has covered. -/
def Point.carried (x : Point) : List Pending :=
  (x.vm ++ x.lgkm).filter fun op => op.usesLds

namespace Plan

variable {Group : Type} {waves : Nat} (P : Plan Group waves)

def view (g : Group) (interval : Nat) : Space → Memory
  | .global => P.globalStart
  | .lds => P.ldsAt g interval

def target (g : Group) (interval : Nat) : Space → Memory
  | .global => P.globalEnd
  | .lds => P.ldsAt g (interval + 1)

def Owned (g : Group) (i : Fin waves) (interval : Nat) : Space → Nat → Prop
  | .global, byte => P.globalOwner byte = some (g, i)
  | .lds, byte => P.ldsOwner g interval byte = some i

def Free (g : Group) (interval : Nat) : Space → Nat → Prop
  | .global, byte => P.globalOwner byte = none
  | .lds, byte => P.ldsOwner g interval byte = none

/-- A byte outside the accumulated words. -/
def Plain : Space → Nat → Prop
  | .global, byte => P.globalSum (byte / 4 * 4) = none
  | .lds, _ => True

/-- Reads see bytes no wave writes in this interval. Writes are owned and leave the planned value.
-/
structure OpValid (access : Access) (g : Group) (i : Fin waves) (interval : Nat) (op : Pending) :
    Prop where
  allowed : op.Allowed access
  reads : ∀ entry ∈ op.reads, ∀ k < op.size, P.Free g interval entry.1 (entry.2 + k) ∧
    P.target g interval entry.1 (entry.2 + k) = P.view g interval entry.1 (entry.2 + k)
  stores : ∀ space, ∀ entry ∈ op.stores space, ∀ k < op.size,
    P.Owned g i interval space (entry.1 + k) ∧
    P.target g interval space (entry.1 + k) = wordByte entry.2 k
  /-- Atomic operations have their own rule, `Next.update`. -/
  plain : op.isLate = false := by rfl

/-- Stores the wave has issued to a memory. LDS stores count from the last barrier on. -/
def _root_.AMDGPU.Point.stored (x : Point) : Space → List Pending
  | .global => x.issued
  | .lds => x.recent

/-- A load may read a byte that no wave writes, or one that its own wave has stored when a wait has
covered the store. A scalar load may not do the latter, because the scalar cache is not coherent
with vector memory. -/
def Readable (g : Group) (i : Fin waves) (x : Point) (op : Pending) (space : Space) (byte : Nat) :
    Prop :=
  (P.Free g x.interval space byte ∧
    P.target g x.interval space byte = P.view g x.interval space byte) ∨
  (op.cache = .vector ∧ P.Owned g i x.interval space byte ∧
    ∃ store ∈ x.stored space, store ∉ x.vm ++ x.lgkm ∧ store.StoresAt space byte)

/-- Issue an operation. Every byte it may load has its planned value already. -/
def push (g : Group) (x : Point) (queue : Queue) (op : Pending) (next : Nat) : Point :=
  let y := { x with
    regs := x.regs.setAll (op.writes (P.target g x.interval)), pc := next
    issued := op :: x.issued, recent := op :: x.recent }
  match queue with
  | .vm => { y with vm := x.vm ++ [op] }
  | .lgkm => { y with lgkm := x.lgkm ++ [op] }
  | .flat => { y with lgkm := x.lgkm ++ [op], flat := op :: x.flat }

/-- The most vector memory operations a wait can leave outstanding. -/
def kept (limit : Option Nat) (ops : List Pending) : List Pending :=
  match limit with
  | none => ops
  | some count => ops.drop (ops.length - count)

/-- The most LDS and scalar operations a wait can leave outstanding. -/
def keptLgkm (limit : Option Nat) (ops : List Pending) : List Pending :=
  match limit with
  | none => ops
  | some count => keptAtMost count ops

/-- An LDS operation that is outstanding when its wave passes the barrier at the end of `interval`.
`outstanding` lists all operations of the wave that are. In the next interval

* a byte it stores belongs to the wave and keeps the stored value, so no other wave can tell when
  the store lands,
* a byte it loads is written by nobody, or belongs to the wave, which stores to it only after a wait
  has covered the load (`ValidWith.handed_loads`). -/
structure Carries (C : Cells Group waves) (g : Group) (i : Fin waves) (interval : Nat)
    (outstanding : List Pending) (op : Pending) : Prop where
  stores : ∀ entry ∈ op.puts P.globalEnd .lds, ∀ k < op.size,
    P.Owned g i (interval + 1) .lds (entry.1 + k) ∧
    P.target g (interval + 1) .lds (entry.1 + k) = wordByte entry.2 k
  reads : ∀ entry ∈ op.reads, entry.1 = .lds → ∀ k < op.size,
    (P.Free g (interval + 1) .lds (entry.2 + k) ∧
      P.target g (interval + 1) .lds (entry.2 + k) = P.view g (interval + 1) .lds (entry.2 + k)) ∨
    (P.Owned g i (interval + 1) .lds (entry.2 + k) ∧ C.handed g (interval + 1) (entry.2 + k) ∧
      ¬C.mixed g (interval + 1) (entry.2 + k) ∧
      ∀ store ∈ outstanding, ¬store.StoresAt .lds (entry.2 + k))
  /-- No other operation stores to the bytes of a load into LDS. -/
  filled : op.isLate = true → ∀ byte, op.StoresAt .lds byte → C.filled g (interval + 1) byte

/-- One instruction in program order. -/
inductive Next (program : Program) (access : Access) (g : Group) (i : Fin waves) (x : Point) :
    Point → Prop where
  | regs {instr size writes pc} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .regs writes pc) :
      Next program access g i x { x with regs := x.regs.setAll writes, pc := pc }
  | vm {instr size op} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .memory .vm op)
      (valid : P.OpValid access g i x.interval op) :
      Next program access g i x { x with
        regs := x.regs.setAll (op.writes (P.view g x.interval)), pc := x.pc + size
        vm := x.vm ++ [op], issued := op :: x.issued, recent := op :: x.recent }
  | lgkm {instr size op} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .memory .lgkm op)
      (valid : P.OpValid access g i x.interval op) :
      Next program access g i x { x with
        regs := x.regs.setAll (op.writes (P.view g x.interval)), pc := x.pc + size
        lgkm := x.lgkm ++ [op], issued := op :: x.issued, recent := op :: x.recent }
  /-- A load may write registers that outstanding loads of its kind will write (`Pending.blocks`). Vector
  memory operations complete in order, so its values remain. -/
  | replace {instr size op} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm, op.blocks instr = false) (apart : ∀ op ∈ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .memory .vm op)
      (allowed : op.Allowed access) (load : ∀ space, op.written space = [])
      (reads : ∀ entry ∈ op.reads, ∀ k < op.size, P.Readable g i x op entry.1 (entry.2 + k))
      (plain : op.isLate = false := by rfl) :
      Next program access g i x (P.push g x .vm op (x.pc + size))
  /-- A load that may also read bytes the wave stored itself. -/
  | readback {instr size queue op} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .memory queue op)
      (allowed : op.Allowed access) (load : ∀ space, op.written space = [])
      (reads : ∀ entry ∈ op.reads, ∀ k < op.size, P.Readable g i x op entry.1 (entry.2 + k))
      (plain : op.isLate = false := by rfl) (counted : queue ≠ .flat := by decide) :
      Next program access g i x (P.push g x queue op (x.pc + size))
  /-- An atomic operation adds to accumulated words. -/
  | update {instr size queue kind writes} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .memory queue (.rmw .global kind writes))
      (allowed : (Pending.rmw .global kind writes).Allowed access)
      (sums : ∀ entry ∈ writes, P.globalSum entry.1 = some kind)
      (counted : queue ≠ .flat := by decide) :
      Next program access g i x (P.push g x queue (.rmw .global kind writes) (x.pc + size))
  /-- `buffer_wbl2` or `buffer_inv`. Nothing that a plan allows depends on it. -/
  | cacheControl {instr size action} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .memory .vm (.cacheControl action)) :
      Next program access g i x (P.push g x .vm (.cacheControl action) (x.pc + size))
  | wait {instr size vm lgkm} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .wait vm lgkm) :
      Next program access g i x { x with
        pc := x.pc + size
        vm := kept vm x.vm
        lgkm := keptLgkm lgkm x.lgkm }
  /-- Global memory operations may stay outstanding across a barrier. -/
  | barrier {instr size} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (effect : instr.effect x.regs (x.pc + size) = .barrier) (settled : x.lgkm = [])
      (carried : ∀ op ∈ x.vm, op.usesLds = false) :
      Next program access g i x { x with
        pc := x.pc + size, interval := x.interval + 1, recent := [] }
  /-- A barrier that LDS operations cross. They count as issued in the next interval, and nobody
  writes a byte they load there. -/
  | carry {instr size} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (effect : instr.effect x.regs (x.pc + size) = .barrier)
      (carried : ∀ op ∈ x.carried, P.Carries .none g i x.interval (x.vm ++ x.lgkm) op) :
      Next program access g i x { x with
        pc := x.pc + size, interval := x.interval + 1, recent := x.carried }
  | exit {instr size} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .exit) :
      Next program access g i x { x with vm := [], lgkm := [], finished := true }

/-- `Next.replace` for a scratch load, which reads no memory of the plan. -/
theorem Next.reload {P : Plan Group waves} {program : Program} {access : Access} {g : Group}
    {i : Fin waves} {x : Point} {count : Nat} {dst : VReg} {slot size : Nat} {op : Pending} (active : x.finished = false)
    (fetch : program x.pc = some (.scratchLoad count dst slot, size))
    (clear : ∀ op ∈ x.vm, op.blocks (.scratchLoad count dst slot) = false)
    (apart : ∀ op ∈ x.lgkm, op.hazard (.scratchLoad count dst slot) = false)
    (effect : (Instr.scratchLoad count dst slot).effect x.regs (x.pc + size) = .memory .vm op) :
    P.Next program access g i x (P.push g x .vm op (x.pc + size)) := by
  have found := effect
  simp only [Instr.effect, Effect.memory.injEq] at found
  obtain ⟨-, rfl⟩ := found
  exact .replace active fetch clear apart effect ⟨nofun, nofun, nofun⟩ (fun _ => rfl) nofun

/-- A byte that at most one wave writes, by plain stores. -/
def Single (C : Cells Group waves) : Space → Nat → Prop
  | .global, byte => P.Plain .global byte ∧ C.cell byte = .none ∧ C.solo byte = .none
  | .lds, _ => True

/-- Global memory after the program: the planned byte, or in a shared cell a value of one writer. -/
def Outcome (C : Cells Group waves) (memory : Memory) : Prop :=
  (∀ byte, C.cell byte = .none → memory byte = P.globalEnd byte) ∧
    ∀ byte, C.cell byte ≠ .none → C.Settled memory byte

/-- An LDS store to bytes that its wave owns, where lanes with other values may store too. The value
that the plan has for the next interval is one of theirs, which `Choices` requires. -/
def Mixes (C : Cells Group waves) (g : Group) (i : Fin waves) (interval size : Nat)
    (entry : Nat × Word) : Prop :=
  ∀ k < size, P.Owned g i interval .lds (entry.1 + k) ∧ C.mixed g interval (entry.1 + k)

/-- An atomic operation that updates one global cell for each lane. No other lane or wave accesses the
cell, so a lane finds the launch value there and leaves the planned value. -/
structure Alone (C : Cells Group waves) (g : Group) (i : Fin waves) (op : Atomic) : Prop where
  allows : C.turns
  space : op.space = .global
  apart : op.Apart
  solo : ∀ lane address, op.address? lane = some address → ∀ k < op.size,
    C.solo (address + k) = some (g, i) ∧
      P.globalEnd (address + k) = (op.step P.globalStart lane).1 (address + k)

/-- `Next` for a program whose waves may also store to shared cells. -/
inductive NextWith (C : Cells Group waves) (program : Program) (access : Access) (g : Group)
    (i : Fin waves) (x : Point) : Point → Prop where
  | plan {y} (next : P.Next program access g i x y) : NextWith C program access g i x y
  /-- A flat load. A flat store is a case of `share`. -/
  | flatLoad {instr size op} (allows : C.flats) (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .memory .flat op)
      (allowed : op.Allowed access) (load : ∀ space, op.written space = [])
      (reads : ∀ entry ∈ op.reads, ∀ k < op.size, P.Readable g i x op entry.1 (entry.2 + k))
      (plain : op.isLate = false := by rfl) :
      NextWith C program access g i x (P.push g x .flat op (x.pc + size))
  /-- A store that writes shared cells, mixed LDS bytes, joint LDS cells, and bytes that its wave owns. -/
  | share {instr size queue op} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .memory queue op)
      (allowed : op.Allowed access) (store : op.reads = [])
      (stores : ∀ space, ∀ entry ∈ op.stores space, (∀ k < op.size,
        P.Owned g i x.interval space (entry.1 + k) ∧
        P.target g x.interval space (entry.1 + k) = wordByte entry.2 k) ∨
        (space = .global ∧ C.Takes (g, i) op.size entry) ∨
        (space = .lds ∧ P.Mixes C g i x.interval op.size entry) ∨
        space = .lds ∧ C.Joins g x.interval op entry)
      (plain : op.isLate = false := by rfl)
      (counted : queue = .flat → C.flats := by nofun) :
      NextWith C program access g i x (P.push g x queue op (x.pc + size))
  /-- A load from global memory into LDS bytes that the wave owns. -/
  | fill {instr size transfer} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .memory .vm (.fill transfer))
      (allowed : (Pending.fill transfer).Allowed access)
      (reads : ∀ entry ∈ (Pending.fill transfer).reads, ∀ k < 4,
        P.Readable g i x (.fill transfer) entry.1 (entry.2 + k))
      (stores : ∀ entry ∈ (Pending.fill transfer).puts P.globalEnd .lds, ∀ k < 4,
        P.Owned g i x.interval .lds (entry.1 + k) ∧ C.filled g x.interval (entry.1 + k) ∧
        P.target g x.interval .lds (entry.1 + k) = wordByte entry.2 k) :
      NextWith C program access g i x (P.push g x .vm (.fill transfer) (x.pc + size))
  /-- An atomic operation that runs lane by lane. It returns the launch values of its cells. -/
  | atomic {instr size queue op} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .memory queue (.lanewise op))
      (allowed : (Pending.lanewise op).Allowed access) (alone : P.Alone C g i op)
      (counted : queue ≠ .flat := by decide) :
      NextWith C program access g i x { P.push g x queue (.lanewise op) (x.pc + size) with
        regs := x.regs.setAll (op.results fun _ => P.globalStart) }
  /-- A barrier that LDS operations cross, among them loads of bytes that the wave stores to in the
  next interval. -/
  | carry {instr size} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (effect : instr.effect x.regs (x.pc + size) = .barrier)
      (carried : ∀ op ∈ x.carried, P.Carries C g i x.interval (x.vm ++ x.lgkm) op) :
      NextWith C program access g i x { x with
        pc := x.pc + size, interval := x.interval + 1, recent := x.carried }

/-- An operation in the list stores to this byte. -/
def Covers (ops : List Pending) (space : Space) (byte : Nat) : Prop :=
  ∃ op ∈ ops, op.StoresAt space byte

/-- The points each wave passes, from its launch state to its end. -/
structure Path (Group : Type) (waves : Nat) where
  point : Group → Fin waves → Nat → Point
  length : Group → Fin waves → Nat
  barriers : Group → Nat

/-- How a wave launches. An absent wave of a partial workgroup has already ended. -/
def _root_.AMDGPU.Point.launch (x : Point) : Wave where
  regs := x.regs
  pc := x.pc
  status := if x.finished then .done else .running

structure Valid (program : Program) (access : Access) (start : Machine Group waves)
    (path : Path Group waves) : Prop where
  waves_start : ∀ g i, start.wave g i = (path.point g i 0).launch
  points_start : ∀ g i, path.point g i 0 = { regs := (path.point g i 0).regs
                                             pc := (path.point g i 0).pc
                                             finished := (path.point g i 0).finished }
  global_start : P.globalStart = start.global
  lds_start : ∀ g, P.ldsAt g 0 = start.lds g
  next : ∀ g i n, n < path.length g i →
    P.Next program access g i (path.point g i n) (path.point g i (n + 1))
  finished : ∀ g i, (path.point g i (path.length g i)).finished = true
  /-- A wave may end early. The barriers it no longer reaches open without it. -/
  barriers : ∀ g i, (path.point g i (path.length g i)).interval ≤ path.barriers g
  /-- Nothing was overwritten before launch. -/
  stale_start : ∀ cache g byte value, ¬start.stale cache g byte value := by exact fun _ _ _ _ h => h
  /-- Accumulated words are only updated. -/
  sums_apart : ∀ g i, ∀ op ∈ (path.point g i (path.length g i)).issued, ∀ byte,
    op.ReadsAt .global byte ∨ op.StoresAt .global byte → P.Plain .global byte := by
      exact fun _ _ _ _ _ _ => rfl
  /-- An accumulated word ends with the operands of every wave added to its launch value. -/
  sums : ∀ [Fintype Group] word kind, word % 4 = 0 → P.globalSum word = some kind →
    P.globalEnd.read word = (∑ g, ∑ i, contributions word
      (path.point g i (path.length g i)).issued).foldl kind.eval (P.globalStart.read word) := by
        intro _ _ _ _ sum; cases sum
  /-- Bytes that change are written. -/
  global_covered : ∀ byte, P.Plain .global byte → P.globalEnd byte = P.globalStart byte ∨
    ∃ g i, Covers (path.point g i (path.length g i)).issued .global byte
  /-- An LDS byte that changes in an interval is written by a wave before it leaves the interval,
  through the barrier or by ending. -/
  lds_covered : ∀ g interval, interval < path.barriers g → ∀ byte,
    P.ldsAt g (interval + 1) byte = P.ldsAt g interval byte ∨
    ∃ i n, n ≤ path.length g i ∧ (path.point g i n).interval = interval ∧
      (n < path.length g i → (path.point g i (n + 1)).interval = interval + 1) ∧
      Covers (path.point g i n).recent .lds byte

/-- `Valid` for a program whose waves may also store to the shared cells `C`. -/
structure ValidWith (C : Cells Group waves) (program : Program) (access : Access)
    (start : Machine Group waves)
    (path : Path Group waves) : Prop where
  waves_start : ∀ g i, start.wave g i = (path.point g i 0).launch
  points_start : ∀ g i, path.point g i 0 = { regs := (path.point g i 0).regs
                                             pc := (path.point g i 0).pc
                                             finished := (path.point g i 0).finished }
  global_start : P.globalStart = start.global
  lds_start : ∀ g, P.ldsAt g 0 = start.lds g
  next : ∀ g i n, n < path.length g i →
    P.NextWith C program access g i (path.point g i n) (path.point g i (n + 1))
  finished : ∀ g i, (path.point g i (path.length g i)).finished = true
  /-- A wave may end early. The barriers it no longer reaches open without it. -/
  barriers : ∀ g i, (path.point g i (path.length g i)).interval ≤ path.barriers g
  /-- Nothing was overwritten before launch. -/
  stale_start : ∀ cache g byte value, ¬start.stale cache g byte value
  /-- Accumulated words are only updated, and nobody reads a shared cell. -/
  reads_apart : ∀ g i, ∀ op ∈ (path.point g i (path.length g i)).issued, ∀ byte,
    op.ReadsAt .global byte → P.Single C .global byte ∨ op.isAtomic = true
  stores_apart : ∀ g i, ∀ op ∈ (path.point g i (path.length g i)).issued, ∀ byte,
    op.StoresAt .global byte → P.Plain .global byte
  /-- A shared cell has no owner and is not accumulated, and somebody stores to it. -/
  cells_apart : ∀ byte, C.cell byte ≠ .none → P.globalOwner byte = .none ∧ P.Plain .global byte
  /-- A cell that an atomic operation updates lane by lane is neither accumulated nor shared. -/
  solo_apart : ∀ byte, C.solo byte ≠ .none →
    P.globalOwner byte = .none ∧ P.Plain .global byte ∧ C.cell byte = .none := by
      exact fun _ solo => (solo rfl).elim
  /-- A wave updates such a cell once. -/
  solo_once : C.turns → ∀ g i n, n < path.length g i → ∀ op,
    (path.point g i (n + 1)).issued = op :: (path.point g i n).issued → ∀ byte,
      C.solo byte ≠ .none → op.WritesAt .global byte →
        ∀ old ∈ (path.point g i n).issued, ¬old.WritesAt .global byte := by
          exact fun turns => turns.elim
  solo_covered : ∀ byte, C.solo byte ≠ .none → P.globalEnd byte = P.globalStart byte ∨
    ∃ g i, ∃ op ∈ (path.point g i (path.length g i)).issued, op.WritesAt .global byte := by
      exact fun _ solo => (solo rfl).elim
  cells_covered : ∀ byte, C.cell byte ≠ .none →
    ∃ g i, Covers (path.point g i (path.length g i)).issued .global byte
  /-- An accumulated word ends with the operands of every wave added to its launch value. -/
  sums : ∀ [Fintype Group] word kind, word % 4 = 0 → P.globalSum word = some kind →
    P.globalEnd.read word = (∑ g, ∑ i, contributions word
      (path.point g i (path.length g i)).issued).foldl kind.eval (P.globalStart.read word)
  /-- Bytes that change are written. -/
  global_covered : ∀ byte, P.Single C .global byte → P.globalEnd byte = P.globalStart byte ∨
    ∃ g i, Covers (path.point g i (path.length g i)).issued .global byte
  /-- An LDS byte that changes in an interval is written by a wave before it leaves the interval,
  through the barrier or by ending. -/
  lds_covered : ∀ g interval, interval < path.barriers g → ∀ byte,
    P.ldsAt g (interval + 1) byte = P.ldsAt g interval byte ∨
    ∃ i n, n ≤ path.length g i ∧ (path.point g i n).interval = interval ∧
      (n < path.length g i → (path.point g i (n + 1)).interval = interval + 1) ∧
      Covers (path.point g i n).recent .lds byte
  /-- One operation stores to a mixed byte in a barrier interval. -/
  mixed_once : ∀ g i n, n < path.length g i → ∀ op,
    (path.point g i (n + 1)).recent = op :: (path.point g i n).recent → ∀ byte,
      C.mixed g (path.point g i n).interval byte → op.StoresAt .lds byte →
        ∀ old ∈ (path.point g i n).recent, ¬old.StoresAt .lds byte := by
          exact fun _ _ _ _ _ _ _ mixed => mixed.elim
  /-- One operation stores to a byte that a load into LDS writes in a barrier interval. -/
  filled_once : ∀ g i n, n < path.length g i → ∀ op,
    (path.point g i (n + 1)).recent = op :: (path.point g i n).recent → ∀ byte,
      C.filled g (path.point g i n).interval byte → op.StoresAt .lds byte →
        ∀ old ∈ (path.point g i n).recent, ¬old.StoresAt .lds byte := by
          exact fun _ _ _ _ _ _ _ filled => filled.elim
  /-- A store that crosses a barrier writes no mixed byte before or after it. -/
  mixed_lands : ∀ g i n, n < path.length g i →
    (path.point g i (n + 1)).interval ≠ (path.point g i n).interval →
    ∀ op ∈ (path.point g i n).carried, ∀ byte, op.StoresAt .lds byte →
      ¬C.mixed g (path.point g i n).interval byte ∧
        ¬C.mixed g ((path.point g i n).interval + 1) byte := by
          exact fun _ _ _ _ _ _ _ _ _ => ⟨id, id⟩
  /-- A wave stores to a byte it was handed when its loads of the byte have completed. -/
  handed_loads : ∀ g i n, n < path.length g i → ∀ op,
    (path.point g i (n + 1)).recent = op :: (path.point g i n).recent → ∀ byte,
      C.handed g (path.point g i n).interval byte → op.StoresAt .lds byte →
        ∀ old ∈ (path.point g i n).vm ++ (path.point g i n).lgkm, ¬old.ReadsAt .lds byte := by
          exact fun _ _ _ _ _ _ _ handed => handed.elim
  /-- Nobody owns a joint cell, so no other rule covers a store to it. -/
  joint_apart : ∀ g interval byte, C.joint g interval byte ≠ .none → P.ldsOwner g interval byte = .none := by
    exact fun _ _ _ joint => (joint rfl).elim
  /-- A joint cell has `width` bytes from its address. -/
  joint_within : ∀ g interval byte cell, C.joint g interval byte = some cell →
    (cell.width ≤ 4 ∨ 4 ∣ cell.width) ∧ cell.address ≤ byte ∧ byte < cell.address + cell.width ∧
      ∀ k < cell.width, C.joint g interval (cell.address + k) = some cell := by
        exact fun _ _ _ _ joint => (nomatch joint)
  /-- Any two values that the listed words give the cell are one number. For a cell of several words this
  covers words of different stores, so a NaN of binary64 has to show in its upper word. -/
  joint_same : ∀ g interval byte cell a b, C.joint g interval byte = some cell →
    C.Lists g interval cell a → C.Lists g interval cell b → cell.number.Same cell.width a b := by
      exact fun _ _ _ _ _ _ joint => (nomatch joint)
  joint_unread : ∀ g i n, n ≤ path.length g i → ∀ op ∈ (path.point g i n).recent, ∀ byte,
    op.ReadsAt .lds byte → C.joint g (path.point g i n).interval byte = .none := by
      exact fun _ _ _ _ _ _ _ _ => rfl
  /-- A store to a joint cell crosses no barrier. -/
  joint_lands : ∀ g i n, n < path.length g i →
    (path.point g i (n + 1)).interval ≠ (path.point g i n).interval →
    ∀ op ∈ (path.point g i n).carried, ∀ byte, op.StoresAt .lds byte →
      C.joint g (path.point g i n).interval byte = .none := by
        exact fun _ _ _ _ _ _ _ _ _ => rfl
  /-- Some wave stores to every byte of a joint cell before it leaves the interval. -/
  joint_covered : ∀ g interval, interval < path.barriers g → ∀ byte, C.joint g interval byte ≠ .none →
    ∃ i n, n ≤ path.length g i ∧ (path.point g i n).interval = interval ∧
      (n < path.length g i → (path.point g i (n + 1)).interval = interval + 1) ∧
      Covers (path.point g i n).recent .lds byte := by
        exact fun _ _ _ _ joint => (joint rfl).elim
  /-- While a flat operation is outstanding, a wait on `LGKM_CNT` asks for zero on both counters. -/
  flat_waits : C.flats → ∀ g i n, n < path.length g i → ∀ instr size vm count,
    program (path.point g i n).pc = some (instr, size) →
    instr.effect (path.point g i n).regs ((path.point g i n).pc + size) = .wait vm (some count) →
    (vm = some 0 ∧ count = 0) ∨
      ∀ op ∈ (path.point g i n).lgkm, op ∉ (path.point g i n).flat :=
          by exact fun flats => flats.elim

/-- A plan with one writer for each byte has no shared cells. -/
theorem Valid.toWith {program : Program} {access : Access} {start : Machine Group waves}
    {path : Path Group waves} (V : P.Valid program access start path) :
    P.ValidWith .none program access start path :=
  { V with
    next := fun g i n less => .plan (V.next g i n less)
    reads_apart := fun g i op issued byte reads => .inl ⟨V.sums_apart g i op issued byte
        (.inl reads), rfl, rfl⟩
    stores_apart := fun g i op issued byte stores => V.sums_apart g i op issued byte (.inr stores)
    cells_apart := fun _ shared => absurd rfl shared
    cells_covered := fun _ shared => absurd rfl shared
    global_covered := fun byte single => V.global_covered byte single.1 }

end Plan

end AMDGPU
