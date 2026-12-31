import AMDGPU.Reconstruct.Commute
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
A plan describes one program run wave by wave, each in program order with loads completing at
once. It fixes the memory every barrier interval starts with and which wave owns each written
byte. `Plan.Valid` lists the checks. `AMDGPU.Reconstruct.Schedule` proves that they determine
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

/-- A wave between two instructions, with every load already in its registers. -/
structure Point where
  regs : Regs
  pc : Nat
  interval : Nat := 0
  /-- Operations no wait has covered yet. -/
  vm : List Pending := []
  lgkm : List Pending := []
  issued : List Pending := []
  /-- Operations issued since the last barrier. -/
  recent : List Pending := []
  finished : Bool := false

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

/-- Reads see bytes no wave writes in this interval. Writes are owned and leave the planned value. -/
structure OpValid (access : Access) (g : Group) (i : Fin waves) (interval : Nat) (op : Pending) :
    Prop where
  allowed : op.Allowed access
  reads : ∀ entry ∈ op.reads, ∀ k < 4, P.Free g interval entry.1 (entry.2 + k) ∧
    P.target g interval entry.1 (entry.2 + k) = P.view g interval entry.1 (entry.2 + k)
  stores : ∀ space, ∀ entry ∈ op.stores space, ∀ k < 4,
    P.Owned g i interval space (entry.1 + k) ∧
    P.target g interval space (entry.1 + k) = wordByte entry.2 k

/-- The most operations a wait can leave outstanding. -/
def kept (limit : Option Nat) (ops : List Pending) : List Pending :=
  match limit with
  | none => ops
  | some count => ops.drop (ops.length - count)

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
        regs := x.regs.setAll (op.regWrites (P.view g x.interval)), pc := x.pc + size
        vm := x.vm ++ [op], issued := op :: x.issued, recent := op :: x.recent }
  | lgkm {instr size op} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .memory .lgkm op)
      (valid : P.OpValid access g i x.interval op) :
      Next program access g i x { x with
        regs := x.regs.setAll (op.regWrites (P.view g x.interval)), pc := x.pc + size
        lgkm := x.lgkm ++ [op], issued := op :: x.issued, recent := op :: x.recent }
  | wait {instr size vm lgkm} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .wait vm lgkm) :
      Next program access g i x { x with
        pc := x.pc + size
        vm := kept vm x.vm
        lgkm := if lgkm then [] else x.lgkm }
  /-- Global memory operations may stay outstanding across a barrier. -/
  | barrier {instr size} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (effect : instr.effect x.regs (x.pc + size) = .barrier) (settled : x.lgkm = [])
      (carried : ∀ op ∈ x.vm, op.space = .global) :
      Next program access g i x { x with
        pc := x.pc + size, interval := x.interval + 1, recent := [] }
  | exit {instr size} (active : x.finished = false)
      (fetch : program x.pc = some (instr, size))
      (clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false)
      (effect : instr.effect x.regs (x.pc + size) = .exit) :
      Next program access g i x { x with vm := [], lgkm := [], finished := true }

/-- An operation in the list stores to this byte. -/
def Covers (ops : List Pending) (space : Space) (byte : Nat) : Prop :=
  ∃ op ∈ ops, ∃ entry ∈ op.stores space, entry.1 ≤ byte ∧ byte < entry.1 + 4

/-- The points each wave passes, from its launch state to its end. -/
structure Path (Group : Type) (waves : Nat) where
  point : Group → Fin waves → Nat → Point
  length : Group → Fin waves → Nat
  barriers : Group → Nat

structure Valid (program : Program) (access : Access) (start : Machine Group waves)
    (path : Path Group waves) : Prop where
  waves_start : ∀ g i, start.wave g i = { regs := (path.point g i 0).regs, pc := (path.point g i 0).pc }
  points_start : ∀ g i, path.point g i 0 =
    { regs := (path.point g i 0).regs, pc := (path.point g i 0).pc }
  global_start : P.globalStart = start.global
  lds_start : ∀ g, P.ldsAt g 0 = start.lds g
  next : ∀ g i n, n < path.length g i →
    P.Next program access g i (path.point g i n) (path.point g i (n + 1))
  finished : ∀ g i, (path.point g i (path.length g i)).finished = true
  /-- All waves of a workgroup pass the same number of barriers. -/
  barriers : ∀ g i, (path.point g i (path.length g i)).interval = path.barriers g
  /-- Nothing was overwritten before launch. -/
  stale_start : ∀ byte value, ¬start.stale byte value := by exact fun _ _ h => h
  /-- Bytes that change are written. -/
  global_covered : ∀ byte, P.globalEnd byte = P.globalStart byte ∨
    ∃ g i, Covers (path.point g i (path.length g i)).issued .global byte
  lds_covered : ∀ g interval, interval < path.barriers g → ∀ byte,
    P.ldsAt g (interval + 1) byte = P.ldsAt g interval byte ∨
    ∃ i n, n < path.length g i ∧ (path.point g i n).interval = interval ∧
      (path.point g i (n + 1)).interval = interval + 1 ∧
      Covers (path.point g i n).recent .lds byte

end Plan

end AMDGPU
