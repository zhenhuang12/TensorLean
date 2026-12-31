import AMDGPU.Semantics.Wave
import AMDGPU.Symbolic.Stack

/-!
Symbolic terms of a wave. A term stands for one 32-bit word in each of the 64 lanes. A scalar
register holds a term with the same word in every lane, a condition is 0 or 1, and a 64-bit value
is a pair of terms. Terms are stored in a `Graph`, where every node names its operands by index, so
a shared subterm is stored and rewritten once.
-/

namespace AMDGPU.Symbolic

abbrev Id := Nat

/-- What a term stands for. -/
abbrev LaneWord := Fin 64 → Word

def flag (value : Bool) : Word := if value then 1 else 0

/-- Word operations that the scalar and the vector unit share. Shifts use five bits. -/
inductive BinOp | add | mul | and | or | shl | shr
  deriving DecidableEq, Repr

/-- Operations on 64-bit pairs. Shifts use six bits. -/
inductive WideOp | add | shl | shr
  deriving DecidableEq, Repr

/-- Operations that act on each lane alone. The last five are instruction operations without a
form of their own here. -/
inductive LaneOp where
  | bin (op : BinOp)
  | reverse
  /-- 1 where the operands are equal. -/
  | eq
  /-- 1 where the first operand is less than the second as signed integers. -/
  | slt
  /-- 1 where the operand is not 0. -/
  | nonzero
  /-- The second operand where the first is not 0, else the third. -/
  | select
  /-- One half of a 64-bit operation. The operands are the low and high halves of both sides. -/
  | wide (op : WideOp) (high : Bool)
  | fadd | fmul | ffma
  | vop1 (op : VOp1)
  | vop2 (op : VOp2)
  | vop3 (op : VOp3)
  | sop2 (op : SOp2)
  /-- `SCC` after a scalar operation, from its operands and the old `SCC`. -/
  | carry (op : SOp2)
  deriving DecidableEq, Repr

inductive Op where
  /-- A constant below `2 ^ 32`. -/
  | const (value : Nat)
  | lane
  /-- Registers of the launch state. -/
  | sgpr (index : SReg)
  | vgpr (index : VReg)
  | scc
  /-- A free symbol with one value for the wave, for launch parameters, workgroup and wave ids and
  values that a loop carries. -/
  | param (index : Nat)
  /-- A free symbol with a value in each lane. -/
  | laneParam (index : Nat)
  | lanes (op : LaneOp)
  /-- The lane's bit of a 64-bit mask, given by its halves. -/
  | laneBit
  /-- One half of the mask of the lanes where the operand is not 0. -/
  | mask (high : Bool)
  /-- The operand in the lane that `select` names, or 0 where the mask disables that lane. -/
  | dpp (select : Dpp)
  /-- `dpp` with every lane enabled. -/
  | permute (select : Dpp)
  /-- The operand in the first lane of the mask, or in lane 0 for an empty mask. -/
  | firstLane
  | atLane (lane : Fin 64)
  /-- A global word at a 64-bit base, given by its halves, plus an offset and `delta`. -/
  | readGlobal (delta : Nat)
  /-- `readGlobal` for an offset below the last operand, else 0. -/
  | readBuffer (delta : Nat)
  /-- An LDS word in a barrier interval, counted from the start of the symbolic run. -/
  | readLds (interval delta : Nat)
  deriving DecidableEq, Repr

structure Node where
  op : Op
  args : List Id
  deriving DecidableEq, Repr

/-- The values of the symbols. -/
structure Env where
  regs : Regs
  param : Nat → Word
  laneParam : Nat → LaneWord
  global : Memory
  lds : Nat → Memory
  /-- The barrier interval in which the symbolic run starts. -/
  start : Nat

def BinOp.eval : BinOp → Word → Word → Word
  | .add, a, b => a + b
  | .mul, a, b => a * b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .shl, a, b => a <<< (b.toNat % 32)
  | .shr, a, b => a >>> (b.toNat % 32)

def WideOp.eval : WideOp → BitVec 64 → BitVec 64 → BitVec 64
  | .add, a, b => a + b
  | .shl, a, b => a <<< (b.toNat % 64)
  | .shr, a, b => a >>> (b.toNat % 64)

/-- The 64-bit value of two halves. -/
def pair (low high : Word) : BitVec 64 := high ++ low

def half (high : Bool) (value : BitVec 64) : Word :=
  value.extractLsb' (if high then 32 else 0) 32

/-- An operation applied to the wrong number of operands gives 0. The step never builds one. -/
def LaneOp.eval : LaneOp → List Word → Word
  | .bin op, [a, b] => op.eval a b
  | .reverse, [a] => a.reverse
  | .eq, [a, b] => flag (a == b)
  | .slt, [a, b] => flag (a.slt b)
  | .nonzero, [a] => flag (a != 0)
  | .select, [c, a, b] => if c = 0 then b else a
  | .wide op high, [a0, a1, b0, b1] => half high (op.eval (pair a0 a1) (pair b0 b1))
  | .fadd, [a, b] => F32.add a b
  | .fmul, [a, b] => F32.mul a b
  | .ffma, [a, b, c] => F32.fma a b c
  | .vop1 op, [a] => op.eval a
  | .vop2 op, [a, b] => op.eval a b
  | .vop3 op, [a, b, c] => op.eval a b c
  | .sop2 op, [a, b] => op.eval a b
  | .carry op, [a, b, c] => flag (op.carry a b (c != 0))
  | _, _ => 0

def maskOf (low high : Word) : Lanes Bool :=
  Vector.ofFn fun lane => (pair low high).getLsbD lane

def firstActive (mask : Lanes Bool) : Fin 64 :=
  ((List.finRange 64).find? fun lane => mask[lane]).getD 0

def Op.eval (env : Env) : Op → List LaneWord → LaneWord
  | .const value, [] => fun _ => BitVec.ofNat 32 value
  | .lane, [] => fun lane => BitVec.ofNat 32 lane
  | .sgpr index, [] => fun _ => env.regs.sgpr index
  | .vgpr index, [] => fun lane => (env.regs.vgpr index)[lane]
  | .scc, [] => fun _ => flag env.regs.scc
  | .param index, [] => fun _ => env.param index
  | .laneParam index, [] => env.laneParam index
  | .lanes op, args => fun lane => op.eval (args.map (· lane))
  | .laneBit, [low, high] => fun lane => flag (maskOf (low lane) (high lane))[lane]
  | .mask high, [a] => fun _ => half high (BitVec.ofFnLE fun lane : Fin 64 => a lane != 0)
  | .dpp select, [low, high, a] => fun lane =>
    if (maskOf (low lane) (high lane))[select.source lane] then a (select.source lane) else 0
  | .permute select, [a] => fun lane => a (select.source lane)
  | .firstLane, [low, high, a] => fun lane => a (firstActive (maskOf (low lane) (high lane)))
  | .atLane k, [a] => fun _ => a k
  | .readGlobal delta, [low, high, offset] => fun lane =>
    env.global.read ((pair (low lane) (high lane)).toNat + (offset lane).toNat + delta)
  | .readBuffer delta, [low, high, offset, records] => fun lane =>
    if (offset lane).toNat + delta < (records lane).toNat then
      env.global.read ((pair (low lane) (high lane)).toNat + (offset lane).toNat + delta)
    else 0
  | .readLds interval delta, [offset] => fun lane =>
    (env.lds (env.start + interval)).read ((offset lane).toNat + delta)
  | _, _ => fun _ => 0

/-- A term as a tree. `ref` is a node of a graph. -/
inductive Term where
  | ref (id : Id)
  | app0 (op : Op)
  | app1 (op : Op) (a : Term)
  | app2 (op : Op) (a b : Term)
  | app3 (op : Op) (a b c : Term)
  | app4 (op : Op) (a b c d : Term)
  deriving DecidableEq, Repr

def Term.eval (env : Env) (refs : Id → LaneWord) : Term → LaneWord
  | .ref id => refs id
  | .app0 op => op.eval env []
  | .app1 op a => op.eval env [a.eval env refs]
  | .app2 op a b => op.eval env [a.eval env refs, b.eval env refs]
  | .app3 op a b c => op.eval env [a.eval env refs, b.eval env refs, c.eval env refs]
  | .app4 op a b c d =>
    op.eval env [a.eval env refs, b.eval env refs, c.eval env refs, d.eval env refs]

/-- Nodes in the order they were added. The operands of a node come before it. -/
structure Graph where
  size : Nat
  /-- The nodes, the last one first. -/
  nodes : Stack Node
  deriving DecidableEq, Repr

namespace Graph

def empty : Graph := ⟨0, .empty⟩

def get (G : Graph) (id : Id) : Option Node :=
  bif id.blt G.size then G.nodes.get (G.size - 1 - id) else none

def push (G : Graph) (op : Op) (args : List Id) : Graph × Id :=
  (⟨G.size + 1, G.nodes.push ⟨op, args⟩⟩, G.size)

/-- What a node stands for. -/
def value (env : Env) (G : Graph) (id : Id) : LaneWord :=
  match G.get id with
  | none => fun _ => 0
  | some node => node.op.eval env (node.args.map fun arg =>
      if _ : arg < id then G.value env arg else fun _ => 0)
termination_by id

def const? (G : Graph) (id : Id) : Option Nat :=
  match G.get id with
  | some ⟨.const value, []⟩ => some value
  | _ => none

/-- The tree below a node to a given depth. -/
def term (G : Graph) : (depth : Nat) → Id → Term
  | 0, id => .ref id
  | depth + 1, id =>
    match G.get id with
    | some ⟨op, []⟩ => .app0 op
    | some ⟨op, [a]⟩ => .app1 op (G.term depth a)
    | some ⟨op, [a, b]⟩ => .app2 op (G.term depth a) (G.term depth b)
    | some ⟨op, [a, b, c]⟩ => .app3 op (G.term depth a) (G.term depth b) (G.term depth c)
    | some ⟨op, [a, b, c, d]⟩ =>
      .app4 op (G.term depth a) (G.term depth b) (G.term depth c) (G.term depth d)
    | _ => .ref id

end Graph

end AMDGPU.Symbolic
