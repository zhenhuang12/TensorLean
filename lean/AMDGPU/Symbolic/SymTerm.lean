import AMDGPU.Semantics.Wave
import AMDGPU.Symbolic.Log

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
inductive BinOp | add | mul | and | or | shl | shr | xor | sub | sar
  deriving DecidableEq, Repr

/-- Operations on 64-bit pairs. Shifts use six bits. -/
inductive WideOp | add | shl | shr | sar
  deriving DecidableEq, Repr

/-- The parts of `a * b + c`, computed with 65 bits. -/
inductive MadPart | low | high | carry
  deriving DecidableEq, Repr

/-- Mathematical functions that the compiler builds from several instructions. The step never adds
one. `Term.readMath` puts them in place of the instructions, bit for bit. -/
inductive MathOp
  /-- `e ^ x` as `2 ^ (x * log₂ e)`. -/
  | exp
  /-- `log₂ x`, where an operand below the normal range is scaled by `2 ^ 32` first. -/
  | log2
  /-- `ln x`, as `log₂ x * ln 2`. -/
  | log
  /-- `ln x + m`, from `log₂ x + m * log₂ e`. -/
  | logAdd
  /-- The quotient of the first operand by the second, through a refined reciprocal. -/
  | quotient
  deriving DecidableEq, Repr

/-- Integer division, towards zero for signed operands. The step never adds one. `Term.readDivision` puts
it in place of the shifts that the compiler emits. -/
inductive DivOp | quotient | remainder
  deriving DecidableEq, Repr

/-- Operations that act on each lane alone. From `vop1` on they are instruction operations without
a form of their own here. -/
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
  | fadd (target : AMDGPU.Target)
  | fmul (target : AMDGPU.Target)
  | ffma (target : AMDGPU.Target)
  /-- The operand with its sign bit flipped, up to the bits of a NaN. -/
  | neg (target : AMDGPU.Target)
  /-- The operand restricted to [0, 1]. -/
  | clamp
  /-- The last operand is the 64-bit addend, given by its halves. -/
  | mad (part : MadPart)
  /-- `mad` for signed factors. -/
  | madSigned (part : MadPart)
  /-- The sum or difference with a carry in, which is not 0 where it is set. With `out` it is 1 where
  the operation carries out. -/
  | addCarry (subtract out : Bool)
  /-- The lowest one bit of a 64-bit value, or -1. -/
  | firstOne
  /-- The register after an 8- or 16-bit load, from the loaded word and the register before. -/
  | narrow (form : NarrowLoad)
  | vop1 (op : VOp1)
  | vop2 (op : VOp2)
  | vop3 (op : VOp3)
  | sop2 (op : SOp2)
  /-- `SCC` after a scalar operation, from its operands and the old `SCC`. -/
  | carry (op : SOp2)
  | fop1 (target : AMDGPU.Target) (op : FOp1)
  | fop2 (target : AMDGPU.Target) (op : FOp2)
  | fop3 (target : AMDGPU.Target) (op : FOp3)
  /-- 1 where the comparison holds. -/
  | vcmp (op : VCmp)
  | scmp (op : SCmp)
  | approx (target : AMDGPU.Target) (op : ApproxOp)
  | divScale (target : AMDGPU.Target)
  /-- 1 where `divScale` sets its mask. -/
  | divScaled (target : AMDGPU.Target)
  /-- The first operand is the lane's bit of `VCC`. -/
  | divFmas (target : AMDGPU.Target)
  | divFixup (target : AMDGPU.Target)
  | math (target : AMDGPU.Target) (op : MathOp)
  /-- Division of signed integers. -/
  | divide (op : DivOp)
  /-- An operation on parts of its operands, put in a part of the register. -/
  | sdwa (op : VOp2) (partA : Select) (signedA : Bool) (partB : Select) (signedB : Bool) (place : Select)
  /-- The register after a conversion of two binary32 values to FP8, from the register before, the
  values and the scale if there is one. -/
  | packFp8 (target : AMDGPU.Target) (clamp upper : Bool)
  /-- An operation with binary32 denormals flushed. It always takes three operands. -/
  | flushed (target : AMDGPU.Target) (op : FlushOp)
  | flushScale (target : AMDGPU.Target)
  /-- 1 where `flushScale` sets its mask. -/
  | flushScaled (target : AMDGPU.Target)
  /-- The first operand is the lane's bit of `VCC`. -/
  | flushFmas (target : AMDGPU.Target)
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
  /-- `V_MBCNT`: the one bits of the first operand that belong to lower lanes, plus the second. -/
  | lowerLanes (upper : Bool)
  /-- The upper half of the first flat address of LDS. -/
  | sharedBase (target : AMDGPU.Target)
  /-- One half of the mask of the lanes where the operand is not 0. -/
  | mask (high : Bool)
  /-- The operand in the lane that `select` names, or 0 where there is none or the mask disables it. -/
  | dpp (select : Dpp)
  /-- `dpp` with every lane enabled. -/
  | permute (select : Dpp)
  /-- The operand in the first lane of the mask, or in lane 0 for an empty mask. -/
  | firstLane
  | atLane (lane : Fin 64)
  /-- The second operand in the lane that the low six bits of the first one name. -/
  | pickLane
  /-- The operand in the lane 32 further on. -/
  | swapHalves
  /-- The last operand in the lane whose number is a quarter of the third operand plus `delta`, or 0
  where the mask disables that lane. -/
  | fetch (delta : Nat)
  /-- Register `reg` of a matrix product. The operands are the registers of `A`, those of `B` and
  the addend of this register. -/
  | mfma (target : AMDGPU.Target) (shape : MfmaShape) (reg : Nat)
  /-- `mfma` for the formats of `Instr.matrix`. -/
  | matrix (target : AMDGPU.Target) (form : MatrixForm) (reg : Nat)
  /-- A global word at a 64-bit base, given by its halves, plus an offset and `delta`.
  `final` reads the memory after the program. -/
  | readGlobal (final : Bool) (delta : Nat)
  /-- `readGlobal` for an offset below the last operand, else 0. -/
  | readBuffer (final : Bool) (delta : Nat)
  /-- An LDS word in a barrier interval, counted from the start of the symbolic run. -/
  | readLds (interval delta : Nat)
  /-- One register of a transposed LDS load. -/
  | readTransposed (target : AMDGPU.Target) (interval delta : Nat) (upper : Bool)
  /-- One register of a transposed LDS load of bytes. -/
  | readBytes (target : AMDGPU.Target) (interval delta : Nat) (upper : Bool)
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
  /-- Global memory after the program. -/
  final : Memory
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
  | .xor, a, b => a ^^^ b
  | .sub, a, b => a - b
  | .sar, a, b => a.sshiftRight (b.toNat % 32)

def WideOp.eval : WideOp → BitVec 64 → BitVec 64 → BitVec 64
  | .add, a, b => a + b
  | .shl, a, b => a <<< (b.toNat % 64)
  | .shr, a, b => a >>> (b.toNat % 64)
  | .sar, a, b => a.sshiftRight (b.toNat % 64)

/-- The 64-bit value of two halves. -/
def pair (low high : Word) : BitVec 64 := high ++ low

def half (high : Bool) (value : BitVec 64) : Word :=
  value.extractLsb' (if high then 32 else 0) 32

def MadPart.eval (part : MadPart) (a b c0 c1 : Word) : Word :=
  let sum : BitVec 65 := a.setWidth 65 * b.setWidth 65 + (c1 ++ c0).setWidth 65
  match part with
  | .low => sum.extractLsb' 0 32
  | .high => sum.extractLsb' 32 32
  | .carry => flag sum.msb

/-- `MadPart.eval` for signed factors. -/
def MadPart.evalSigned (part : MadPart) (a b c0 c1 : Word) : Word :=
  match part with
  | .low => half false (Lowering.Ops.madI64I32 a b (pair c0 c1))
  | .high => half true (Lowering.Ops.madI64I32 a b (pair c0 c1))
  | .carry => flag (Lowering.Ops.madI64Carry a b (pair c0 c1))

def addCarryValue (subtract out : Bool) (a b : Word) (carry : Bool) : Word :=
  let result := (if subtract then Lowering.Ops.subbU32 else Lowering.Ops.addcU32) a b carry
  if out then flag result.2 else result.1

/-- The binary32 values next to `log₂ e` and `ln 2`. -/
def log2eCode : Word := 0x3fb8aa3b
def ln2Code : Word := 0x3f317218

/-- `log₂ x` as compiled. -/
def log2Sequence (target : AMDGPU.Target) (x : Word) : Word :=
  let small := F32.less x 0x00800000
  F32.add target (ApproxOp.log.eval target (F32.ldexp target x (if small then 32 else 0)))
    (F32.negate target (if small then 0x42000000 else 0))

/-- `x / y` as compiled. -/
def quotientSequence (target : AMDGPU.Target) (x y : Word) : Word :=
  let scaledY := (F32.divScale target y y x).1
  let scaledX := (F32.divScale target x y x).1
  let estimate := ApproxOp.rcp.eval target scaledY
  let reciprocal := F32.fma target (F32.fma target (F32.negate target scaledY) estimate 0x3f800000) estimate estimate
  let quotient := F32.mul target scaledX reciprocal
  let refined := F32.fma target (F32.fma target (F32.negate target scaledY) quotient scaledX) reciprocal quotient
  let rest := F32.fma target (F32.negate target scaledY) refined scaledX
  F32.divFixup target (F32.divFmas target (F32.divScale target x y x).2 rest reciprocal refined) y x

def DivOp.eval : DivOp → Word → Word → Word
  | .quotient => BitVec.sdiv
  | .remainder => BitVec.srem

def MathOp.eval (target : AMDGPU.Target) : MathOp → List Word → Word
  | .exp, [x] => ApproxOp.exp.eval target (F32.mul target log2eCode x)
  | .log2, [x] => log2Sequence target x
  | .log, [x] => F32.mul target ln2Code (log2Sequence target x)
  | .logAdd, [x, m] => F32.mul target ln2Code (F32.fma target log2eCode m (log2Sequence target x))
  | .quotient, [x, y] => quotientSequence target x y
  | _, _ => 0

/-- `V_DIV_SCALE_F32` with binary32 denormals flushed. -/
def flushScaleValue (target : AMDGPU.Target) (value denominator numerator : Word) : Word × Bool :=
  F32.flushDivision target .divScale [value, denominator, numerator]
    (F32.divScale target value denominator numerator)

/-- `V_DIV_FMAS_F32` with binary32 denormals flushed. -/
def flushFmasValue (target : AMDGPU.Target) (scale : Bool) (a b c : Word) : Word :=
  (F32.flushDivision target (.divFmas scale) [a, b, c] (F32.divFmas target scale a b c, false)).1

def packFp8Value (target : AMDGPU.Target) (clamp upper : Bool) (scale : Option Word) (old a b : Word) : Word :=
  let half : Half := Fp8.ofF32 target clamp scale b ++ Fp8.ofF32 target clamp scale a
  if upper then half ++ old.extractLsb' 0 16 else old.extractLsb' 16 16 ++ half

/-- An operation applied to the wrong number of operands gives 0. The step never builds one. -/
def LaneOp.eval : LaneOp → List Word → Word
  | .bin op, [a, b] => op.eval a b
  | .reverse, [a] => a.reverse
  | .eq, [a, b] => flag (a == b)
  | .slt, [a, b] => flag (a.slt b)
  | .nonzero, [a] => flag (a != 0)
  | .select, [c, a, b] => if c = 0 then b else a
  | .wide op high, [a0, a1, b0, b1] => half high (op.eval (pair a0 a1) (pair b0 b1))
  | .fadd target, [a, b] => F32.add target a b
  | .fmul target, [a, b] => F32.mul target a b
  | .ffma target, [a, b, c] => F32.fma target a b c
  | .neg target, [a] => F32.negate target a
  | .clamp, [a] => F32.clamp a
  | .mad part, [a, b, c0, c1] => part.eval a b c0 c1
  | .madSigned part, [a, b, c0, c1] => part.evalSigned a b c0 c1
  | .addCarry subtract out, [a, b, c] => addCarryValue subtract out a b (c != 0)
  | .firstOne, [low, high] => Lowering.Ops.sFf1I32B64 (pair low high)
  | .narrow form, [bits, old] => form.value bits old
  | .vop1 op, [a] => op.eval a
  | .vop2 op, [a, b] => op.eval a b
  | .vop3 op, [a, b, c] => op.eval a b c
  | .sop2 op, [a, b] => op.eval a b
  | .carry op, [a, b, c] => flag (op.carry a b (c != 0))
  | .fop1 target op, [a] => op.eval target a
  | .fop2 target op, [a, b] => op.eval target a b
  | .fop3 target op, [a, b, c] => op.eval target a b c
  | .vcmp op, [a, b] => flag (op.eval a b)
  | .scmp op, [a, b] => flag (op.eval a b)
  | .approx target op, [a] => op.eval target a
  | .divScale target, [a, b, c] => (F32.divScale target a b c).1
  | .divScaled target, [a, b, c] => flag (F32.divScale target a b c).2
  | .divFmas target, [s, a, b, c] => F32.divFmas target (s != 0) a b c
  | .divFixup target, [a, b, c] => F32.divFixup target a b c
  | .math target op, args => op.eval target args
  | .divide op, [a, b] => op.eval a b
  | .sdwa op partA signedA partB signedB place, [a, b] =>
    place.put (op.eval (partA.read signedA a) (partB.read signedB b))
  | .packFp8 target clamped upper, [old, a, b] => packFp8Value target clamped upper none old a b
  | .packFp8 target clamped upper, [old, a, b, scale] => packFp8Value target clamped upper (some scale) old a b
  | .flushed target op, [a, b, c] => op.eval target a b c
  | .flushScale target, [a, b, c] => (flushScaleValue target a b c).1
  | .flushScaled target, [a, b, c] => flag (flushScaleValue target a b c).2
  | .flushFmas target, [s, a, b, c] => flushFmasValue target (s != 0) a b c
  | _, _ => 0

def maskOf (low high : Word) : Lanes Bool :=
  Vector.ofFn fun lane => (pair low high).getLsbD lane

def firstActive (mask : Lanes Bool) : Fin 64 :=
  ((List.finRange 64).find? fun lane => mask[lane]).getD 0

/-- Operand `index` as a register, or zeros where there is none. -/
def operand (args : List LaneWord) (index : Nat) : Lanes Word :=
  match args[index]? with
  | some value => Vector.ofFn value
  | none => Vector.replicate 64 0

/-- The `count` operands from `first` on as the registers of a factor. -/
def factorRegs (args : List LaneWord) (first count index : Nat) : Lanes Word :=
  if index < count then operand args (first + index) else Vector.replicate 64 0

def mfmaValue (target : AMDGPU.Target) (shape : MfmaShape) (reg : Nat) (args : List LaneWord) :
    Lanes Word :=
  shape.result (device target).dot (factorRegs args 0 shape.inputRegs)
    (factorRegs args shape.inputRegs shape.inputRegs)
    (fun _ => operand args (2 * shape.inputRegs)) reg

def matrixValue (target : AMDGPU.Target) (form : MatrixForm) (reg : Nat) (args : List LaneWord) :
    Lanes Word :=
  form.result ((if form.clamp then (device target).clampedMatrix else (device target).matrix) form.format)
    (factorRegs args 0 form.inputRegs) (factorRegs args form.inputRegs form.inputRegs)
    (fun _ => operand args (2 * form.inputRegs)) reg

/-- Global memory before or after the program. -/
def Env.globalAt (env : Env) (final : Bool) : Memory := if final then env.final else env.global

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
  | .lowerLanes upper, [a, b] => fun lane =>
    Lowering.Ops.mbcntU32B32 upper lane.val (a lane) (b lane)
  | .sharedBase target, [] => fun _ => (device target).sharedBase
  | .mask high, [a] => fun _ => half high (BitVec.ofFnLE fun lane : Fin 64 => a lane != 0)
  | .dpp select, [low, high, a] => fun lane =>
    if select.inRange lane && (maskOf (low lane) (high lane))[select.source lane] then
      a (select.source lane)
    else 0
  | .permute select, [a] => fun lane => if select.inRange lane then a (select.source lane) else 0
  | .firstLane, [low, high, a] => fun lane => a (firstActive (maskOf (low lane) (high lane)))
  | .atLane k, [a] => fun _ => a k
  | .pickLane, [index, a] => fun lane => a (Fin.ofNat 64 (index lane).toNat)
  | .swapHalves, [a] => fun lane => a (Fin.ofNat 64 (lane.val + 32))
  | .fetch delta, [low, high, address, a] => fun lane =>
    let source := Fin.ofNat 64 (((address lane).toNat + delta) / 4)
    if (maskOf (low lane) (high lane))[source] then a source else 0
  | .mfma target shape reg, args => fun lane => (mfmaValue target shape reg args)[lane]
  | .matrix target form reg, args => fun lane => (matrixValue target form reg args)[lane]
  | .readGlobal final delta, [low, high, offset] => fun lane =>
    (env.globalAt final).read ((pair (low lane) (high lane)).toNat + (offset lane).toNat + delta)
  | .readBuffer final delta, [low, high, offset, records] => fun lane =>
    if (offset lane).toNat + delta < (records lane).toNat then
      (env.globalAt final).read ((pair (low lane) (high lane)).toNat + (offset lane).toNat + delta)
    else 0
  | .readLds interval delta, [offset] => fun lane =>
    (env.lds (env.start + interval)).read ((offset lane).toNat + delta)
  | .readTransposed target interval delta upper, [offset] => fun lane =>
    (Pending.transposed (env.lds (env.start + interval))
      (Vector.ofFn fun lane => (offset lane).toNat + delta) (device target).transpose16 upper)[lane]
  | .readBytes target interval delta upper, [offset] => fun lane =>
    (ByteLoad.register ⟨0, Vector.ofFn fun lane => (offset lane).toNat + delta, (device target).transpose8⟩
      (env.lds (env.start + interval)) upper)[lane]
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
  nodes : Log Node
  deriving DecidableEq, Repr

namespace Graph

def empty : Graph := ⟨0, .empty⟩

def get (G : Graph) (id : Id) : Option Node :=
  force id fun id => bif id.blt G.size then G.nodes.get id else none

def push (G : Graph) (op : Op) (args : List Id) : Graph × Id :=
  force G.size fun size => (⟨size + 1, G.nodes.push size ⟨op, args⟩⟩, size)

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
