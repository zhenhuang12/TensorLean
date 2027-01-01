import AMDGPU.Symbolic.Table
import AMDGPU.Symbolic.Simplify.Words
import AMDGPU.Symbolic.Simplify.Bits
import AMDGPU.Symbolic.Simplify.Lanes

/-!
Symbolic registers and the symbolic effect of one instruction.

To add an instruction, give its case in `effect` and its case in `MetaTheory.EffectSound.effect_sound`.
A new operation of an existing instruction shape needs neither: `vop1`, `vop2`, `vop3`, `sop2`,
`fop2`, `fop3`, `vcmp`, `scmp` and `approx` fall back to a term that applies the operation of the
semantics.
-/

namespace AMDGPU.Symbolic

/-- A term for every register. A register without an entry holds its launch value. -/
structure SymRegs where
  graph : Graph := .empty
  sgpr : Table Id := .empty
  vgpr : Table Id := .empty
  scc : Option Id := none
  /-- Nodes that are likely to be needed again, by `shareKey`. An entry is checked when it is used,
  so nothing depends on this table being right. -/
  shared : Table Id := .empty
  deriving DecidableEq, Repr

/-- Whether an operand is a constant, or a sum with one where a constant of a sum can move. -/
def movable (G : Graph) (op : BinOp) (a b : Id) : Bool :=
  let sum (id : Id) : Bool :=
    match G.get id with
    | some ⟨.const _, _⟩ => true
    | some ⟨.lanes (.bin .add), [_, y]⟩ => decide (op = .add) && (G.const? y).isSome
    | _ => false
  sum b || sum a

/-- Whether a rule for an integer operation can apply. Where `movable` fails, only those of `.or` and
`.sar` can. -/
def mayRewrite (G : Graph) (op : BinOp) (args : List Id) : Bool :=
  match op, args with
  | .or, _ | .sar, _ => true
  | _, [a, b] => movable G op a b
  | _, _ => false

def binRules (op : BinOp) : Rule := fun G op' args =>
  bif mayRewrite G op args then
    firstMatch G op' args (Simplify.wordRules (.bin op) ++ Simplify.bitRules)
  else none

/-- The rules to try for an operation, in order. -/
def rules : Op → List Rule
  | .lanes (.bin op) => [binRules op]
  | .lanes op => Simplify.wordRules op
  | .laneBit | .dpp _ | .permute _ | .firstLane | .atLane _ | .pickLane => Simplify.laneRules
  | _ => []

/-- How many rewrites may follow from adding one node. -/
def rewriteDepth : Nat := 12

/-- A computation that reads and extends symbolic registers. -/
def SymM (α : Type) := SymRegs → SymRegs × α

namespace SymM

variable {α β : Type}

protected def pure (value : α) : SymM α := fun S => (S, value)

protected def bind (first : SymM α) (next : α → SymM β) : SymM β := fun S =>
  match first S with
  -- Taking the record apart keeps the kernel from computing its fields again in every later step.
  | (⟨graph, sgpr, vgpr, scc, shared⟩, value) => next value ⟨graph, sgpr, vgpr, scc, shared⟩

instance : Monad SymM where
  pure := SymM.pure
  bind := SymM.bind

end SymM

/-- The operations that `node` shares: constants, with the last one of each remainder, and lane masks,
with the last one of each low half. -/
def shareKey : Op → List Id → Option Nat
  | .const value, _ => some (2 * (value % 1024) + 1)
  | .laneBit, [low, _] => some (2 * low + 2)
  | _, _ => none

/-- Whether a node is this operation, which `shareKey` covers. -/
def Graph.holds (G : Graph) (id : Id) (op : Op) (args : List Id) : Bool :=
  match op, args, G.get id with
  | .const value, [], some ⟨.const value', []⟩ => value.beq value'
  | .laneBit, [low, high], some ⟨.laneBit, [low', high']⟩ => low.beq low' && high.beq high'
  | .laneBit, [low, high], some ⟨.const value, []⟩ =>
    value.beq 1 && Simplify.allLanes G low high
  | _, _, _ => false

def newNode (op : Op) (args : List Id) : SymM Id := fun S =>
  match S.graph.build rules rewriteDepth op args with
  | (⟨size, nodes⟩, id) => ({ S with graph := ⟨size, nodes⟩ }, id)

/-- Enter a node in the table of shared nodes. -/
def share (key : Nat) : SymRegs × Id → SymRegs × Id
  | (S, id) => ({ S with shared := S.shared.insert key id }, id)

/-- A node for an operation, simplified by the rules, or an earlier one if it is shared. -/
def node (op : Op) (args : List Id) : SymM Id := fun S =>
  match shareKey op args with
  | none => newNode op args S
  | some key => force key fun key =>
    match S.shared.get key with
    | none => share key (newNode op args S)
    | some id => bif S.graph.holds id op args then (S, id) else share key (newNode op args S)

def lit (value : Word) : SymM Id := node (.const value.toNat) []

def readS (index : SReg) : SymM Id := fun S => force index fun index =>
  match S.sgpr.get index with
  | some id => (S, id)
  | none =>
    match S.graph.push (.sgpr index) [] with
    | (graph, id) => ({ S with graph := graph, sgpr := S.sgpr.insert index id }, id)

def readV (index : VReg) : SymM Id := fun S => force index fun index =>
  match S.vgpr.get index with
  | some id => (S, id)
  | none =>
    match S.graph.push (.vgpr index) [] with
    | (graph, id) => ({ S with graph := graph, vgpr := S.vgpr.insert index id }, id)

def readScc : SymM Id := fun S =>
  match S.scc with
  | some id => (S, id)
  | none =>
    match S.graph.push .scc [] with
    | (graph, id) => ({ S with graph := graph, scc := some id }, id)

def ssrc : SSrc → SymM Id
  | .reg index => readS index
  | .lit value => lit value

/-- The halves of a 64-bit operand, low first. -/
def ssrc64 : SSrc64 → SymM (Id × Id)
  | .reg low => do return (← readS low, ← readS (low + 1))
  | .lit value => do return (← lit (half false value), ← lit (half true value))

def vsrc : VSrc → SymM Id
  | .vgpr index => readV index
  | .scalar source => ssrc source

/-- The halves of `EXEC`. -/
def execMask : SymM (Id × Id) := do return (← readS execReg, ← readS (execReg + 1))

/-- The condition that `EXEC` enables the lane. -/
def active : SymM Id := do
  let (low, high) ← execMask
  node .laneBit [low, high]

/-- A symbolic register write. `mask` is not 0 in the lanes that change. -/
inductive Write where
  | s (dst : SReg) (value : Id)
  | v (dst : VReg) (mask value : Id)
  | scc (value : Id)
  deriving DecidableEq, Repr

/-- The address of a memory operation in each lane, without the constant offset of each word. -/
inductive Address where
  | lds (offset : Id)
  | global (low high offset : Id)
  /-- An address in a raw buffer. It is missing where the offset is not below `records`. -/
  | buffer (low high offset records : Id)
  deriving DecidableEq, Repr

/-- A symbolic memory operation. `low` and `high` are the halves of the lane mask, and each word is a
number of bytes after the address. -/
inductive SymOp where
  | sload (dst : SReg) (low high : Id) (delta count : Nat)
  | vload (dst : VReg) (low high : Id) (address : Address) (deltas : List Nat)
  /-- One access has `words` of the words. -/
  | store (low high : Id) (address : Address) (data : List (Nat × Id)) (words : Nat := 1)
  /-- An 8- or 16-bit load. `old` is the register before it. -/
  | nload (form : NarrowLoad) (dst : VReg) (low high : Id) (address : Address) (delta : Nat) (old : Id)
  /-- Store the lowest 8 or, with `short`, 16 bits. -/
  | nstore (short : Bool) (low high : Id) (address : Address) (delta : Nat) (data : Id)
  /-- Update a global word of each lane with an operation whose order does not matter. -/
  | rmw (kind : Rmw) (low high : Id) (address : Address) (delta : Nat) (data : Id)
  /-- `DS_READ_B64_TR_B16` -/
  | tload (target : AMDGPU.Target) (dst : VReg) (offset : Id) (delta : Nat)
  /-- `DS_READ_B64_TR_B8`. -/
  | bload (target : AMDGPU.Target) (dst : VReg) (offset : Id) (delta : Nat)
  /-- Values that are known when the operation is issued. -/
  | deliver (dst : VReg) (low high : Id) (values : List Id)
  deriving DecidableEq, Repr

inductive Jump where
  | pc (next : Nat)
  /-- Continue at `yes` where the condition is not 0. -/
  | branch (condition : Id) (yes no : Nat)
  deriving DecidableEq, Repr

/-- What an instruction needs so that it does not fault. -/
inductive Check where
  /-- These are the second and fourth words of a raw buffer resource. -/
  | raw (word1 word3 : Id)
  /-- Every lane is active. -/
  | full (low high : Id)
  /-- The address is a multiple of `align` in the active lanes. -/
  | aligned (low high offset : Id) (delta align : Nat)
  deriving DecidableEq, Repr

inductive SymEffect where
  | regs (writes : List Write) (target : Jump) (checks : List Check := [])
  | memory (queue : Queue) (op : SymOp) (checks : List Check := [])
  | wait (vm lgkm : Option Nat)
  | barrier
  | exit
  /-- The instruction faults whatever the registers hold. -/
  | unsupported
  deriving DecidableEq, Repr

set_option match.ignoreUnusedAlts true

/-- The shared form of an operation. An operation without one is applied as it is. -/
def vop1Node (op : VOp1) (a : Id) : SymM Id :=
  match op with
  | .mov => pure a
  | .bfrev => node (.lanes .reverse) [a]
  | op => node (.lanes (.vop1 op)) [a]

def binNode (op : BinOp) (a b : Id) : SymM Id := node (.lanes (.bin op)) [a, b]

def vop2Node (op : VOp2) (a b : Id) : SymM Id :=
  match op with
  | .and => binNode .and a b
  | .or => binNode .or a b
  | .xor => binNode .xor a b
  | .lshlrev => binNode .shl b a
  | .lshrrev => binNode .shr b a
  | .addU32 => binNode .add a b
  | .mulLoU32 => binNode .mul a b
  | .subU32 => binNode .sub a b
  | .ashrrev => binNode .sar b a
  | .mulU24 => do
    let low24 ← lit 0xffffff
    binNode .mul (← binNode .and a low24) (← binNode .and b low24)
  | .andWord1 => do binNode .and (← binNode .shr a (← lit 16)) b
  | op => node (.lanes (.vop2 op)) [a, b]

def vop3Node (op : VOp3) (a b c : Id) : SymM Id :=
  match op with
  | .addLshl => do binNode .shl (← binNode .add a b) c
  | .add3 => do binNode .add (← binNode .add a b) c
  | .xad => do binNode .add (← binNode .xor a b) c
  | .lshlAdd => do binNode .add (← binNode .shl a b) c
  | .lshlOr => do binNode .or (← binNode .shl a b) c
  | .andOr => do binNode .or (← binNode .and a b) c
  | .or3 => do binNode .or (← binNode .or a b) c
  | op => node (.lanes (.vop3 op)) [a, b, c]

def sop2Node (op : SOp2) (a b : Id) : SymM Id :=
  match op with
  | .addI32 => binNode .add a b
  | .subI32 => binNode .sub a b
  | .mulI32 => binNode .mul a b
  | .andB32 => binNode .and a b
  | .lshlB32 => binNode .shl a b
  | .lshrB32 => binNode .shr a b
  | .ashrI32 => binNode .sar a b
  | op => node (.lanes (.sop2 op)) [a, b]

def sop1Node (op : SOp1) (a : Id) : SymM Id :=
  match op with
  | .not => do binNode .xor a (← lit 0xffffffff)
  | .abs => do
    let zero ← lit 0
    node (.lanes .select) [← node (.lanes .slt) [a, zero], ← binNode .sub zero a, a]

/-- The lanes of the rows of 16 that `rows` names. -/
def rowMask (rows : BitVec 4) : BitVec 64 :=
  BitVec.ofFnLE fun lane : Fin 64 => rows.getLsbD (lane.val / 16)

def fop2Op (target : AMDGPU.Target) : FOp2 → LaneOp
  | .add => .fadd target
  | .mul => .fmul target
  | op => .fop2 target op

def fop3Op (target : AMDGPU.Target) : FOp3 → LaneOp
  | .fma => .ffma target
  | op => .fop3 target op

def pk2Op (target : AMDGPU.Target) : PkOp2 → LaneOp
  | .add => .fadd target
  | .mul => .fmul target

/-- Each half of a packed operation with binary32 denormals flushed. -/
def flushPkOp : FlushPk → FlushOp
  | .two .add => .two .add false
  | .two .mul => .two .mul false
  | .fma => .three .fma false

def fsrc (target : AMDGPU.Target) (operand : FSrc) : SymM Id := do
  let value ← vsrc operand.source
  bif operand.negative then node (.lanes (.neg target)) [value] else pure value

/-- Run a computation for each entry of a list. -/
def each {α β : Type} (compute : α → SymM β) : List α → SymM (List β)
  | [] => pure []
  | entry :: rest => do
    let first ← compute entry
    let others ← each compute rest
    pure (first :: others)

/-- Write a condition that holds in each lane as a 64-bit mask. -/
def writeMask (dst : SReg) (condition : Id) : SymM (List Write) := do
  return [.s dst (← node (.mask false) [condition]), .s (dst + 1) (← node (.mask true) [condition])]

/-- `writeMask` for a condition that only counts in active lanes. -/
def writeActiveMask (dst : SReg) (mask condition : Id) : SymM (List Write) := do
  let disabled ← lit 0
  writeMask dst (← node (.lanes .select) [mask, condition, disabled])

/-- Whether a 64-bit value is not 0. -/
def nonzero64 (low high : Id) : SymM Id := do
  node (.lanes .nonzero) [← binNode .or low high]

/-- The address in a raw buffer, and the check of its resource. -/
def bufferAddress (addr : VReg) (resource : SReg) : SymM (Address × Check) := do
  let word0 ← readS resource
  let word1 ← readS (resource + 1)
  let records ← readS (resource + 2)
  let word3 ← readS (resource + 3)
  let addr ← readV addr
  let low16 ← lit 0xffff
  let high ← node (.lanes (.bin .and)) [word1, low16]
  return (.buffer word0 high addr records, .raw word1 word3)

/-- The check of an operation whose first word must be aligned. -/
def alignment (low high offset : Id) (align : Nat) : List Nat → List Check
  | [] => []
  | delta :: _ => [.aligned low high offset delta align]

/-- The sum of a 64-bit value and a constant. -/
def add64 (low high : Id) (value : BitVec 64) : SymM (Id × Id) := do
  if value = 0 then return (low, high)
  else
    let value0 ← lit (half false value)
    let value1 ← lit (half true value)
    let sum0 ← node (.lanes (.wide .add false)) [low, high, value0, value1]
    let sum1 ← node (.lanes (.wide .add true)) [low, high, value0, value1]
    return (sum0, sum1)

/-- Where an instruction accesses memory. -/
structure Place where
  address : Address
  /-- Bytes from the address to the first word. -/
  delta : Nat
  checks : List Check := []

def Address.queue : Address → Queue
  | .lds _ => .lgkm
  | .global .. | .buffer .. => .vm

/-- The place an address operand names. The machine has no rule for flat operations.
Buffers with an offset from a scalar register are not supported yet. -/
def locate : AMDGPU.Address → SymM (Option Place)
  | .buffer addr resource offset => do
    let (address, check) ← bufferAddress addr resource
    return some ⟨address, offset, [check]⟩
  | .lds addr offset => do return some ⟨.lds (← readV addr), offset, []⟩
  | .global addr offset => do
    let low ← readV addr
    let high ← readV (addr + 1)
    let (low, high) ← add64 low high (BitVec.ofInt 64 offset)
    return some ⟨.global low high (← lit 0), 0, []⟩
  | .globalBase base addr offset => do
    let base0 ← readS base
    let base1 ← readS (base + 1)
    let (low, high) ← add64 base0 base1 (BitVec.ofInt 64 offset)
    let addr ← readV addr
    let zero ← lit 0
    let sum0 ← node (.lanes (.wide .add false)) [low, high, addr, zero]
    let sum1 ← node (.lanes (.wide .add true)) [low, high, addr, zero]
    return some ⟨.global sum0 sum1 zero, 0, []⟩
  | .bufferBase .. | .bufferIndex .. | .flat .. => return none

/-- The operand that `AtomicOp.rmw?` combines with the word in memory. -/
def rmwOperand (op : AtomicOp) (data : Id) : SymM Id :=
  match op with
  | .sub => do binNode .sub (← lit 0) data
  | _ => pure data

/-- The carry into a lane, not 0 where it is set. -/
def carryNode : Option SReg → SymM Id
  | none => lit 0
  | some mask => do
    let low ← readS mask
    let high ← readS (mask + 1)
    node .laneBit [low, high]

/-- Register `reg` of the addend of a matrix product. -/
def addendNode (c : VReg ⊕ Word) (reg : Nat) : SymM Id :=
  match c with
  | .inl first => readV (first + reg)
  | .inr value => lit value

/-- The result registers of a matrix product, `op reg` for each. -/
def matrixWrites (op : Nat → Op) (inputRegs outputRegs : Nat) (dst a b : VReg) (c : VReg ⊕ Word) :
    SymM (List Write) := do
  let all ← lit 1
  let factors ← each readV (Instr.block a inputRegs ++ Instr.block b inputRegs)
  each (fun reg => do
    let addend ← addendNode c reg
    let value ← node (op reg) (factors ++ [addend])
    return .v (dst + reg) all value) (List.range outputRegs)

/-- What an instruction does, with the operands it reads as terms. -/
def effect (instr : Instr) (next : Nat) : SymM SymEffect :=
  match instr with
  | .nop _ => return .regs [] (.pc next)
  | .cacheControl _ => return .unsupported
  | .branch offset => return .regs [] (.pc (next + offset).toNat)
  | .endpgm => return .exit
  | .barrier => return .barrier
  | .waitcnt vm lgkm => return .wait vm (if lgkm then some 0 else none)
  | .waitLgkm count => return .wait none (some count)
  | .waitBoth vm lgkm => return .wait (some vm) (some lgkm)
  | .sop1 op dst a => do
    let value ← sop1Node op (← ssrc a)
    return .regs [.s dst value, .scc (← node (.lanes .nonzero) [value])] (.pc next)
  | .saddCarry subtract dst a b => do
    let a ← ssrc a
    let b ← ssrc b
    let scc ← readScc
    let value ← node (.lanes (.addCarry subtract false)) [a, b, scc]
    let carry ← node (.lanes (.addCarry subtract true)) [a, b, scc]
    return .regs [.s dst value, .scc carry] (.pc next)
  | .sshift64 op dst value amount => do
    let (low, high) ← ssrc64 value
    let amount ← ssrc amount
    let zero ← lit 0
    let shifted0 ← node (.lanes (.wide (shift64Op op) false)) [low, high, amount, zero]
    let shifted1 ← node (.lanes (.wide (shift64Op op) true)) [low, high, amount, zero]
    let scc ← nonzero64 shifted0 shifted1
    return .regs [.s dst shifted0, .s (dst + 1) shifted1, .scc scc] (.pc next)
  | .cvtSdwa .. | .vcmpSdwa .. | .cndmaskSign .. | .movDppKeep .. | .fop2Dpp .. | .fmaMix .. | .indexOn ..
  | .movIndexed .. | .sloadOffset .. | .dsPermute ..
  | .saveexec .. | .cndmaskSdwa .. | .vcmp64 .. | .vcmpSign ..
  | .madConst ..
  | .f64 .. | .f64Scale .. | .f64Fmas .. | .cvtF32F64 .. | .cvtF64F32 .. | .vcmpLtF64 .. | .ldsLoad ..
  | .f64Ldexp .. | .cvtIntF64 .. | .cvtF64Int .. | .vcmpF64 .. | .f16 .. | .pkF16 .. | .packBf8 ..
  | .matrixScaled .. | .unpackFp8 .. | .wideAtomic .. =>
    return .unsupported
  | .setMode _ _ _ resolved => return bif resolved then .regs [] (.pc next) else .unsupported
  | .sdwa op dst a b place => do
    let mask ← active
    let first ← vsrc a.source
    let second ← vsrc b.source
    return .regs [.v dst mask (← node (.lanes (.sdwa op a.select a.signed b.select b.signed place))
      [first, second])] (.pc next)
  | .packFp8 target clamp upper dst a b scale => do
    let mask ← active
    let old ← readV dst
    let first ← readV a
    let second ← readV b
    let value ← match scale with
      | none => node (.lanes (.packFp8 target clamp upper)) [old, first, second]
      | some scale => do
        let scale ← vsrc scale
        node (.lanes (.packFp8 target clamp upper)) [old, first, second, scale]
    return .regs [.v dst mask value] (.pc next)
  | .cbranch cond offset => do
    let target := (next + offset).toNat
    match cond with
    | .scc0 => return .regs [] (.branch (← readScc) next target)
    | .scc1 => return .regs [] (.branch (← readScc) target next)
    | .vccz => return .regs [] (.branch (← anyBit vccReg) next target)
    | .vccnz => return .regs [] (.branch (← anyBit vccReg) target next)
    | .execz => return .regs [] (.branch (← anyBit execReg) next target)
    | .execnz => return .regs [] (.branch (← anyBit execReg) target next)
  | .smov dst src => do return .regs [.s dst (← ssrc src)] (.pc next)
  | .smov64 dst src => do
    let (low, high) ← ssrc64 src
    return .regs [.s dst low, .s (dst + 1) high] (.pc next)
  | .sop2 op dst a b => do
    let a ← ssrc a
    let b ← ssrc b
    let scc ← readScc
    let value ← sop2Node op a b
    let carry ← node (.lanes (.carry op)) [a, b, scc]
    return .regs [.s dst value, .scc carry] (.pc next)
  | .sand64 dst a b => do
    let (a0, a1) ← ssrc64 a
    let (b0, b1) ← ssrc64 b
    let low ← binNode .and a0 b0
    let high ← binNode .and a1 b1
    let scc ← nonzero64 low high
    return .regs [.s dst low, .s (dst + 1) high, .scc scc] (.pc next)
  | .sop64 op dst a b => do
    let (a0, a1) ← ssrc64 a
    let (b0, b1) ← ssrc64 b
    let low ← sop64Half op a0 b0
    let high ← sop64Half op a1 b1
    let scc ← nonzero64 low high
    return .regs [.s dst low, .s (dst + 1) high, .scc scc] (.pc next)
  | .scselect64 dst a b => do
    let scc ← readScc
    let (a0, a1) ← ssrc64 a
    let (b0, b1) ← ssrc64 b
    let low ← node (.lanes .select) [scc, a0, b0]
    let high ← node (.lanes .select) [scc, a1, b1]
    return .regs [.s dst low, .s (dst + 1) high] (.pc next)
  | .scselect32 dst a b => do
    let scc ← readScc
    let a ← ssrc a
    let b ← ssrc b
    return .regs [.s dst (← node (.lanes .select) [scc, a, b])] (.pc next)
  | .scmpEqU32 a b => do
    let a ← ssrc a
    let b ← ssrc b
    return .regs [.scc (← node (.lanes .eq) [a, b])] (.pc next)
  | .scmp op a b => do
    let a ← ssrc a
    let b ← ssrc b
    return .regs [.scc (← node (.lanes (.scmp op)) [a, b])] (.pc next)
  | .scmp64 equal a b => do
    let (a0, a1) ← ssrc64 a
    let (b0, b1) ← ssrc64 b
    let low ← binNode .xor a0 b0
    let high ← binNode .xor a1 b1
    let differs ← nonzero64 low high
    match equal with
    | false => return .regs [.scc differs] (.pc next)
    | true => return .regs [.scc (← binNode .xor differs (← lit 1))] (.pc next)
  | .sload count dst base offset => do
    let low ← readS base
    let high ← readS (base + 1)
    return .memory .lgkm (.sload dst low high offset count)
  | .readfirstlane dst src => do
    let (low, high) ← execMask
    let src ← readV src
    return .regs [.s dst (← node .firstLane [low, high, src])] (.pc next)
  | .readlane dst src lane => do
    let src ← readV src
    let index ← ssrc lane
    return .regs [.s dst (← node .pickLane [index, src])] (.pc next)
  | .writelane dst src lane => do
    let src ← ssrc src
    let index ← ssrc lane
    let low6 ← lit 63
    let index ← binNode .and index low6
    let here ← node .lane []
    return .regs [.v dst (← node (.lanes .eq) [here, index]) src] (.pc next)
  | .vop1 op dst a => do
    let mask ← active
    let a ← vsrc a
    return .regs [.v dst mask (← vop1Node op a)] (.pc next)
  | .vop2 op dst a b => do
    let mask ← active
    let a ← vsrc a
    let b ← vsrc b
    return .regs [.v dst mask (← vop2Node op a b)] (.pc next)
  | .vop3 op dst a b c => do
    let mask ← active
    let a ← vsrc a
    let b ← vsrc b
    let c ← vsrc c
    return .regs [.v dst mask (← vop3Node op a b c)] (.pc next)
  | .fop1 target op dst a => do
    let mask ← active
    let a ← fsrc target a
    return .regs [.v dst mask (← node (.lanes (.fop1 target op)) [a])] (.pc next)
  | .fop2 target op dst a b => do
    let mask ← active
    let a ← fsrc target a
    let b ← fsrc target b
    return .regs [.v dst mask (← node (.lanes (fop2Op target op)) [a, b])] (.pc next)
  | .fclamp2 target op dst a b => do
    let mask ← active
    let a ← fsrc target a
    let b ← fsrc target b
    let value ← node (.lanes (fop2Op target op)) [a, b]
    return .regs [.v dst mask (← node (.lanes .clamp) [value])] (.pc next)
  | .fclamp3 target op dst a b c => do
    let mask ← active
    let a ← fsrc target a
    let b ← fsrc target b
    let c ← fsrc target c
    let value ← node (.lanes (fop3Op target op)) [a, b, c]
    return .regs [.v dst mask (← node (.lanes .clamp) [value])] (.pc next)
  | .fop3 target op dst a b c => do
    let mask ← active
    let a ← fsrc target a
    let b ← fsrc target b
    let c ← fsrc target c
    return .regs [.v dst mask (← node (.lanes (fop3Op target op)) [a, b, c])] (.pc next)
  | .approx target op dst a => do
    let mask ← active
    let a ← vsrc a
    return .regs [.v dst mask (← node (.lanes (.approx target op)) [a])] (.pc next)
  | .divScale target dst mask value denominator numerator => do
    let enabled ← active
    let value ← vsrc value
    let denominator ← vsrc denominator
    let numerator ← vsrc numerator
    let scaled ← node (.lanes (.divScale target)) [value, denominator, numerator]
    let changed ← node (.lanes (.divScaled target)) [value, denominator, numerator]
    return .regs (.v dst enabled scaled :: (← writeActiveMask mask enabled changed)) (.pc next)
  | .divFmas target dst a b c => do
    let mask ← active
    let a ← vsrc a
    let b ← vsrc b
    let c ← vsrc c
    let low ← readS vccReg
    let high ← readS (vccReg + 1)
    let scale ← node .laneBit [low, high]
    return .regs [.v dst mask (← node (.lanes (.divFmas target)) [scale, a, b, c])] (.pc next)
  | .divFixup target dst value denominator numerator => do
    let mask ← active
    let value ← vsrc value
    let denominator ← vsrc denominator
    let numerator ← vsrc numerator
    let result ← node (.lanes (.divFixup target)) [value, denominator, numerator]
    return .regs [.v dst mask result] (.pc next)
  | .flush target op dst a b c => do
    let mask ← active
    let a ← fsrc target a
    let b ← fsrc target b
    let c ← fsrc target c
    return .regs [.v dst mask (← node (.lanes (.flushed target op)) [a, b, c])] (.pc next)
  | .flushPacked target op dst a b c => do
    let mask ← active
    let a0 ← fsrc target a.low
    let b0 ← fsrc target b.low
    let c0 ← fsrc target c.low
    let a1 ← fsrc target a.high
    let b1 ← fsrc target b.high
    let c1 ← fsrc target c.high
    let low ← node (.lanes (.flushed target (flushPkOp op))) [a0, b0, c0]
    let high ← node (.lanes (.flushed target (flushPkOp op))) [a1, b1, c1]
    return .regs [.v dst mask low, .v (dst + 1) mask high] (.pc next)
  | .flushScale target dst mask value denominator numerator => do
    let enabled ← active
    let value ← vsrc value
    let denominator ← vsrc denominator
    let numerator ← vsrc numerator
    let scaled ← node (.lanes (.flushScale target)) [value, denominator, numerator]
    let changed ← node (.lanes (.flushScaled target)) [value, denominator, numerator]
    return .regs (.v dst enabled scaled :: (← writeActiveMask mask enabled changed)) (.pc next)
  | .flushFmas target dst a b c => do
    let mask ← active
    let a ← vsrc a
    let b ← vsrc b
    let c ← vsrc c
    let low ← readS vccReg
    let high ← readS (vccReg + 1)
    let scale ← node .laneBit [low, high]
    return .regs [.v dst mask (← node (.lanes (.flushFmas target)) [scale, a, b, c])] (.pc next)
  | .madU64 dst carry a b c => do
    let mask ← active
    let a ← vsrc a
    let b ← vsrc b
    let c0 ← readV c
    let c1 ← readV (c + 1)
    let low ← node (.lanes (.mad .low)) [a, b, c0, c1]
    let high ← node (.lanes (.mad .high)) [a, b, c0, c1]
    let carried ← node (.lanes (.mad .carry)) [a, b, c0, c1]
    return .regs (.v dst mask low :: .v (dst + 1) mask high :: (← writeActiveMask carry mask carried))
      (.pc next)
  | .vcmpGtI32 dst a b => do
    let mask ← active
    let a ← vsrc a
    let b ← vsrc b
    let greater ← node (.lanes .slt) [b, a]
    return .regs (← writeActiveMask dst mask greater) (.pc next)
  | .vcmp op dst a b => do
    let mask ← active
    let a ← vsrc a
    let b ← vsrc b
    let holds ← vcmpNode op a b
    return .regs (← writeActiveMask dst mask holds) (.pc next)
  -- A flushed denormal is no NaN, so the flush does not change this comparison.
  | .flushCompare op dst a b => do
    if op ≠ .unordF32 ∨ a.absolute ∨ a.negative ∨ b.absolute ∨ b.negative then return .unsupported
    else
      let mask ← active
      let a ← vsrc a.source
      let b ← vsrc b.source
      let holds ← vcmpNode .unordF32 a b
      return .regs (← writeActiveMask dst mask holds) (.pc next)
  | .vcndmask dst a b mask => do
    let enabled ← active
    let a ← vsrc a
    let b ← vsrc b
    let low ← readS mask
    let high ← readS (mask + 1)
    let condition ← node .laneBit [low, high]
    return .regs [.v dst enabled (← node (.lanes .select) [condition, b, a])] (.pc next)
  | .movDpp dst src select => do
    let mask ← active
    let (low, high) ← execMask
    let src ← readV src
    return .regs [.v dst mask (← node (.dpp select) [low, high, src])] (.pc next)
  | .movDppRows rows dst src select => do
    let mask ← active
    let (low, high) ← execMask
    let old ← readV dst
    let src ← readV src
    let moved ← node (.dpp select) [low, high, src]
    let row ← node .laneBit [← lit (half false (rowMask rows)), ← lit (half true (rowMask rows))]
    return .regs [.v dst mask (← node (.lanes .select) [row, moved, old])] (.pc next)
  | .addDpp target dst a b select => do
    let mask ← active
    let (low, high) ← execMask
    let a ← readV a
    let b ← readV b
    let moved ← node (.dpp select) [low, high, a]
    return .regs [.v dst mask (← node (.lanes (.fadd target)) [moved, b])] (.pc next)
  | .pk2 target op dst a b => do
    let mask ← active
    let a0 ← readV a
    let b0 ← readV b
    let a1 ← readV (a + 1)
    let b1 ← readV (b + 1)
    let low ← node (.lanes (pk2Op target op)) [a0, b0]
    let high ← node (.lanes (pk2Op target op)) [a1, b1]
    return .regs [.v dst mask low, .v (dst + 1) mask high] (.pc next)
  | .pkSel2 target op dst a b => do
    let mask ← active
    let a0 ← fsrc target a.low
    let b0 ← fsrc target b.low
    let a1 ← fsrc target a.high
    let b1 ← fsrc target b.high
    let low ← node (.lanes (pk2Op target op)) [a0, b0]
    let high ← node (.lanes (pk2Op target op)) [a1, b1]
    return .regs [.v dst mask low, .v (dst + 1) mask high] (.pc next)
  | .pkFma target dst a b c => do
    let mask ← active
    let a0 ← readV a
    let b0 ← readV b
    let c0 ← readV c
    let a1 ← readV (a + 1)
    let b1 ← readV (b + 1)
    let c1 ← readV (c + 1)
    let low ← node (.lanes (.ffma target)) [a0, b0, c0]
    let high ← node (.lanes (.ffma target)) [a1, b1, c1]
    return .regs [.v dst mask low, .v (dst + 1) mask high] (.pc next)
  | .pkSelFma target dst a b c => do
    let mask ← active
    let a0 ← fsrc target a.low
    let b0 ← fsrc target b.low
    let c0 ← fsrc target c.low
    let a1 ← fsrc target a.high
    let b1 ← fsrc target b.high
    let c1 ← fsrc target c.high
    let low ← node (.lanes (.ffma target)) [a0, b0, c0]
    let high ← node (.lanes (.ffma target)) [a1, b1, c1]
    return .regs [.v dst mask low, .v (dst + 1) mask high] (.pc next)
  | .pkMov dst low high => do
    let mask ← active
    let low ← vsrc low
    let high ← vsrc high
    return .regs [.v dst mask low, .v (dst + 1) mask high] (.pc next)
  | .permlane32Swap a b => do
    if a = b then return .unsupported
    else
      let mask ← active
      let (low, high) ← execMask
      let oldA ← readV a
      let oldB ← readV b
      let movedA ← node .swapHalves [oldA]
      let movedB ← node .swapHalves [oldB]
      let here ← node .lane []
      let half ← lit 32
      let lower ← node (.lanes .slt) [here, half]
      let newA ← node (.lanes .select) [lower, movedB, oldA]
      let newB ← node (.lanes .select) [lower, oldB, movedA]
      return .regs [.v a mask newA, .v b mask newB] (.pc next) [.full low high]
  | .permlane16Swap a b => do
    if a = b then return .unsupported
    else
      let mask ← active
      let (low, high) ← execMask
      let oldA ← readV a
      let oldB ← readV b
      let here ← node .lane []
      let row ← lit 16
      let other ← node (.lanes (.bin .xor)) [here, row]
      let movedA ← node .pickLane [other, oldA]
      let movedB ← node .pickLane [other, oldB]
      let rows ← lit 31
      let position ← node (.lanes (.bin .and)) [here, rows]
      let lower ← node (.lanes .slt) [position, row]
      let newA ← node (.lanes .select) [lower, movedB, oldA]
      let newB ← node (.lanes .select) [lower, oldB, movedA]
      return .regs [.v a mask newA, .v b mask newB] (.pc next) [.full low high]
  | .mfma target shape dst a b c => do
    let (low, high) ← execMask
    let writes ← matrixWrites (.mfma target shape) shape.inputRegs shape.outputRegs dst a b c
    return .regs writes (.pc next) [.full low high]
  | .matrix target form dst a b c => do
    let (low, high) ← execMask
    let writes ← matrixWrites (.matrix target form) form.inputRegs form.outputRegs dst a b c
    return .regs writes (.pc next) [.full low high]
  | .bufferLoad count dst addr resource offset => do
    let (low, high) ← execMask
    let (address, check) ← bufferAddress addr resource
    return .memory .vm (.vload dst low high address
      ((List.range count).map fun k => offset + 4 * k)) [check]
  | .bufferStore src addr resource offset => do
    let (low, high) ← execMask
    let src ← readV src
    let (address, check) ← bufferAddress addr resource
    return .memory .vm (.store low high address [(offset, src)]) [check]
  | .bufferStores count src addr resource offset => do
    let (low, high) ← execMask
    let data ← each (fun k => do return (offset + 4 * k, ← readV (src + k))) (List.range count)
    let (address, check) ← bufferAddress addr resource
    return .memory .vm (.store low high address data) [check]
  | .dsWrite64 addr data offset => do
    let (low, high) ← execMask
    let addr ← readV addr
    let first ← readV data
    let second ← readV (data + 1)
    return .memory .lgkm (.store low high (.lds addr) [(offset, first), (offset + 4, second)] 2)
  | .dsRead32 dst addr offset => do
    let (low, high) ← execMask
    let addr ← readV addr
    return .memory .lgkm (.vload dst low high (.lds addr) [offset])
  | .dsRead align dst addr offsets => do
    let (low, high) ← execMask
    let addr ← readV addr
    return .memory .lgkm (.vload dst low high (.lds addr) offsets)
      (alignment low high addr align offsets)
  | .dsWrite align addr words => do
    let (low, high) ← execMask
    let addr ← readV addr
    let data ← each (fun word => do return (word.2, ← readV word.1)) words
    return .memory .lgkm (.store low high (.lds addr) data (align / 4))
      (alignment low high addr align (words.map Prod.snd))
  | .dsReadTr16 target dst addr offset => do
    let (low, high) ← execMask
    let addr ← readV addr
    return .memory .lgkm (.tload target dst addr offset)
      [.full low high, .aligned low high addr offset 8]
  | .dsReadTr8 target dst addr offset => do
    let (low, high) ← execMask
    let addr ← readV addr
    return .memory .lgkm (.bload target dst addr offset)
      [.full low high, .aligned low high addr offset 8]
  | .dsBpermute dst addr src offset => do
    let (low, high) ← execMask
    let addr ← readV addr
    let src ← readV src
    return .memory .lgkm (.deliver dst low high [← node (.fetch offset) [low, high, addr, src]])
  | .scratchLoad count dst slot => do
    let (low, high) ← execMask
    let values ← each readV (Instr.block (scratchReg + slot) count)
    return .memory .vm (.deliver dst low high values)
  | .scratchStore count src slot => do
    let (low, high) ← execMask
    let values ← each readV (Instr.block src count)
    return .memory .vm (.deliver (scratchReg + slot) low high values)
  | .trap _ => return .unsupported
  | .smovSharedBase target dst => do
    let low ← lit 0
    let high ← node (.sharedBase target) []
    return .regs [.s dst low, .s (dst + 1) high] (.pc next)
  | .snot64 dst src => do
    let (low, high) ← ssrc64 src
    let ones ← lit 0xffffffff
    let low ← binNode .xor low ones
    let high ← binNode .xor high ones
    let scc ← nonzero64 low high
    return .regs [.s dst low, .s (dst + 1) high, .scc scc] (.pc next)
  | .sff1 dst src => do
    let (low, high) ← ssrc64 src
    return .regs [.s dst (← node (.lanes .firstOne) [low, high])] (.pc next)
  | .mbcnt upper dst a b => do
    let mask ← active
    let a ← vsrc a
    let b ← vsrc b
    return .regs [.v dst mask (← node (.lowerLanes upper) [a, b])] (.pc next)
  | .addCarry subtract dst carryOut a b carryIn => do
    let mask ← active
    let a ← vsrc a
    let b ← vsrc b
    let carry ← carryNode carryIn
    let value ← sumNode subtract carryIn a b carry
    let out ← node (.lanes (.addCarry subtract true)) [a, b, carry]
    return .regs (.v dst mask value :: (← writeActiveMask carryOut mask out)) (.pc next)
  | .shift64 op dst amount value => do
    let mask ← active
    let amount ← vsrc amount
    let (low, high) ← vsrc64 value
    let zero ← lit 0
    let shifted0 ← node (.lanes (.wide (shift64Op op) false)) [low, high, amount, zero]
    let shifted1 ← node (.lanes (.wide (shift64Op op) true)) [low, high, amount, zero]
    return .regs [.v dst mask shifted0, .v (dst + 1) mask shifted1] (.pc next)
  | .vmov64 dst src => do
    let mask ← active
    let (low, high) ← vsrc64 src
    return .regs [.v dst mask low, .v (dst + 1) mask high] (.pc next)
  | .lshlAdd64 dst value shift addend => do
    let mask ← active
    let (low, high) ← vsrc64 value
    let (add0, add1) ← vsrc64 addend
    if 64 ≤ shift then return .unsupported
    let amount ← lit (BitVec.ofNat 32 shift)
    let zero ← lit 0
    let shifted0 ← node (.lanes (.wide .shl false)) [low, high, amount, zero]
    let shifted1 ← node (.lanes (.wide .shl true)) [low, high, amount, zero]
    let sum0 ← node (.lanes (.wide .add false)) [shifted0, shifted1, add0, add1]
    let sum1 ← node (.lanes (.wide .add true)) [shifted0, shifted1, add0, add1]
    return .regs [.v dst mask sum0, .v (dst + 1) mask sum1] (.pc next)
  | .madI64 dst carry a b c => do
    let mask ← active
    let a ← vsrc a
    let b ← vsrc b
    let c0 ← readV c
    let c1 ← readV (c + 1)
    let low ← node (.lanes (.madSigned .low)) [a, b, c0, c1]
    let high ← node (.lanes (.madSigned .high)) [a, b, c0, c1]
    let carried ← node (.lanes (.madSigned .carry)) [a, b, c0, c1]
    return .regs (.v dst mask low :: .v (dst + 1) mask high :: (← writeActiveMask carry mask carried))
      (.pc next)
  | .load count dst address => do
    let (low, high) ← execMask
    match ← locate address with
    | none => return .unsupported
    | some place => return .memory place.address.queue (.vload dst low high place.address
        ((List.range count).map fun k => place.delta + 4 * k)) place.checks
  | .store count src address => do
    let (low, high) ← execMask
    match ← locate address with
    | none => return .unsupported
    | some place =>
      let data ← each (fun k => do return (place.delta + 4 * k, ← readV (src + k))) (List.range count)
      return .memory place.address.queue (.store low high place.address data count) place.checks
  | .narrowLoad form dst address => do
    let (low, high) ← execMask
    match ← locate address with
    | none => return .unsupported
    | some place =>
      let old ← oldNode form dst
      return .memory place.address.queue
        (.nload form dst low high place.address place.delta old) place.checks
  | .narrowStore short upper src address => do
    let (low, high) ← execMask
    match ← locate address with
    | none => return .unsupported
    | some place =>
      let src ← readV src
      let data ← bif upper then do binNode .shr src (← lit 16) else pure src
      return .memory place.address.queue
        (.nstore short low high place.address place.delta data) place.checks
  | .atomic op result address data _ => do
    -- The plan has a rule for atomic operations on global memory whose order does not matter.
    let (low, high) ← execMask
    match result, op.rmw?, ← locate address with
    | none, some (kind, _), some place =>
      let data ← rmwOperand op (← readV data)
      return .memory place.address.queue
        (.rmw kind low high place.address place.delta data) place.checks
    | _, _, _ => return .unsupported
where
  /-- The register that a D16 load may keep a half of. -/
  oldNode (form : NarrowLoad) (dst : VReg) : SymM Id :=
    match form.place with
    | .word => lit 0
    | .half .. => readV dst
  shift64Op : VShift64 → WideOp
    | .lshl => .shl
    | .lshr => .shr
    | .ashr => .sar
  vsrc64 : VSrc64 → SymM (Id × Id)
    | .vgpr low => do return (← readV low, ← readV (low + 1))
    | .scalar source => ssrc64 source
  /-- A sum without a carry in has the form of other sums. -/
  sumNode (subtract : Bool) (carryIn : Option SReg) (a b carry : Id) : SymM Id :=
    match subtract, carryIn with
    | false, none => binNode .add a b
    | true, none => binNode .sub a b
    | _, _ => node (.lanes (.addCarry subtract false)) [a, b, carry]
  /-- Whether a bit of a 64-bit register is set. -/
  anyBit (low : SReg) : SymM Id := do
    let word0 ← readS low
    let word1 ← readS (low + 1)
    nonzero64 word0 word1
  sop64Half (op : SOp64) (a b : Id) : SymM Id :=
    match op with
    | .or => binNode .or a b
    | .xor => binNode .xor a b
    | .andn2 => do binNode .and a (← binNode .xor b (← lit 0xffffffff))
    | .orn2 => do binNode .or a (← binNode .xor b (← lit 0xffffffff))
    | .nor => do binNode .xor (← binNode .or a b) (← lit 0xffffffff)
  vcmpNode (op : VCmp) (a b : Id) : SymM Id :=
    match op with
    | .u32 .eq | .i32 .eq => node (.lanes .eq) [a, b]
    | .i32 .lt => node (.lanes .slt) [a, b]
    | .i32 .gt => node (.lanes .slt) [b, a]
    | op => node (.lanes (.vcmp op)) [a, b]

/-- Write one register. A write in every lane replaces the old value. -/
def Write.apply : Write → SymM Unit
  | .s dst value => fun S => force dst fun dst => ({ S with sgpr := S.sgpr.insert dst value }, ())
  | .scc value => fun S => ({ S with scc := some value }, ())
  | .v dst mask value => fun S => force dst fun dst =>
    match S.graph.const? mask with
    | some 1 => ({ S with vgpr := S.vgpr.insert dst value }, ())
    | _ =>
      match readV dst S with
      | (S, old) => match node (.lanes .select) [mask, value, old] S with
        | (S, merged) => ({ S with vgpr := S.vgpr.insert dst merged }, ())

def applyAll : List Write → SymM Unit
  | [] => pure ()
  | write :: rest => do write.apply; applyAll rest

/-- Which memory a load reads: the one at the start of a barrier interval, or with `final` the one at
its end. A load of bytes that its own wave has stored reads the latter. -/
structure View where
  interval : Nat
  final : Bool
  deriving DecidableEq, Repr

/-- The interval that starts with the LDS memory of the view. -/
def View.lds (view : View) : Nat := bif view.final then view.interval + 1 else view.interval

/-- The word at `delta` bytes after an address. -/
def Address.load (view : View) (delta : Nat) : Address → SymM Id
  | .lds offset => node (.readLds view.lds delta) [offset]
  | .global low high offset => node (.readGlobal view.final delta) [low, high, offset]
  | .buffer low high offset records =>
    node (.readBuffer view.final delta) [low, high, offset, records]

/-- The register writes of a completed load, one register for each word. -/
def SymOp.loadFrom (view : View) (mask : Id) (address : Address) : List Nat → VReg → SymM Unit
  | [], _ => pure ()
  | delta :: rest, dst => do
    let value ← address.load view delta
    Write.apply (.v dst mask value)
    loadFrom view mask address rest (dst + 1)

def SymOp.sloadFrom (view : View) (offset : Id) (dst : SReg) (low high : Id) (delta : Nat) :
    (k count : Nat) → SymM Unit
  | _, 0 => pure ()
  | k, count + 1 => do
    let value ← node (.readGlobal view.final (delta + 4 * k)) [low, high, offset]
    Write.apply (.s (dst + k) value)
    sloadFrom view offset dst low high delta (k + 1) count

/-- Write one register for each value. -/
def SymOp.deliverTo (mask : Id) : List Id → VReg → SymM Unit
  | [], _ => pure ()
  | value :: rest, dst => do
    Write.apply (.v dst mask value)
    deliverTo mask rest (dst + 1)

/-- The register writes of the completed operation. -/
def SymOp.complete (view : View) : SymOp → SymM Unit
  | .sload dst low high delta count => do
    let offset ← lit 0
    sloadFrom view offset dst low high delta 0 count
  | .vload dst low high address deltas => do
    let mask ← node .laneBit [low, high]
    loadFrom view mask address deltas dst
  | .deliver dst low high values => do
    let mask ← node .laneBit [low, high]
    deliverTo mask values dst
  | .tload target dst offset delta => do
    let all ← lit 1
    let lower ← node (.readTransposed target view.lds delta false) [offset]
    let upper ← node (.readTransposed target view.lds delta true) [offset]
    applyAll [.v dst all lower, .v (dst + 1) all upper]
  | .bload target dst offset delta => do
    let all ← lit 1
    let lower ← node (.readBytes target view.lds delta false) [offset]
    let upper ← node (.readBytes target view.lds delta true) [offset]
    applyAll [.v dst all lower, .v (dst + 1) all upper]
  | .nload form dst low high address delta old => do
    let mask ← node .laneBit [low, high]
    let bits ← address.load view delta
    let value ← node (.lanes (.narrow form)) [bits, old]
    applyAll [.v dst mask value]
  | .store .. | .nstore .. | .rmw .. => pure ()

end AMDGPU.Symbolic
