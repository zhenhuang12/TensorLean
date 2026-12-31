import AMDGPU.Symbolic.Table
import AMDGPU.Symbolic.Simplify.Words
import AMDGPU.Symbolic.Simplify.Bits
import AMDGPU.Symbolic.Simplify.Lanes

/-!
Symbolic registers and the symbolic effect of one instruction.

To add an instruction, give its case in `effect` and its case in `MetaTheory.StepSound.effect_sound`.
A new operation of an existing instruction shape needs neither: `vop1`, `vop2`, `vop3` and `sop2`
fall back to a term that applies the operation of the semantics.
-/

namespace AMDGPU.Symbolic

/-- A term for every register. A register without an entry holds its launch value. -/
structure SymRegs where
  graph : Graph := .empty
  sgpr : Table Id := .empty
  vgpr : Table Id := .empty
  scc : Option Id := none
  deriving DecidableEq, Repr

/-- The rules to try for an operation, in order. -/
def rules : Op → List Rule
  | .lanes (.bin op) => Simplify.wordRules (.bin op) ++ Simplify.bitRules
  | .lanes op => Simplify.wordRules op
  | .laneBit | .dpp _ | .permute _ | .firstLane | .atLane _ => Simplify.laneRules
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
  | (S, value) => next value S

instance : Monad SymM where
  pure := SymM.pure
  bind := SymM.bind

end SymM

def node (op : Op) (args : List Id) : SymM Id := fun S =>
  match S.graph.build rules rewriteDepth op args with
  | (graph, id) => ({ S with graph := graph }, id)

def lit (value : Word) : SymM Id := node (.const value.toNat) []

def readS (index : SReg) : SymM Id := fun S =>
  match S.sgpr.get index with
  | some id => (S, id)
  | none =>
    match S.graph.push (.sgpr index) [] with
    | (graph, id) => ({ S with graph := graph, sgpr := S.sgpr.insert index id }, id)

def readV (index : VReg) : SymM Id := fun S =>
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

/-- The byte address of a word in each lane. -/
inductive Address where
  | lds (offset : Id) (delta : Nat)
  | global (low high offset : Id) (delta : Nat)
  /-- An address in a raw buffer. It is missing where the offset is not below `records`. -/
  | buffer (low high offset records : Id) (delta : Nat)
  deriving DecidableEq, Repr

/-- A symbolic memory operation. Word `k` is `4 * k` bytes after the address. -/
inductive SymOp where
  | sload (dst : SReg) (low high : Id) (delta count : Nat)
  | vload (dst : VReg) (low high : Id) (address : Address) (count : Nat)
  | store (low high : Id) (address : Address) (data : List Id)
  deriving DecidableEq, Repr

inductive Target where
  | pc (next : Nat)
  /-- Continue at `yes` where the condition is not 0. -/
  | branch (condition : Id) (yes no : Nat)
  deriving DecidableEq, Repr

inductive SymEffect where
  | regs (writes : List Write) (target : Target)
  /-- With `resource`, the operation needs a raw buffer whose second and fourth words these are. -/
  | memory (queue : Queue) (op : SymOp) (resource : Option (Id × Id))
  | wait (vm : Option Nat) (lgkm : Bool)
  | barrier
  | exit
  | unsupported
  deriving DecidableEq, Repr

set_option match.ignoreUnusedAlts true

/-- The shared form of an operation. An operation without one is applied as it is. -/
def vop1Node (op : VOp1) (a : Id) : SymM Id :=
  match op with
  | .mov => pure a
  | .bfrev => node (.lanes .reverse) [a]
  | op => node (.lanes (.vop1 op)) [a]

def vop2Node (op : VOp2) (a b : Id) : SymM Id :=
  match op with
  | .and => node (.lanes (.bin .and)) [a, b]
  | .or => node (.lanes (.bin .or)) [a, b]
  | .lshlrev => node (.lanes (.bin .shl)) [b, a]
  | .lshrrev => node (.lanes (.bin .shr)) [b, a]
  | .addU32 => node (.lanes (.bin .add)) [a, b]
  | .mulLoU32 => node (.lanes (.bin .mul)) [a, b]
  | op => node (.lanes (.vop2 op)) [a, b]

def vop3Node (op : VOp3) (a b c : Id) : SymM Id :=
  match op with
  | .addLshl => do node (.lanes (.bin .shl)) [← node (.lanes (.bin .add)) [a, b], c]
  | .add3 => do node (.lanes (.bin .add)) [← node (.lanes (.bin .add)) [a, b], c]
  | op => node (.lanes (.vop3 op)) [a, b, c]

def sop2Node (op : SOp2) (a b : Id) : SymM Id :=
  match op with
  | .addI32 => node (.lanes (.bin .add)) [a, b]
  | .mulI32 => node (.lanes (.bin .mul)) [a, b]
  | .andB32 => node (.lanes (.bin .and)) [a, b]
  | .lshlB32 => node (.lanes (.bin .shl)) [a, b]
  | .lshrB32 => node (.lanes (.bin .shr)) [a, b]
  | op => node (.lanes (.sop2 op)) [a, b]

def pk2Op : PkOp2 → LaneOp
  | .add => .fadd
  | .mul => .fmul

/-- Write a condition that holds in each lane as a 64-bit mask. -/
def writeMask (dst : SReg) (condition : Id) : SymM (List Write) := do
  return [.s dst (← node (.mask false) [condition]), .s (dst + 1) (← node (.mask true) [condition])]

/-- What an instruction does, with the operands it reads as terms. -/
def effect (instr : Instr) (next : Nat) : SymM SymEffect :=
  match instr with
  | .nop _ => return .regs [] (.pc next)
  | .branch offset => return .regs [] (.pc (next + offset).toNat)
  | .endpgm => return .exit
  | .barrier => return .barrier
  | .waitcnt vm lgkm => return .wait vm lgkm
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
    let low ← node (.lanes (.bin .and)) [a0, b0]
    let high ← node (.lanes (.bin .and)) [a1, b1]
    let either ← node (.lanes (.bin .or)) [low, high]
    let scc ← node (.lanes .nonzero) [either]
    return .regs [.s dst low, .s (dst + 1) high, .scc scc] (.pc next)
  | .scselect64 dst a b => do
    let scc ← readScc
    let (a0, a1) ← ssrc64 a
    let (b0, b1) ← ssrc64 b
    let low ← node (.lanes .select) [scc, a0, b0]
    let high ← node (.lanes .select) [scc, a1, b1]
    return .regs [.s dst low, .s (dst + 1) high] (.pc next)
  | .scmpEqU32 a b => do
    let a ← ssrc a
    let b ← ssrc b
    return .regs [.scc (← node (.lanes .eq) [a, b])] (.pc next)
  | .sload count dst base offset => do
    let low ← readS base
    let high ← readS (base + 1)
    return .memory .lgkm (.sload dst low high offset count) none
  | .readfirstlane dst src => do
    let (low, high) ← execMask
    let src ← readV src
    return .regs [.s dst (← node .firstLane [low, high, src])] (.pc next)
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
  | .vcmpGtI32 dst a b => do
    let mask ← active
    let a ← vsrc a
    let b ← vsrc b
    let greater ← node (.lanes .slt) [b, a]
    let disabled ← lit 0
    let condition ← node (.lanes .select) [mask, greater, disabled]
    return .regs (← writeMask dst condition) (.pc next)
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
  | .pk2 op dst a b => do
    let mask ← active
    let a0 ← readV a
    let b0 ← readV b
    let a1 ← readV (a + 1)
    let b1 ← readV (b + 1)
    let low ← node (.lanes (pk2Op op)) [a0, b0]
    let high ← node (.lanes (pk2Op op)) [a1, b1]
    return .regs [.v dst mask low, .v (dst + 1) mask high] (.pc next)
  | .pkFma dst a b c => do
    let mask ← active
    let a0 ← readV a
    let b0 ← readV b
    let c0 ← readV c
    let a1 ← readV (a + 1)
    let b1 ← readV (b + 1)
    let c1 ← readV (c + 1)
    let low ← node (.lanes .ffma) [a0, b0, c0]
    let high ← node (.lanes .ffma) [a1, b1, c1]
    return .regs [.v dst mask low, .v (dst + 1) mask high] (.pc next)
  | .bufferLoad count dst addr resource offset => do
    let (low, high) ← execMask
    let (address, needs) ← bufferAddress addr resource offset
    return .memory .vm (.vload dst low high address count) (some needs)
  | .bufferStore src addr resource offset => do
    let (low, high) ← execMask
    let src ← readV src
    let (address, needs) ← bufferAddress addr resource offset
    return .memory .vm (.store low high address [src]) (some needs)
  | .dsWrite64 addr data offset => do
    let (low, high) ← execMask
    let addr ← readV addr
    let first ← readV data
    let second ← readV (data + 1)
    return .memory .lgkm (.store low high (.lds addr offset) [first, second]) none
  | .dsRead32 dst addr offset => do
    let (low, high) ← execMask
    let addr ← readV addr
    return .memory .lgkm (.vload dst low high (.lds addr offset) 1) none
  | _ => return .unsupported
where
  /-- The address in a raw buffer, and the resource words that have to be checked. -/
  bufferAddress (addr : VReg) (resource : SReg) (offset : Nat) : SymM (Address × Id × Id) := do
    let word0 ← readS resource
    let word1 ← readS (resource + 1)
    let records ← readS (resource + 2)
    let word3 ← readS (resource + 3)
    let addr ← readV addr
    let low16 ← lit 0xffff
    let high ← node (.lanes (.bin .and)) [word1, low16]
    return (.buffer word0 high addr records offset, word1, word3)

/-- Write one register. A write in every lane replaces the old value. -/
def Write.apply : Write → SymM Unit
  | .s dst value => fun S => ({ S with sgpr := S.sgpr.insert dst value }, ())
  | .scc value => fun S => ({ S with scc := some value }, ())
  | .v dst mask value => fun S =>
    match S.graph.const? mask with
    | some 1 => ({ S with vgpr := S.vgpr.insert dst value }, ())
    | _ =>
      match readV dst S with
      | (S, old) => match node (.lanes .select) [mask, value, old] S with
        | (S, merged) => ({ S with vgpr := S.vgpr.insert dst merged }, ())

def applyAll : List Write → SymM Unit
  | [] => pure ()
  | write :: rest => do write.apply; applyAll rest

/-- The loaded word `k` after an address. -/
def Address.load (interval k : Nat) : Address → SymM Id
  | .lds offset delta => node (.readLds interval (delta + 4 * k)) [offset]
  | .global low high offset delta => node (.readGlobal (delta + 4 * k)) [low, high, offset]
  | .buffer low high offset records delta =>
    node (.readBuffer (delta + 4 * k)) [low, high, offset, records]

/-- The register writes of a completed load, from word `k` on, `count` words. -/
def SymOp.loadFrom (interval : Nat) (mask : Id) (dst : VReg) (address : Address) :
    (k count : Nat) → SymM Unit
  | _, 0 => pure ()
  | k, count + 1 => do
    let value ← address.load interval k
    Write.apply (.v (dst + k) mask value)
    loadFrom interval mask dst address (k + 1) count

def SymOp.sloadFrom (offset : Id) (dst : SReg) (low high : Id) (delta : Nat) :
    (k count : Nat) → SymM Unit
  | _, 0 => pure ()
  | k, count + 1 => do
    let value ← node (.readGlobal (delta + 4 * k)) [low, high, offset]
    Write.apply (.s (dst + k) value)
    sloadFrom offset dst low high delta (k + 1) count

/-- The register writes of the completed operation. -/
def SymOp.complete (interval : Nat) : SymOp → SymM Unit
  | .sload dst low high delta count => do
    let offset ← lit 0
    sloadFrom offset dst low high delta 0 count
  | .vload dst low high address count => do
    let mask ← node .laneBit [low, high]
    loadFrom interval mask dst address 0 count
  | .store .. => pure ()

end AMDGPU.Symbolic
