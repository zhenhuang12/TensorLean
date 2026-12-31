import AMDGPU.Semantics.Instr
import Batteries.Data.BitVec.Lemmas
import Mathlib.Logic.Function.Basic

/-!
The effect of one instruction on a wave64. Effects are data: register writes, or a memory
operation with its addresses and store data. A memory operation completes later. Completing a
load reads memory and writes its registers.
-/

namespace AMDGPU

abbrev Lanes (α : Type) := Vector α 64

/-- Byte-addressed memory. -/
abbrev Memory := Nat → BitVec 8

def Memory.read (memory : Memory) (address : Nat) : Word :=
  memory (address + 3) ++ memory (address + 2) ++ memory (address + 1) ++ memory address

def wordByte (value : Word) (index : Nat) : BitVec 8 := value.extractLsb' (8 * index) 8

def Memory.write (memory : Memory) (address : Nat) (value : Word) : Memory := fun byte =>
  if address ≤ byte ∧ byte < address + 4 then wordByte value (byte - address) else memory byte

def Memory.writes (memory : Memory) (list : List (Nat × Word)) : Memory :=
  list.foldl (fun m entry => m.write entry.1 entry.2) memory

inductive Space | global | lds
  deriving DecidableEq, Repr

structure Regs where
  sgpr : SReg → Word
  vgpr : VReg → Lanes Word
  scc : Bool

inductive RegWrite where
  | s (dst : SReg) (value : Word)
  /-- Only lanes of `mask` change. -/
  | v (dst : VReg) (mask : Lanes Bool) (value : Lanes Word)
  | scc (value : Bool)

/-- Replace the lanes of `mask`. -/
def mergeLanes (mask : Lanes Bool) (value old : Lanes Word) : Lanes Word :=
  Vector.ofFn fun lane => if mask[lane] then value[lane] else old[lane]

namespace Regs

def set (r : Regs) : RegWrite → Regs
  | .s dst value => { r with sgpr := Function.update r.sgpr dst value }
  | .v dst mask value =>
    { r with vgpr := Function.update r.vgpr dst (mergeLanes mask value (r.vgpr dst)) }
  | .scc value => { r with scc := value }

def setAll (r : Regs) (writes : List RegWrite) : Regs := writes.foldl set r

variable (r : Regs)

def pair (low : SReg) : BitVec 64 := r.sgpr (low + 1) ++ r.sgpr low

def ssrc : SSrc → Word
  | .reg index => r.sgpr index
  | .lit value => value

def ssrc64 : SSrc64 → BitVec 64
  | .reg low => r.pair low
  | .lit value => value

def vsrc (lane : Fin 64) : VSrc → Word
  | .vgpr index => (r.vgpr index)[lane]
  | .scalar source => r.ssrc source

def exec : Lanes Bool := Vector.ofFn fun lane => (r.pair execReg).getLsbD lane

end Regs

def SOp2.eval : SOp2 → Word → Word → Word
  | .addI32, a, b => a + b
  | .mulI32, a, b => a * b
  | .andB32, a, b => a &&& b
  | .lshlB32, a, b => a <<< (b.toNat % 32)
  | .lshrB32, a, b => a >>> (b.toNat % 32)

/-- The new `SCC`, where the operation writes it. -/
def SOp2.carry : SOp2 → Word → Word → Bool → Bool
  | .addI32, a, b, _ => a.saddOverflow b
  | .mulI32, _, _, scc => scc
  | op, a, b, _ => op.eval a b != 0

def VOp1.eval : VOp1 → Word → Word
  | .mov, a => a
  | .bfrev, a => a.reverse

def VOp2.eval : VOp2 → Word → Word → Word
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .lshlrev, a, b => b <<< (a.toNat % 32)
  | .lshrrev, a, b => b >>> (a.toNat % 32)
  | .addU32, a, b => a + b
  | .mulLoU32, a, b => a * b

def VOp3.eval : VOp3 → Word → Word → Word → Word
  | .addLshl, a, b, c => (a + b) <<< (c.toNat % 32)
  | .add3, a, b, c => a + b + c

def PkOp2.eval : PkOp2 → Word → Word → Word
  | .add => F32.add
  | .mul => F32.mul

/-- The lane a DPP operand is fetched from. -/
def Dpp.source (select : Dpp) (lane : Fin 64) : Fin 64 :=
  match select with
  | .quadPerm s0 s1 s2 s3 =>
    let choice : Fin 4 := match lane.val % 4 with | 0 => s0 | 1 => s1 | 2 => s2 | _ => s3
    ⟨lane.val / 4 * 4 + choice.val, by have := choice.isLt; have := lane.isLt; omega⟩
  | .rowRor count =>
    ⟨lane.val / 16 * 16 + (lane.val % 16 + 16 - count.val) % 16, by have := lane.isLt; omega⟩
  | .rowHalfMirror => ⟨lane.val / 8 * 8 + (7 - lane.val % 8), by have := lane.isLt; omega⟩

/-- A raw buffer resource with byte records. The remaining fields must hold the values for which
the ISA's raw range check applies: no stride, swizzle or thread index. -/
structure Buffer where
  base : Nat
  records : Nat

def Regs.buffer? (r : Regs) (resource : SReg) : Option Buffer :=
  let word1 := r.sgpr (resource + 1)
  let word3 := r.sgpr (resource + 3)
  if word1.extractLsb' 16 16 = 0 ∧ word3 = 0x27000 then
    some ⟨(word1.extractLsb' 0 16 ++ r.sgpr resource).toNat, (r.sgpr (resource + 2)).toNat⟩
  else none

/-- Raw buffers check each word: out of range from `NumRecords` on. -/
def Buffer.address? (buffer : Buffer) (offset : Nat) : Option Nat :=
  if offset < buffer.records then some (buffer.base + offset) else none

/-- An issued memory operation, with word addresses. -/
inductive Pending where
  | sload (dst : SReg) (addresses : List Nat)
  /-- Word `k` of each lane goes to register `dst + k`. A missing address reads zero. -/
  | vload (space : Space) (dst : VReg) (mask : Lanes Bool) (addresses : List (Lanes (Option Nat)))
  | store (space : Space) (writes : List (Nat × Word))

namespace Pending

/-- Register writes of the completed operation, given the memory it reads. -/
def regWrites (memory : Space → Memory) : Pending → List RegWrite
  | .sload dst addresses =>
    addresses.zipIdx.map fun entry => .s (dst + entry.2) ((memory .global).read entry.1)
  | .vload space dst mask addresses =>
    addresses.zipIdx.map fun entry => .v (dst + entry.2) mask
      (entry.1.map fun address => (address.map (memory space).read).getD 0)
  | .store .. => []

/-- Words read by active lanes. -/
def reads : Pending → List (Space × Nat)
  | .sload _ addresses => addresses.map (.global, ·)
  | .vload space _ mask addresses => addresses.flatMap fun lanes =>
    (List.finRange 64).filterMap fun lane =>
      if mask[lane] then lanes[lane].map (space, ·) else none
  | .store .. => []

/-- Words written, with their values. -/
def stores (space : Space) : Pending → List (Nat × Word)
  | .store target writes => if target = space then writes else []
  | _ => []

def vregs : Pending → List VReg
  | .vload _ dst _ addresses => (List.range addresses.length).map (dst + ·)
  | _ => []

def sregs : Pending → List SReg
  | .sload dst addresses => (List.range addresses.length).map (dst + ·)
  | _ => []

/-- Whether an instruction uses a register that this operation will write. -/
def hazard (pending : Pending) (instr : Instr) : Bool :=
  pending.vregs.any (instr.vregs.contains ·) || pending.sregs.any (instr.sregs.contains ·)

end Pending

/-- The counters that track outstanding operations. -/
inductive Queue | vm | lgkm
  deriving DecidableEq, Repr

inductive Effect where
  /-- Write registers and continue at `pc`. -/
  | regs (writes : List RegWrite) (pc : Nat)
  | memory (queue : Queue) (op : Pending)
  | wait (vm : Option Nat) (lgkm : Bool)
  | barrier
  | exit
  | fault

def writeS64 (dst : SReg) (value : BitVec 64) : List RegWrite :=
  [.s dst (value.extractLsb' 0 32), .s (dst + 1) (value.extractLsb' 32 32)]

/-- What an instruction at `next - size` does. Program counters count 32-bit words. -/
def Instr.effect (instr : Instr) (r : Regs) (next : Nat) : Effect :=
  let vector (dst : VReg) (value : Fin 64 → Word) : RegWrite := .v dst r.exec (Vector.ofFn value)
  match instr with
  | .nop _ => .regs [] next
  | .branch offset => .regs [] (next + offset).toNat
  | .endpgm => .exit
  | .barrier => .barrier
  | .waitcnt vm lgkm => .wait vm lgkm
  | .smov dst src => .regs [.s dst (r.ssrc src)] next
  | .smov64 dst src => .regs (writeS64 dst (r.ssrc64 src)) next
  | .sop2 op dst a b =>
    .regs [.s dst (op.eval (r.ssrc a) (r.ssrc b)), .scc (op.carry (r.ssrc a) (r.ssrc b) r.scc)] next
  | .sand64 dst a b =>
    let value := r.ssrc64 a &&& r.ssrc64 b
    .regs (writeS64 dst value ++ [.scc (value != 0)]) next
  | .scselect64 dst a b =>
    .regs (writeS64 dst (if r.scc then r.ssrc64 a else r.ssrc64 b)) next
  | .scmpEqU32 a b => .regs [.scc (r.ssrc a == r.ssrc b)] next
  | .sload count dst base offset =>
    let start := (r.pair base).toNat + offset
    .memory .lgkm (.sload dst ((List.range count).map fun k => start + 4 * k))
  | .readfirstlane dst src =>
    let lane := ((List.finRange 64).find? fun lane => r.exec[lane]).getD 0
    .regs [.s dst (r.vgpr src)[lane]] next
  | .vop1 op dst a => .regs [vector dst fun lane => op.eval (r.vsrc lane a)] next
  | .vop2 op dst a b =>
    .regs [vector dst fun lane => op.eval (r.vsrc lane a) (r.vsrc lane b)] next
  | .vop3 op dst a b c =>
    .regs [vector dst fun lane => op.eval (r.vsrc lane a) (r.vsrc lane b) (r.vsrc lane c)] next
  | .vcmpGtI32 dst a b =>
    .regs (writeS64 dst (BitVec.ofFnLE fun lane : Fin 64 =>
      r.exec[lane] && (r.vsrc lane b).slt (r.vsrc lane a))) next
  | .vcndmask dst a b mask =>
    .regs [vector dst fun lane =>
      if (r.pair mask).getLsbD lane then r.vsrc lane b else r.vsrc lane a] next
  | .movDpp dst src select =>
    -- With bound control 1, a fetched lane that EXEC disables reads zero.
    .regs [vector dst fun lane =>
      let source := select.source lane
      if r.exec[source] then (r.vgpr src)[source] else 0] next
  | .pk2 op dst a b =>
    .regs [vector dst fun lane => op.eval (r.vgpr a)[lane] (r.vgpr b)[lane],
      vector (dst + 1) fun lane => op.eval (r.vgpr (a + 1))[lane] (r.vgpr (b + 1))[lane]] next
  | .pkFma dst a b c =>
    .regs [vector dst fun lane => F32.fma (r.vgpr a)[lane] (r.vgpr b)[lane] (r.vgpr c)[lane],
      vector (dst + 1) fun lane =>
        F32.fma (r.vgpr (a + 1))[lane] (r.vgpr (b + 1))[lane] (r.vgpr (c + 1))[lane]] next
  | .bufferLoad count dst addr resource offset =>
    match r.buffer? resource with
    | none => .fault
    | some buffer =>
      .memory .vm (.vload .global dst r.exec ((List.range count).map fun k =>
        Vector.ofFn fun lane => buffer.address? ((r.vgpr addr)[lane].toNat + offset + 4 * k)))
  | .bufferStore src addr resource offset =>
    match r.buffer? resource with
    | none => .fault
    | some buffer =>
      .memory .vm (.store .global ((List.finRange 64).filterMap fun lane =>
        if r.exec[lane] then
          (buffer.address? ((r.vgpr addr)[lane].toNat + offset)).map (·, (r.vgpr src)[lane])
        else none))
  | .dsWrite64 addr data offset =>
    .memory .lgkm (.store .lds ((List.finRange 64).flatMap fun lane =>
      let address := (r.vgpr addr)[lane].toNat + offset
      if r.exec[lane] then
        [(address, (r.vgpr data)[lane]), (address + 4, (r.vgpr (data + 1))[lane])]
      else []))
  | .dsRead32 dst addr offset =>
    .memory .lgkm (.vload .lds dst r.exec
      [Vector.ofFn fun lane => some ((r.vgpr addr)[lane].toNat + offset)])

end AMDGPU
