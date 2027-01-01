import AMDGPU.Semantics.Arith
import AMDGPU.Semantics.Float64
import AMDGPU.Semantics.Float8
import AMDGPU.Semantics.FloatConvert
import AMDGPU.Semantics.Instr
import AMDGPU.Semantics.Ops
import Batteries.Data.BitVec.Lemmas
import Mathlib.Logic.Function.Basic

/-!
The effect of one instruction on a wave64. Effects are data: register writes, or a memory
operation with its addresses and store data. A memory operation completes later. Completing a
load reads memory and writes its registers.
-/

namespace AMDGPU

open Lowering

/-- Byte-addressed memory. -/
abbrev Memory := Nat → BitVec 8

def Memory.read (memory : Memory) (address : Nat) : Word :=
  memory (address + 3) ++ memory (address + 2) ++ memory (address + 1) ++ memory address

def wordByte (value : Word) (index : Nat) : BitVec 8 := value.extractLsb' (8 * index) 8

def Memory.write (memory : Memory) (address : Nat) (value : Word) : Memory := fun byte =>
  if address ≤ byte ∧ byte < address + 4 then wordByte value (byte - address) else memory byte

def Memory.writes (memory : Memory) (list : List (Nat × Word)) : Memory :=
  list.foldl (fun m entry => m.write entry.1 entry.2) memory

/-- Write the low `size` bytes of each word, from its address on. -/
def Memory.put (memory : Memory) (size : Nat) (list : List (Nat × Word)) : Memory :=
  list.foldl (fun memory entry byte =>
    if entry.1 ≤ byte ∧ byte < entry.1 + size then wordByte entry.2 (byte - entry.1)
    else memory byte) memory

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

def vsrc64 (lane : Fin 64) : VSrc64 → BitVec 64
  | .vgpr low => (r.vgpr (low + 1))[lane] ++ (r.vgpr low)[lane]
  | .scalar source => r.ssrc64 source

def fsrc (target : Target) (lane : Fin 64) (operand : FSrc) : Word :=
  let value := r.vsrc lane operand.source
  if operand.negative then F32.negate target value else value

def _root_.AMDGPU.Select.read (select : Select) (signed : Bool) (value : Word) : Word :=
  let extend {width : Nat} (part : BitVec width) : Word :=
    if signed then part.signExtend 32 else part.setWidth 32
  match select with
  | .word => value
  | .half upper => extend (value.extractLsb' (16 * upper.toNat) 16)
  | .byte index => extend (value.extractLsb' (8 * index.val) 8)

/-- The low part of `value`, moved to its place. -/
def _root_.AMDGPU.Select.put (select : Select) (value : Word) : Word :=
  match select with
  | .word => value
  | .half upper => (value.extractLsb' 0 16).setWidth 32 <<< (16 * upper.toNat)
  | .byte index => (value.extractLsb' 0 8).setWidth 32 <<< (8 * index.val)

def sub (lane : Fin 64) (operand : SubSrc) : Word :=
  operand.select.read operand.signed (r.vsrc lane operand.source)

def signSrc (lane : Fin 64) (operand : SignSrc) : Word :=
  let value := r.vsrc lane operand.source
  let value := if operand.absolute then value &&& 0x7fffffff else value
  if operand.negative then value ^^^ 0x80000000 else value

/-- An operand of `V_FMA_MIX_F32` as a binary32 number. -/
def mixSrc (target : Target) (lane : Fin 64) (operand : MixSrc) : Word :=
  let register := r.vsrc lane operand.source
  let value := match operand.half with
    | none => register
    | some upper => F16.toF32 target ((register.extractLsb' (16 * upper.toNat) 16).setWidth 32)
  if operand.negative then F32.negate target value else value

def fsrc64 (lane : Fin 64) (operand : FSrc64) : Double :=
  let value := r.vsrc64 lane operand.source
  if operand.negative then value ^^^ 0x8000000000000000 else value

def half (lane : Fin 64) (operand : HalfSrc) : Half :=
  let value : Half := (r.vsrc lane operand.source).extractLsb' (if operand.upper then 16 else 0) 16
  if operand.negative then value ^^^ 0x8000 else value

/-- Registers from `first`, as operands of a matrix product. -/
def block (first count : Nat) (index : Nat) : Lanes Word :=
  if index < count then r.vgpr (first + index) else Vector.replicate 64 0

/-- The mask read by carry-in and conditional operands. -/
def mask (low : SReg) (lane : Fin 64) : Bool := (r.pair low).getLsbD lane

/-- The carry into a lane. -/
def carry (carryIn : Option SReg) (lane : Fin 64) : Bool := carryIn.any (r.mask · lane)

/-- Every lane is active. -/
def full : Bool := r.pair execReg == BitVec.allOnes 64

def exec : Lanes Bool := Vector.ofFn fun lane => (r.pair execReg).getLsbD lane

end Regs

def SOp2.eval : SOp2 → Word → Word → Word
  | .addI32, a, b => a + b
  | .subI32, a, b => a - b
  | .mulI32, a, b => a * b
  | .andB32, a, b => a &&& b
  | .lshlB32, a, b => a <<< (b.toNat % 32)
  | .lshrB32, a, b => a >>> (b.toNat % 32)
  | .ashrI32, a, b => a.sshiftRight (b.toNat % 32)
  | .addU32, a, b => a + b
  | .subU32, a, b => a - b
  | .minI32, a, b => Ops.minI32 a b
  | .minU32, a, b => Ops.minU32 a b
  | .maxI32 _, a, b => Ops.maxI32 a b
  | .maxU32 _, a, b => Ops.maxU32 a b
  | .orB32, a, b => a ||| b
  | .xorB32, a, b => a ^^^ b
  | .andn2B32, a, b => a &&& ~~~b
  -- The decoder only accepts constant fields with a width below 32.
  | .bfeU32, a, b => Ops.bfeU32 a b (b >>> 16)
  | .bfeI32, a, b => AMDGPU.bfeI32 a b (b >>> 16)
  | .mulHiU32, a, b => Ops.mulHiU32 a b
  | .mulHiI32, a, b => Ops.mulHiI32 a b
  | .lshlAddU32 shift, a, b => a <<< shift + b
  | .bitset1B32, a, b => Ops.sBitset1B32 a b

/-- The new `SCC`, where the operation writes it. -/
def SOp2.carry : SOp2 → Word → Word → Bool → Bool
  | .addI32, a, b, _ => a.saddOverflow b
  | .subI32, a, b, _ => a.ssubOverflow b
  | .mulI32, _, _, scc | .mulHiU32, _, _, scc | .mulHiI32, _, _, scc | .bitset1B32, _, _, scc => scc
  | .addU32, a, b, _ => (Ops.addcU32 a b false).2
  | .subU32, a, b, _ => (Ops.subbU32 a b false).2
  -- Whether the first operand is selected.
  | .minI32, a, b, _ => a.slt b
  | .minU32, a, b, _ => a.ult b
  | .maxI32 target, a, b, _ => if a = b then (device target).maxTie else b.slt a
  | .maxU32 target, a, b, _ => if a = b then (device target).maxTie else b.ult a
  | .lshlAddU32 shift, a, b, _ => decide (2 ^ 32 ≤ a.toNat * 2 ^ shift + b.toNat)
  | op, a, b, _ => op.eval a b != 0

def SOp64.eval : SOp64 → BitVec 64 → BitVec 64 → BitVec 64
  | .or, a, b => a ||| b
  | .andn2, a, b => a &&& ~~~b
  | .xor, a, b => Ops.sXorB64 a b
  | .nor, a, b => ~~~(a ||| b)
  | .orn2, a, b => a ||| ~~~b

def SaveOp.eval : SaveOp → BitVec 64 → BitVec 64 → BitVec 64
  | .and, src, exec => src &&& exec
  | .or, src, exec => src ||| exec
  | .andn2, src, exec => src &&& ~~~exec

def SOp1.eval : SOp1 → Word → Word
  | .not, a => ~~~a
  -- The smallest integer stays negative.
  | .abs, a => if a.msb then -a else a

def SCmp.eval : SCmp → Word → Word → Bool
  | .lgU32, a, b => a != b
  | .gtI32, a, b => b.slt a
  | .geI32, a, b => b.sle a
  | .ltI32, a, b => a.slt b
  | .bitcmp0, a, b => !a.getLsbD (b.toNat % 32)
  | .bitcmp1, a, b => a.getLsbD (b.toNat % 32)
  | .leI32, a, b => a.sle b
  | .gtU32, a, b => b.ult a
  | .geU32, a, b => b.ule a
  | .ltU32, a, b => a.ult b
  | .leU32, a, b => a.ule b

def Cond.eval (cond : Cond) (r : Regs) : Bool :=
  match cond with
  | .scc0 => !r.scc
  | .scc1 => r.scc
  | .vccz => r.pair vccReg == 0
  | .vccnz => r.pair vccReg != 0
  | .execz => r.pair execReg == 0
  | .execnz => r.pair execReg != 0

def VOp1.eval : VOp1 → Word → Word
  | .mov, a => a
  | .bfrev, a => a.reverse
  | .not, a => Ops.notB32 a
  | .ffbhU32, a => Ops.ffbhU32 a
  | .ffbhI32, a => Ops.ffbhI32 a

def VOp2.eval : VOp2 → Word → Word → Word
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .lshlrev, a, b => b <<< (a.toNat % 32)
  | .lshrrev, a, b => b >>> (a.toNat % 32)
  | .addU32, a, b => a + b
  | .mulLoU32, a, b => a * b
  | .mulU24, a, b => (a &&& 0xffffff) * (b &&& 0xffffff)
  | .andWord1, a, b => a >>> 16 &&& b
  | .cvtPkBf16 target, a, b => F32.toBf16 target b ++ F32.toBf16 target a
  | .cvtPkBf16Clamp target, a, b => F32.toBf16Clamped target b ++ F32.toBf16Clamped target a
  | .cvtPkBf16Flush target, a, b => F32.toBf16 target (F32.flush b) ++ F32.toBf16 target (F32.flush a)
  | .minI32, a, b => Ops.minI32 a b
  | .maxI32, a, b => Ops.maxI32 a b
  | .minU32, a, b => Ops.minU32 a b
  | .maxU32, a, b => Ops.maxU32 a b
  | .ashrrev, a, b => Ops.ashrrevI32 a b
  | .subU32, a, b => Ops.subU32 a b
  | .mulHiU32, a, b => Ops.mulHiU32 a b
  | .mulHiI32, a, b => Ops.mulHiI32 a b
  | .bcnt, a, b => Ops.bcntU32B32 a b
  | .bfm, a, b => Ops.bfmB32 a b
  | .pkAddU16, a, b => Ops.pkAddU16 a b
  | .pkSubU16, a, b => Ops.pkSubU16 a b
  | .mulI24, a, b => Ops.mulI24 a b
  | .lshlrevB16, a, b => Ops.lshlrevB16 a b
  | .lshrrevB16, a, b => Ops.lshrrevB16 a b
  | .addU16, a, b => Ops.addU16 a b
  | .subU16, a, b => Ops.subU16 a b
  | .subClampU32, a, b => if a.ult b then 0 else a - b
  | .mulLoU16, a, b => Ops.mulLoU16 a b
  | .packB32F16 target, a, b =>
    F16.packed target (b.extractLsb' 0 16) ++ F16.packed target (a.extractLsb' 0 16)
  | .cvtPkF16F32 target, a, b => F16.ofF32 target b ++ F16.ofF32 target a

def VOp3.eval : VOp3 → Word → Word → Word → Word
  | .addLshl, a, b, c => (a + b) <<< (c.toNat % 32)
  | .add3, a, b, c => a + b + c
  | .xad, a, b, c => (a ^^^ b) + c
  | .lshlAdd, a, b, c => a <<< (b.toNat % 32) + c
  | .lshlOr, a, b, c => a <<< (b.toNat % 32) ||| c
  | .andOr, a, b, c => a &&& b ||| c
  | .or3, a, b, c => a ||| b ||| c
  | .bfeI32, a, b, c => AMDGPU.bfeI32 a b c
  | .perm, a, b, c => AMDGPU.perm a b c
  | .bfeU32, a, b, c => Ops.bfeU32 a b c
  | .bfi, a, b, c => Ops.bfiB32 a b c
  | .alignbit, a, b, c => Ops.alignbitB32 a b c
  | .bitop3 table, a, b, c => AMDGPU.bitop3 table a b c
  | .min3I32, a, b, c => Ops.minI32 (Ops.minI32 a b) c
  | .med3I32, a, b, c => Ops.med3I32 a b c
  | .madU24, a, b, c => (a &&& 0xffffff) * (b &&& 0xffffff) + c
  | .bitop3Half target table, a, b, c =>
    (device target).bitop3Other a b c ++ (AMDGPU.bitop3 table a b c).extractLsb' 0 16
  | .sadU16, a, b, c => Ops.sadU16 a b c

def FOp2.eval (target : Target) : FOp2 → Word → Word → Word
  | .add => F32.add target
  | .mul => F32.mul target
  | .max => F32.max target
  | .min => fun a b => F32.withNaN target .min [a, b] (Ops.minF32 true a b)
  | .ldexp => F32.ldexp target
  | .subrev => F32.subrev target

def FOp3.eval (target : Target) : FOp3 → Word → Word → Word → Word
  | .fma => F32.fma target
  | .max3 => F32.max3 target
  | .maximum3 => F32.maximum3 target

def FOp1.eval (target : Target) : FOp1 → Word → Word
  | .floor => F32.toIntegral target .floor Int.floor
  | .ceil => F32.toIntegral target .ceil Int.ceil
  | .trunc => F32.toIntegral target .trunc fun value => if value < 0 then ⌈value⌉ else ⌊value⌋
  | .rndne => F32.toIntegral target .rndne F32.nearestEven
  | .cvtF32I32 => fun a => F32.ofInt a.toInt
  | .cvtF32U32 => fun a => F32.ofInt a.toNat
  | .cvtI32F32 => F32.toInteger (-2 ^ 31) (2 ^ 31 - 1)
  | .cvtU32F32 => F32.toInteger 0 (2 ^ 32 - 1)
  -- Up to GFX9, operations with 16-bit results clear the upper half (LLVM, `zeroesHigh16BitsOfDest`).
  | .cvtF16F32 => fun a => (0 : Half) ++ F16.ofF32 target a
  | .cvtF32F16 => F16.toF32 target
  | .cvtF32Bf16 => fun a => F32.withNaN target .cvtF32Bf16 [a] (F32.ofBf16 (a.extractLsb' 0 16))

def VCmp.eval : VCmp → Word → Word → Bool
  | .eqF32, a, b => F32.equal a b
  | .gtF32, a, b => F32.less b a
  | .neqF32, a, b => !F32.equal a b
  | .ordF32, a, b => !F32.isNaN a && !F32.isNaN b
  | .unordF32, a, b => F32.isNaN a || F32.isNaN b
  | .ltF32, a, b => F32.less a b
  | .leF32, a, b => F32.less a b || F32.equal a b
  | .geF32, a, b => F32.less b a || F32.equal a b
  | .lgF32, a, b => F32.less a b || F32.less b a
  -- The negated comparisons hold for a NaN.
  | .ngeF32, a, b => !(F32.less b a || F32.equal a b)
  | .nlgF32, a, b => !(F32.less a b || F32.less b a)
  | .ngtF32, a, b => !F32.less b a
  | .nleF32, a, b => !(F32.less a b || F32.equal a b)
  | .nltF32, a, b => !F32.less a b
  | .i32 compare, a, b => Ops.cmpI32 compare a b
  | .u32 compare, a, b => Ops.cmpU32 compare a b
  | .u16 compare, a, b => Ops.cmpU16 compare a b

def VShift64.eval : VShift64 → Word → BitVec 64 → BitVec 64
  | .lshl => Ops.lshlrevB64
  | .lshr => Ops.lshrrevB64
  | .ashr => Ops.ashrrevI64

def ApproxOp.eval (target : Target) : ApproxOp → Word → Word
  | .exp => (device target).exp2
  | .log => (device target).log2
  | .rcp => (device target).recip
  | .sqrt => (device target).squareRoot
  | .rsq => (device target).reciprocalSquareRoot
  | .rcpIflag => (device target).recipInteger

def PkOp2.eval (target : Target) : PkOp2 → Word → Word → Word
  | .add => F32.add target
  | .mul => F32.mul target

/-- The operation of a rounding result. Selections and `V_LDEXP_F32`, whose second operand is an integer, are
treated separately. -/
def FOp2.rounding? : FOp2 → Option FloatOp
  | .add => some .add
  | .mul => some .mul
  | .subrev => some .subrev
  | .ldexp => some .ldexp
  | .max | .min => none

/-- Operations with binary32 denormals flushed. -/
def FlushOp.eval (target : Target) (op : FlushOp) (a b c : Word) : Word :=
  let clamped (clamp : Bool) (value : Word) : Word := if clamp then F32.clamp value else value
  match op with
  | .one op => F32.flush (op.eval target (F32.flush a))
  | .two op clamp =>
    let b := if op = .ldexp then b else F32.flush b
    let value := op.eval target (F32.flush a) b
    clamped clamp (match op.rounding? with
      | some rounding => F32.flushRounded target rounding [F32.flush a, b] value
      | none => F32.flush value)
  | .three op clamp =>
    let operands := [F32.flush a, F32.flush b, F32.flush c]
    let value := op.eval target (F32.flush a) (F32.flush b) (F32.flush c)
    clamped clamp (if op = .fma then F32.flushRounded target .fma operands value else F32.flush value)
  | .divFixup => (F32.flushDivision target .divFixup [a, b, c] (F32.divFixup target a b c, false)).1

def FlushPk.eval (target : Target) : FlushPk → Word → Word → Word → Word
  | .two .add => FlushOp.eval target (.two .add false)
  | .two .mul => FlushOp.eval target (.two .mul false)
  | .fma => FlushOp.eval target (.three .fma false)

/-- The lane a DPP operand is fetched from. -/
def Dpp.source (select : Dpp) (lane : Fin 64) : Fin 64 :=
  match select with
  | .quadPerm s0 s1 s2 s3 =>
    let choice : Fin 4 := match lane.val % 4 with | 0 => s0 | 1 => s1 | 2 => s2 | _ => s3
    ⟨lane.val / 4 * 4 + choice.val, by have := choice.isLt; have := lane.isLt; omega⟩
  | .rowRor count =>
    ⟨lane.val / 16 * 16 + (lane.val % 16 + 16 - count.val) % 16, by have := lane.isLt; omega⟩
  | .rowHalfMirror => ⟨lane.val / 8 * 8 + (7 - lane.val % 8), by have := lane.isLt; omega⟩
  | .rowMirror => ⟨lane.val / 16 * 16 + (15 - lane.val % 16), by have := lane.isLt; omega⟩
  | .rowShr count => ⟨lane.val - count.val, by have := lane.isLt; omega⟩
  | .rowBcast15 => if lane.val < 16 then lane else ⟨lane.val / 16 * 16 - 1, by have := lane.isLt; omega⟩
  | .rowBcast31 => if lane.val < 32 then lane else 31

/-- Whether a lane has a source. -/
def Dpp.inRange (select : Dpp) (lane : Fin 64) : Bool :=
  match select with
  | .rowShr count => count.val ≤ lane.val % 16
  | _ => true

/-- Whether a lane has an active source. With bound control 0, any other lane keeps its value. -/
def Regs.fetches (r : Regs) (select : Dpp) (lane : Fin 64) : Bool :=
  select.inRange lane && r.exec[select.source lane]

/-- The operand a DPP instruction fetches. With bound control 1, a lane without a source and one whose
source `EXEC` disables read zero. -/
def Regs.fetch (r : Regs) (select : Dpp) (src : VReg) (lane : Fin 64) : Word :=
  if select.inRange lane && r.exec[select.source lane] then (r.vgpr src)[select.source lane] else 0

/-- A raw buffer resource with byte records. -/
structure Buffer where
  base : Nat
  records : Nat

/-- Loads, stores and atomic operations of whole words, halves and bytes take the format from the opcode and
return the components in order, so the number format and the component selection in the lower 15 bits of the
last word have no effect. The data format in the next 4 bits may be anything but 0, which marks an unbound
resource. No field above them is set (CDNA3 and CDNA4 ISA, sections 9.1.4 and 9.1.8). -/
def rawFormat (word3 : Word) : Bool :=
  Nat.blt 0 (word3.toNat / 2 ^ 15) && Nat.blt (word3.toNat / 2 ^ 15) 16

/-- The second and fourth words of a resource for which the ISA's raw range check applies (section
9.1.5.1) when an instruction has no index: no swizzle and no thread index. The stride, in bits 16 to
29 of the second word, then counts neither for the address nor for the range. -/
def RawResource (word1 word3 : Word) : Prop :=
  word1.extractLsb' 30 2 = 0 ∧ rawFormat word3 = true

instance (word1 word3 : Word) : Decidable (RawResource word1 word3) := by
  unfold RawResource
  infer_instance

def Regs.buffer? (r : Regs) (resource : SReg) : Option Buffer :=
  let word1 := r.sgpr (resource + 1)
  let word3 := r.sgpr (resource + 3)
  if RawResource word1 word3 then
    some ⟨(word1.extractLsb' 0 16 ++ r.sgpr resource).toNat, (r.sgpr (resource + 2)).toNat⟩
  else none

/-- Raw buffers check each word: out of range from `NumRecords` on. -/
def Buffer.address? (buffer : Buffer) (offset : Nat) : Option Nat :=
  if offset < buffer.records then some (buffer.base + offset) else none

/-- Atomic operations on a 32-bit word, as in `BUFFER_ATOMIC_ADD` and `DS_ADD_U32`. Float addition is
absent because its result depends on the order. -/
inductive Rmw | add | and | or | xor | umin | umax | smin | smax
  deriving DecidableEq, Repr

def Rmw.eval (kind : Rmw) (old operand : Word) : Word :=
  match kind with
  | .add => old + operand
  | .and => old &&& operand
  | .or => old ||| operand
  | .xor => old ^^^ operand
  | .umin => if old ≤ operand then old else operand
  | .umax => if old ≤ operand then operand else old
  | .smin => if old.sle operand then old else operand
  | .smax => if old.sle operand then operand else old

def Memory.updates (memory : Memory) (kind : Rmw) (list : List (Nat × Word)) : Memory :=
  list.foldl (fun memory entry =>
    memory.write entry.1 (kind.eval (memory.read entry.1) entry.2)) memory

/-- The counters that track an operation. Both track a flat one, and only a wait for zero on both
covers it. -/
inductive Queue | vm | lgkm | flat
  deriving DecidableEq, Repr

/-- The addresses of a vector memory instruction. The word at `offsets + extra` of a lane is at
`start + offsets + extra`, and out of range from `limit` on. -/
structure Location where
  space : Space
  /-- Flat operations have none, because both counters track them (section 10.2). -/
  queue : Option Queue
  start : Nat := 0
  limit : Option Nat := none
  offsets : Lanes Nat

def Location.address (location : Location) (extra : Nat) : Lanes (Option Nat) :=
  location.offsets.map fun offset =>
    if location.limit.all (offset + extra < ·) then some (location.start + offset + extra) else none

/-- Section 10.3 and 10.4. A flat operation has a location if its active lanes all address LDS or all
address global memory. The hardware also splits mixed operations, and it redirects the private
aperture. Neither is modeled. -/
def Regs.locate (r : Regs) (address : Address) : Option Location :=
  let wide (addr : VReg) (lane : Fin 64) : BitVec 64 := (r.vgpr (addr + 1))[lane] ++ (r.vgpr addr)[lane]
  let global (value : Fin 64 → BitVec 64) : Location :=
    { space := .global, queue := some .vm, offsets := Vector.ofFn fun lane => (value lane).toNat }
  match address with
  | .buffer addr resource offset => (r.buffer? resource).map fun buffer =>
    { space := .global, queue := some .vm, start := buffer.base, limit := some buffer.records
      offsets := Vector.ofFn fun lane => (r.vgpr addr)[lane].toNat + offset }
  | .bufferBase target addr resource base offset => (r.buffer? resource).map fun buffer =>
    { space := .global, queue := some .vm, start := buffer.base + (r.ssrc base).toNat
      limit := some (if (device target).scalarOffsetChecked then buffer.records - (r.ssrc base).toNat else buffer.records)
      offsets := Vector.ofFn fun lane => (r.vgpr addr)[lane].toNat + offset }
  -- A structured buffer is out of range from record `NumRecords` on (section 9.1.5.1).
  | .bufferIndex addr resource bytes => (r.buffer? resource).bind fun buffer =>
    let stride := ((r.sgpr (resource + 1)).extractLsb' 16 14).toNat
    if 0 < bytes ∧ bytes ≤ stride then some
      { space := .global, queue := some .vm, start := buffer.base, limit := some (stride * buffer.records)
        offsets := Vector.ofFn fun lane => stride * (r.vgpr addr)[lane].toNat }
    else none
  | .lds addr offset => some
    { space := .lds, queue := some .lgkm
      offsets := Vector.ofFn fun lane => (r.vgpr addr)[lane].toNat + offset }
  | .global addr offset => some (global fun lane => wide addr lane + BitVec.ofInt 64 offset)
  | .globalBase base addr offset => some
    (global fun lane => r.pair base + (r.vgpr addr)[lane].setWidth 64 + BitVec.ofInt 64 offset)
  | .flat target addr offset =>
    let value (lane : Fin 64) := wide addr lane + BitVec.ofNat 64 offset
    let aperture (lane : Fin 64) : Word := (value lane).extractLsb' 32 32
    if ∀ lane : Fin 64, r.exec[lane] → aperture lane = (device target).sharedBase then some
      { space := .lds, queue := some .flat
        offsets := Vector.ofFn fun lane => ((value lane).extractLsb' 0 32).toNat }
    else if ∀ lane : Fin 64, r.exec[lane] →
        aperture lane ≠ (device target).sharedBase ∧ aperture lane ≠ (device target).privateBase then
      some { global value with queue := some .flat }
    else none

def NarrowLoad.size (load : NarrowLoad) : Nat := if load.short then 2 else 1

/-- The value an 8- or 16-bit load writes, given the register before it. The loaded bytes are the low
ones of `bits`. -/
def NarrowLoad.value (load : NarrowLoad) (bits old : Word) : Word :=
  let wide : Word := match load.short, load.signed with
    | false, false => (bits.extractLsb' 0 8).setWidth 32
    | false, true => (bits.extractLsb' 0 8).signExtend 32
    | true, false => (bits.extractLsb' 0 16).setWidth 32
    | true, true => (bits.extractLsb' 0 16).signExtend 32
  match load.place with
  | .word => wide
  | .half target false => (device target).d16Other (old.extractLsb' 16 16) ++ wide.extractLsb' 0 16
  | .half target true => wide.extractLsb' 0 16 ++ (device target).d16Other (old.extractLsb' 0 16)

/-- What an atomic operation does in each lane, with its data and comparison value. -/
inductive AtomicAction
  | word (op : AtomicOp) (data compare : Lanes Word)
  | wide (op : WideAtomicOp) (data compare : Lanes (BitVec 64))

/-- A read-modify-write of one word or 64-bit word for each active lane. `Atomic.run` says what it
does. -/
structure Atomic where
  space : Space
  action : AtomicAction
  /-- Lanes without an address do nothing and return zero. -/
  addresses : Lanes (Option Nat)
  mask : Lanes Bool
  result : Option VReg

namespace AtomicOp

/-- The value left in memory, from the value there, the data and the comparison value. -/
def eval (op : AtomicOp) (old data compare : Word) : Word :=
  match op with
  | .swap => data
  | .cmpswap => if old = compare then data else old
  | .add => old + data
  | .sub => old - data
  | .rsub => data - old
  | .smin => if old.slt data then old else data
  | .umin => if old.ult data then old else data
  | .smax => if data.sle old then old else data
  | .umax => if data.ule old then old else data
  | .and => old &&& data
  | .or => old ||| data
  | .xor => old ^^^ data
  | .inc => if data.ule old then 0 else old + 1
  | .dec => if old = 0 ∨ data.ult old then data else old - 1
  | .addF32 target =>
    F32.withNaN target .dsAdd [old, data] (F32.addValue (F32.decode old) (F32.decode data))
  | .addF32Global target => (device target).atomicAdd old data
  | .pkAddBf16 target =>
    let add := (device target).atomicAddBf16
    add (old.extractLsb' 16 16) (data.extractLsb' 16 16) ++ add (old.extractLsb' 0 16) (data.extractLsb' 0 16)

end AtomicOp

def WideAtomicOp.eval (op : WideAtomicOp) (old data compare : BitVec 64) : BitVec 64 :=
  match op with
  | .add => old + data
  | .cmpswap => if old = compare then data else old
  | .swap => data
  | .sub => old - data
  | .smin => if old.sle data then old else data
  | .umin => if old.ule data then old else data
  | .smax => if data.sle old then old else data
  | .umax => if data.ule old then old else data
  | .and => old &&& data
  | .or => old ||| data
  | .xor => old ^^^ data
  | .inc => if data.ule old then 0 else old + 1
  | .dec => if old = 0 ∨ data.ult old then data else old - 1
  | .addF64 target => F64.withNaN target .add [old, data] (F64.addValue (F64.decode old) (F64.decode data))

namespace Atomic

/-- The bytes each lane reads and writes. -/
def size (op : Atomic) : Nat :=
  match op.action with
  | .word .. => 4
  | .wide .. => 8

/-- The address a lane operates on. -/
def address? (op : Atomic) (lane : Fin 64) : Option Nat :=
  if op.mask[lane] then op.addresses[lane] else none

/-- The step of one lane, and the word it returns. -/
def step (op : Atomic) (memory : Memory) (lane : Fin 64) : Memory × Word :=
  match op.address? lane with
  | none => (memory, 0)
  | some address =>
    match op.action with
    | .word kind data compare =>
      let old := memory.read address
      (memory.write address (kind.eval old data[lane] compare[lane]), old)
    | .wide kind data compare =>
      let value := kind.eval (memory.read (address + 4) ++ memory.read address) data[lane] compare[lane]
      ((memory.write address (value.extractLsb' 0 32)).write (address + 4) (value.extractLsb' 32 32),
        memory.read address)

/-- The upper word that a lane of a 64-bit operation returns, from memory before its turn. -/
def upper (op : Atomic) (memory : Memory) (lane : Fin 64) : Word :=
  ((op.address? lane).map fun address => memory.read (address + 4)).getD 0

/-- Memory after the lanes of `order` in turn. -/
def run (op : Atomic) (memory : Memory) (order : List (Fin 64)) : Memory :=
  order.foldl (fun memory lane => (op.step memory lane).1) memory

/-- Register writes when each lane takes its turn on `memory lane`. -/
def results (op : Atomic) (memory : Fin 64 → Memory) : List RegWrite :=
  op.result.toList.flatMap fun dst =>
    .v dst op.mask (Vector.ofFn fun lane => (op.step (memory lane) lane).2) ::
      match op.action with
      | .word .. => []
      | .wide .. => [.v (dst + 1) op.mask (Vector.ofFn fun lane => op.upper (memory lane) lane)]

/-- Register writes on completion. A lane returns the value of memory when its turn comes. -/
def regWrites (op : Atomic) (memory : Memory) (order : List (Fin 64)) : List RegWrite :=
  op.results fun lane => op.run memory (order.takeWhile (· ≠ lane))

/-- The registers that `results` writes. -/
def destinations (op : Atomic) : List VReg :=
  op.result.toList.flatMap fun dst => dst ::
    match op.action with
    | .word .. => []
    | .wide .. => [dst + 1]

/-- The bytes an operation reads and writes. -/
def Touches (op : Atomic) (byte : Nat) : Prop :=
  ∃ lane address, op.address? lane = some address ∧ address ≤ byte ∧ byte < address + op.size

end Atomic

/-- The commuting operation that has the same effect on memory, with its operand. Subtraction adds the
negated data. -/
def AtomicOp.rmw? : AtomicOp → Option (Rmw × (Word → Word))
  | .add => some (.add, id)
  | .sub => some (.add, (-·))
  | .and => some (.and, id)
  | .or => some (.or, id)
  | .xor => some (.xor, id)
  | .umin => some (.umin, id)
  | .umax => some (.umax, id)
  | .smin => some (.smin, id)
  | .smax => some (.smax, id)
  | _ => none

/-- What a buffer load into LDS moves (sections 9.1.9 and 10.3): the word at `reads[lane]` in global memory, or
zero if there is no address, goes to `writes[lane]` in LDS. It counts in `VM_CNT`. -/
structure Transfer where
  mask : Lanes Bool
  words : List (Lanes (Option Nat) × Lanes Nat)

/-- `M0` holds the LDS address of lane 0 in 16 bits on gfx942 and 18 on gfx950. The two low bits are ignored. Every lane has room for its dwords,
active or not. -/
def Instr.transfer? (instr : Instr) (r : Regs) : Option Transfer :=
  match instr with
  | .ldsLoad target count addr resource base =>
    (r.locate (.bufferBase target addr resource base 0)).map fun location =>
    let bits := match target with | .gfx942 => 16 | .gfx950 => 18
    let start := (r.sgpr m0Reg).toNat % 2 ^ bits / 4 * 4
    { mask := r.exec
      words := (List.range count).map fun k => (location.address (4 * k),
        Vector.ofFn fun lane : Fin 64 => start + 4 * count * lane.val + 4 * k) }
  | _ => none

/-- `DS_READ_B64_TR_B8`, which counts in `LGKM_CNT` and reads LDS. `source` gives the lane and byte that each
byte comes from. -/
structure ByteLoad where
  dst : VReg
  addresses : Lanes Nat
  source : Fin 64 → Fin 8 → Fin 64 × Fin 8

/-- The lower or `upper` register of the load. -/
def ByteLoad.register (load : ByteLoad) (memory : Memory) (upper : Bool) : Lanes Word :=
  Vector.ofFn fun lane =>
    let byte (index : Nat) : BitVec 8 :=
      let source := load.source lane (Fin.ofNat 8 (4 * upper.toNat + index))
      memory (load.addresses[source.1] + source.2.val)
    byte 3 ++ byte 2 ++ byte 1 ++ byte 0

/-- Section 11.4 requires a full wave and an address aligned to the data size. -/
def Instr.byteLoad? (instr : Instr) (r : Regs) : Option ByteLoad :=
  match instr with
  | .dsReadTr8 target dst addr offset =>
    let addresses : Lanes Nat := Vector.ofFn fun lane => (r.vgpr addr)[lane].toNat + offset
    if r.full ∧ ∀ lane : Fin 64, addresses[lane] % 8 = 0 then some ⟨dst, addresses, (device target).transpose8⟩
    else none
  | _ => none

theorem Instr.transfer?_mask {instr : Instr} {r : Regs} {transfer : Transfer}
    (found : instr.transfer? r = some transfer) : transfer.mask = r.exec := by
  cases instr <;> simp only [Instr.transfer?, reduceCtorEq] at found
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp found
  rfl

theorem Instr.byteLoad?_full {target : Target} {dst addr : VReg} {offset : Nat} {r : Regs}
    {load : ByteLoad} (found : (Instr.dsReadTr8 target dst addr offset).byteLoad? r = some load) :
    r.full = true ∧ load.dst = dst := by
  simp only [Instr.byteLoad?] at found
  split at found
  · cases found; exact ⟨And.left ‹_ ∧ _›, rfl⟩
  · cases found

/-- An issued memory operation, with word addresses. -/
inductive Pending where
  | sload (dst : SReg) (addresses : List Nat)
  /-- Word `k` of each lane goes to register `dst + k`. A missing address reads zero. -/
  | vload (space : Space) (dst : VReg) (mask : Lanes Bool) (addresses : List (Lanes (Option Nat)))
  /-- One access of a lane has `words` words, which follow each other in `writes`. -/
  | store (space : Space) (writes : List (Nat × Word)) (words : Nat := 1)
  /-- An 8- or 16-bit load from byte addresses. -/
  | nload (space : Space) (load : NarrowLoad) (dst : VReg) (mask : Lanes Bool)
    (addresses : Lanes (Option Nat)) (old : Lanes Word)
  /-- An 8- or 16-bit store of the low bytes of each word to a byte address. -/
  | nstore (space : Space) (short : Bool) (writes : List (Nat × Word))
  /-- `DS_READ_B64_TR_B16`. `source` gives the lane and 16-bit item that each item comes from. -/
  | tload (dst : VReg) (addresses : Lanes Nat) (source : Fin 64 → Fin 4 → Fin 64 × Fin 4)
  /-- `DS_READ_B64_TR_B8`. -/
  | bload (load : ByteLoad)
  /-- A buffer load into LDS. -/
  | fill (transfer : Transfer)
  /-- Combine each word with an operand in one step, without returning the old value. -/
  | rmw (space : Space) (kind : Rmw) (writes : List (Nat × Word))
  /-- An atomic operation that returns the old value or depends on the order of its lanes. -/
  | lanewise (op : Atomic)
  /-- Known values that arrive later, one register each. With `dst` in scratch memory it is a scratch
  store, whose values are `spills`. -/
  | deliver (dst : VReg) (mask : Lanes Bool) (values : List (Lanes Word))
  /-- A write-back or an invalidation. It counts in `VM_CNT` and returns an acknowledgement. -/
  | cacheControl (op : CacheOp)

namespace Pending

def allLanes : Lanes Bool := Vector.replicate 64 true

/-- One 16-bit item of the 64 bits at an LDS address. -/
def item (memory : Memory) (address : Nat) (index : Fin 4) : Half :=
  (memory.read (address + 4 * (index.val / 2))).extractLsb' (16 * (index.val % 2)) 16

/-- The registers of a transposed load. -/
def transposed (memory : Memory) (addresses : Lanes Nat)
    (source : Fin 64 → Fin 4 → Fin 64 × Fin 4) (upperWord : Bool) : Lanes Word :=
  Vector.ofFn fun lane =>
    let half (index : Fin 4) : Half :=
      item memory addresses[(source lane index).1] (source lane index).2
    if upperWord then half 3 ++ half 2 else half 1 ++ half 0

/-- What a scratch store writes when it is issued. The hardware returns vector memory operations of a
wave in the order they were issued, "including mixing reads and writes" (CDNA3 and CDNA4 ISA, section
4.4, `VM_CNT`), and nobody but the lane sees its scratch memory (section 10.7). So a later scratch
load gets the value of every earlier store, waited for or not, and scratch memory can change in
program order. The store still counts in `VM_CNT` until it completes. -/
def spills : Pending → List RegWrite
  | .deliver dst mask values =>
    if scratchReg ≤ dst then values.zipIdx.map fun entry => .v (dst + entry.2) mask entry.1 else []
  | _ => []

/-- Register writes of the completed operation, given the memory it reads. -/
def regWrites (memory : Space → Memory) : Pending → List RegWrite
  | .sload dst addresses =>
    addresses.zipIdx.map fun entry => .s (dst + entry.2) ((memory .global).read entry.1)
  | .vload space dst mask addresses =>
    addresses.zipIdx.map fun entry => .v (dst + entry.2) mask
      (entry.1.map fun address => (address.map (memory space).read).getD 0)
  | .store .. | .nstore .. | .rmw .. | .fill _ | .cacheControl _ => []
  -- Lanes in ascending order. A completion may choose any order.
  | .lanewise op => op.regWrites (memory op.space) (List.finRange 64)
  | .nload space load dst mask addresses old =>
    [.v dst mask (Vector.ofFn fun lane =>
      load.value ((addresses[lane].map (memory space).read).getD 0) old[lane])]
  | .tload dst addresses source =>
    [.v dst allLanes (transposed (memory .lds) addresses source false),
      .v (dst + 1) allLanes (transposed (memory .lds) addresses source true)]
  | .bload load => [.v load.dst allLanes (load.register (memory .lds) false),
      .v (load.dst + 1) allLanes (load.register (memory .lds) true)]
  | .deliver dst mask values =>
    if scratchReg ≤ dst then [] else values.zipIdx.map fun entry => .v (dst + entry.2) mask entry.1

/-- All registers the operation writes, at issue and at completion. -/
def writes (op : Pending) (memory : Space → Memory) : List RegWrite := op.spills ++ op.regWrites memory

/-- Words read by active lanes. -/
def reads : Pending → List (Space × Nat)
  | .sload _ addresses => addresses.map (.global, ·)
  | .vload space _ mask addresses => addresses.flatMap fun lanes =>
    (List.finRange 64).filterMap fun lane =>
      if mask[lane] then lanes[lane].map (space, ·) else none
  | .store .. | .nstore .. | .rmw .. | .deliver .. | .cacheControl _ => []
  | .lanewise op => (List.finRange 64).filterMap fun lane =>
    (op.address? lane).map (op.space, ·)
  | .nload space _ _ mask addresses _ => (List.finRange 64).filterMap fun lane =>
    if mask[lane] then addresses[lane].map (space, ·) else none
  | .tload _ addresses _ => (List.finRange 64).flatMap fun lane =>
    [(.lds, addresses[lane]), (.lds, addresses[lane] + 4)]
  | .bload load => (List.finRange 64).flatMap fun lane =>
    [(.lds, load.addresses[lane]), (.lds, load.addresses[lane] + 4)]
  | .fill transfer => transfer.words.flatMap fun word => (List.finRange 64).filterMap fun lane =>
    if transfer.mask[lane] then word.1[lane].map (.global, ·) else none

/-- The bytes read or written at each address. -/
def size : Pending → Nat
  | .nload _ load .. => load.size
  | .nstore _ short _ => if short then 2 else 1
  | .lanewise op => op.size
  | _ => 4

/-- The bytes of one access of a lane. `size` divides an access of several words. -/
def width : Pending → Nat
  | .store _ _ words => 4 * words
  | op => op.size

/-- Values stored, by address. An operation stores the low `size` bytes. -/
def stores (space : Space) : Pending → List (Nat × Word)
  | .store target writes _ | .nstore target _ writes => if target = space then writes else []
  | _ => []

/-- Vector registers the operation writes when it completes. -/
def vregs : Pending → List VReg
  | .vload _ dst _ addresses => (List.range addresses.length).map (dst + ·)
  | .nload _ _ dst _ _ _ => [dst]
  | .tload dst _ _ => [dst, dst + 1]
  | .bload load => [load.dst, load.dst + 1]
  | .deliver dst _ values =>
    if scratchReg ≤ dst then [] else (List.range values.length).map (dst + ·)
  | .lanewise op => op.destinations
  | _ => []

def sregs : Pending → List SReg
  | .sload dst addresses => (List.range addresses.length).map (dst + ·)
  | _ => []

/-- Whether an instruction uses a register that this operation will write. -/
def hazard (pending : Pending) (instr : Instr) : Bool :=
  pending.vregs.any (instr.vregs.contains ·) || pending.sregs.any (instr.sregs.contains ·)

end Pending

inductive Effect where
  /-- Write registers and continue at `pc`. -/
  | regs (writes : List RegWrite) (pc : Nat)
  | memory (queue : Queue) (op : Pending)
  /-- Wait until the counters are at most the given values. -/
  | wait (vm lgkm : Option Nat)
  | barrier
  | exit
  | fault

def writeS64 (dst : SReg) (value : BitVec 64) : List RegWrite :=
  [.s dst (value.extractLsb' 0 32), .s (dst + 1) (value.extractLsb' 32 32)]

/-- The outstanding operation of an atomic instruction. -/
def Atomic.pending (op : Atomic) : Pending :=
  match op.result, op.action with
  | none, .word action data _ =>
    match action.rmw? with
    | some (kind, operand) => .rmw op.space kind ((List.finRange 64).filterMap fun lane =>
        (op.address? lane).map (·, operand data[lane]))
    | none => .lanewise op
  | _, _ => .lanewise op

def Location.issue (location : Location) (op : Pending) : Effect :=
  match location.queue with
  | some queue => .memory queue op
  | none => .fault

/-- What an instruction at `next - size` does. Program counters count 32-bit words. -/
def Instr.effect (instr : Instr) (r : Regs) (next : Nat) : Effect :=
  let vector (dst : VReg) (value : Fin 64 → Word) : RegWrite := .v dst r.exec (Vector.ofFn value)
  match instr with
  | .nop _ => .regs [] next
  | .cacheControl op => .memory .vm (.cacheControl op)
  | .branch offset => .regs [] (next + offset).toNat
  | .endpgm => .exit
  | .barrier => .barrier
  | .waitcnt vm lgkm => .wait vm (if lgkm then some 0 else none)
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
    .regs [vector dst (r.fetch select src)] next
  | .movDppRows rows dst src select =>
    .regs [vector dst fun lane =>
      if rows.getLsbD (lane.val / 16) then r.fetch select src lane else (r.vgpr dst)[lane]] next
  | .movDppKeep dst src select =>
    .regs [vector dst fun lane =>
      if r.fetches select lane then r.fetch select src lane else (r.vgpr dst)[lane]] next
  | .fop2Dpp target flushed keep op dst a b select =>
    let eval (a b : Word) : Word := if flushed then FlushOp.eval target (.two op false) a b 0 else op.eval target a b
    .regs [vector dst fun lane =>
      if keep && !r.fetches select lane then (r.vgpr dst)[lane]
      else eval (r.fetch select a lane) (r.vgpr b)[lane]] next
  | .pk2 target op dst a b =>
    .regs [vector dst fun lane => op.eval target (r.vgpr a)[lane] (r.vgpr b)[lane],
      vector (dst + 1) fun lane => op.eval target (r.vgpr (a + 1))[lane] (r.vgpr (b + 1))[lane]] next
  | .pkFma target dst a b c =>
    .regs [vector dst fun lane => F32.fma target (r.vgpr a)[lane] (r.vgpr b)[lane] (r.vgpr c)[lane],
      vector (dst + 1) fun lane =>
        F32.fma target (r.vgpr (a + 1))[lane] (r.vgpr (b + 1))[lane] (r.vgpr (c + 1))[lane]] next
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
      else []) 2)
  | .dsRead32 dst addr offset =>
    .memory .lgkm (.vload .lds dst r.exec
      [Vector.ofFn fun lane => some ((r.vgpr addr)[lane].toNat + offset)])
  | .cbranch cond offset => .regs [] (if cond.eval r then (next + offset).toNat else next)
  | .waitLgkm count => .wait none (some count)
  | .waitBoth vm lgkm => .wait (some vm) (some lgkm)
  | .sop1 op dst a =>
    let value := op.eval (r.ssrc a)
    .regs [.s dst value, .scc (value != 0)] next
  | .saddCarry subtract dst a b =>
    let result := (if subtract then Ops.subbU32 else Ops.addcU32) (r.ssrc a) (r.ssrc b) r.scc
    .regs [.s dst result.1, .scc result.2] next
  | .sshift64 op dst value amount =>
    let shifted := op.eval (r.ssrc amount) (r.ssrc64 value)
    .regs (writeS64 dst shifted ++ [.scc (shifted != 0)]) next
  | .scmp64 equal a b => .regs [.scc ((r.ssrc64 a == r.ssrc64 b) == equal)] next
  | .saveexec op dst src =>
    let value := op.eval (r.ssrc64 src) (r.pair execReg)
    .regs (writeS64 execReg value ++ writeS64 dst (r.pair execReg) ++ [.scc (value != 0)]) next
  | .sop64 op dst a b =>
    let value := op.eval (r.ssrc64 a) (r.ssrc64 b)
    .regs (writeS64 dst value ++ [.scc (value != 0)]) next
  | .scselect32 dst a b => .regs [.s dst (if r.scc then r.ssrc a else r.ssrc b)] next
  | .scmp op a b => .regs [.scc (op.eval (r.ssrc a) (r.ssrc b))] next
  | .readlane dst src lane =>
    .regs [.s dst (r.vgpr src)[Fin.ofNat 64 (r.ssrc lane).toNat]] next
  | .writelane dst src lane =>
    .regs [.v dst (Vector.ofFn fun l => l == Fin.ofNat 64 (r.ssrc lane).toNat)
      (Vector.replicate 64 (r.ssrc src))] next
  | .fop1 target op dst a =>
    .regs [vector dst fun lane => op.eval target (r.fsrc target lane a)] next
  | .fclamp2 target op dst a b =>
    .regs [vector dst fun lane =>
      F32.clamp (op.eval target (r.fsrc target lane a) (r.fsrc target lane b))] next
  | .fclamp3 target op dst a b c =>
    .regs [vector dst fun lane => F32.clamp
      (op.eval target (r.fsrc target lane a) (r.fsrc target lane b) (r.fsrc target lane c))] next
  | .fop2 target op dst a b =>
    .regs [vector dst fun lane => op.eval target (r.fsrc target lane a) (r.fsrc target lane b)] next
  | .fop3 target op dst a b c =>
    .regs [vector dst fun lane => op.eval target (r.fsrc target lane a) (r.fsrc target lane b) (r.fsrc target lane c)] next
  | .addDpp target dst a b select =>
    .regs [vector dst fun lane => F32.add target (r.fetch select a lane) (r.vgpr b)[lane]] next
  | .vcmp op dst a b =>
    .regs (writeS64 dst (BitVec.ofFnLE fun lane : Fin 64 =>
      r.exec[lane] && op.eval (r.vsrc lane a) (r.vsrc lane b))) next
  | .approx target op dst a => .regs [vector dst fun lane => op.eval target (r.vsrc lane a)] next
  | .divScale target dst mask value denominator numerator =>
    let scaled (lane : Fin 64) :=
      F32.divScale target (r.vsrc lane value) (r.vsrc lane denominator) (r.vsrc lane numerator)
    .regs (vector dst (fun lane => (scaled lane).1) ::
      writeS64 mask (BitVec.ofFnLE fun lane : Fin 64 => r.exec[lane] && (scaled lane).2)) next
  | .divFmas target dst a b c =>
    .regs [vector dst fun lane => F32.divFmas target (r.mask vccReg lane)
      (r.vsrc lane a) (r.vsrc lane b) (r.vsrc lane c)] next
  | .divFixup target dst value denominator numerator =>
    .regs [vector dst fun lane => F32.divFixup target
      (r.vsrc lane value) (r.vsrc lane denominator) (r.vsrc lane numerator)] next
  | .madU64 dst carry a b c =>
    let sum (lane : Fin 64) : BitVec 65 :=
      (r.vsrc lane a).setWidth 65 * (r.vsrc lane b).setWidth 65 +
        ((r.vgpr (c + 1))[lane] ++ (r.vgpr c)[lane]).setWidth 65
    .regs (vector dst (fun lane => (sum lane).extractLsb' 0 32) ::
      vector (dst + 1) (fun lane => (sum lane).extractLsb' 32 32) ::
      writeS64 carry (BitVec.ofFnLE fun lane : Fin 64 => r.exec[lane] && (sum lane).msb)) next
  | .pkSel2 target op dst a b =>
    .regs [vector dst fun lane => op.eval target (r.fsrc target lane a.low) (r.fsrc target lane b.low),
      vector (dst + 1) fun lane => op.eval target (r.fsrc target lane a.high) (r.fsrc target lane b.high)] next
  | .pkSelFma target dst a b c =>
    .regs [vector dst fun lane =>
        F32.fma target (r.fsrc target lane a.low) (r.fsrc target lane b.low) (r.fsrc target lane c.low),
      vector (dst + 1) fun lane =>
        F32.fma target (r.fsrc target lane a.high) (r.fsrc target lane b.high) (r.fsrc target lane c.high)] next
  | .pkMov dst low high =>
    .regs [vector dst fun lane => r.vsrc lane low, vector (dst + 1) fun lane => r.vsrc lane high] next
  -- The manual does not say how EXEC applies, so only full waves have a meaning. Lanes 0 to 31 of
  -- `a` are exchanged with lanes 32 to 63 of `b`.
  | .permlane32Swap a b =>
    let other (lane : Fin 64) : Fin 64 := Fin.ofNat 64 (lane.val + 32)
    if r.full ∧ a ≠ b then
      .regs [vector a fun lane => if lane.val < 32 then (r.vgpr b)[other lane] else (r.vgpr a)[lane],
        vector b fun lane => if lane.val < 32 then (r.vgpr b)[lane] else (r.vgpr a)[other lane]] next
    else .fault
  -- The same for lanes 0 to 15 of `a` and 16 to 31 of `b`, in both halves of the wave.
  | .permlane16Swap a b =>
    let other (lane : Fin 64) : Fin 64 := Fin.ofNat 64 (lane.val ^^^ 16)
    if r.full ∧ a ≠ b then
      .regs [vector a fun lane => if lane.val % 32 < 16 then (r.vgpr b)[other lane] else (r.vgpr a)[lane],
        vector b fun lane => if lane.val % 32 < 16 then (r.vgpr b)[lane] else (r.vgpr a)[other lane]] next
    else .fault
  | .vmov64 dst src =>
    .regs [vector dst fun lane => (r.vsrc64 lane src).extractLsb' 0 32,
      vector (dst + 1) fun lane => (r.vsrc64 lane src).extractLsb' 32 32] next
  | .lshlAdd64 dst a shift b =>
    let sum (lane : Fin 64) := r.vsrc64 lane a <<< shift + r.vsrc64 lane b
    .regs [vector dst fun lane => (sum lane).extractLsb' 0 32,
      vector (dst + 1) fun lane => (sum lane).extractLsb' 32 32] next
  | .vcmp64 signed compare dst a b =>
    .regs (writeS64 dst (BitVec.ofFnLE fun lane : Fin 64 =>
      r.exec[lane] && Ops.cmp64 signed compare (r.vsrc64 lane a) (r.vsrc64 lane b))) next
  | .vcmpSign op dst a b =>
    .regs (writeS64 dst (BitVec.ofFnLE fun lane : Fin 64 =>
      r.exec[lane] && op.eval (r.signSrc lane a) (r.signSrc lane b))) next
  | .f64 target op dst a b c =>
    let result (lane : Fin 64) := op.eval target (r.fsrc64 lane a) (r.fsrc64 lane b) (r.fsrc64 lane c)
    .regs [vector dst fun lane => (result lane).extractLsb' 0 32,
      vector (dst + 1) fun lane => (result lane).extractLsb' 32 32] next
  | .f64Scale target dst mask a b c =>
    let result (lane : Fin 64) := F64.divScale target (r.fsrc64 lane a) (r.fsrc64 lane b) (r.fsrc64 lane c)
    .regs (vector dst (fun lane => (result lane).1.extractLsb' 0 32) ::
      vector (dst + 1) (fun lane => (result lane).1.extractLsb' 32 32) ::
      writeS64 mask (BitVec.ofFnLE fun lane : Fin 64 => r.exec[lane] && (result lane).2)) next
  | .f64Fmas target dst a b c =>
    let result (lane : Fin 64) := (F64Op.divFmas (r.mask vccReg lane)).eval target
      (r.fsrc64 lane a) (r.fsrc64 lane b) (r.fsrc64 lane c)
    .regs [vector dst fun lane => (result lane).extractLsb' 0 32,
      vector (dst + 1) fun lane => (result lane).extractLsb' 32 32] next
  | .cvtF32F64 target flushed dst a =>
    .regs [vector dst fun lane =>
      let value := r.fsrc64 lane a
      let result := F64.toF32 target value
      if flushed then F32.flushRounded target .cvtF32F64 [value.extractLsb' 0 32, value.extractLsb' 32 32] result
      else result] next
  | .cvtF64F32 target flushed dst a =>
    let result (lane : Fin 64) :=
      F64.ofF32 target (if flushed then F32.flush (r.vsrc lane a) else r.vsrc lane a)
    .regs [vector dst fun lane => (result lane).extractLsb' 0 32,
      vector (dst + 1) fun lane => (result lane).extractLsb' 32 32] next
  | .vcmpLtF64 dst a b =>
    .regs (writeS64 dst (BitVec.ofFnLE fun lane : Fin 64 =>
      r.exec[lane] && F64.less (r.fsrc64 lane a) (r.fsrc64 lane b))) next
  | .f64Ldexp target dst a power =>
    let result (lane : Fin 64) := F64Op.ldexp.eval target (r.fsrc64 lane a) ((r.vsrc lane power).setWidth 64) 0
    .regs [vector dst fun lane => (result lane).extractLsb' 0 32,
      vector (dst + 1) fun lane => (result lane).extractLsb' 32 32] next
  | .cvtIntF64 signed dst a => .regs [vector dst fun lane => F64.toInt signed (r.fsrc64 lane a)] next
  | .cvtF64Int signed dst a =>
    let result (lane : Fin 64) := F64.ofInt signed (r.vsrc lane a)
    .regs [vector dst fun lane => (result lane).extractLsb' 0 32,
      vector (dst + 1) fun lane => (result lane).extractLsb' 32 32] next
  | .vcmpF64 accept dst a b =>
    .regs (writeS64 dst (BitVec.ofFnLE fun lane : Fin 64 =>
      r.exec[lane] && F64.compare accept (r.fsrc64 lane a) (r.fsrc64 lane b))) next
  | .f16 target op upper dst a b c =>
    .regs [vector dst fun lane =>
      let result := op.eval target (r.half lane a) (r.half lane b) (r.half lane c)
      let old := (r.vgpr dst)[lane]
      if upper then result ++ old.extractLsb' 0 16
      -- Only `V_FMA_F16` is documented to keep the other half.
      else (if op = .fma then old.extractLsb' 16 16 else (device target).f16Other (old.extractLsb' 16 16)) ++ result] next
  | .pkF16 target op dst a b c =>
    .regs [vector dst fun lane =>
      op.eval target (r.half lane a.2) (r.half lane b.2) (r.half lane c.2) ++
        op.eval target (r.half lane a.1) (r.half lane b.1) (r.half lane c.1)] next
  | .packBf8 target clamp upper dst a b =>
    .regs [vector dst fun lane =>
      let half : Half := Fp8.bf8OfF32 target clamp (r.vgpr b)[lane] ++ Fp8.bf8OfF32 target clamp (r.vgpr a)[lane]
      let old := (r.vgpr dst)[lane]
      if upper then half ++ old.extractLsb' 0 16 else old.extractLsb' 16 16 ++ half] next
  | .ldsLoad .. => match instr.transfer? r with
    | none => .fault
    | some transfer => .memory .vm (.fill transfer)
  | .setMode _ _ _ resolved => if resolved then .regs [] next else .fault
  | .flush target op dst a b c =>
    .regs [vector dst fun lane =>
      op.eval target (r.fsrc target lane a) (r.fsrc target lane b) (r.fsrc target lane c)] next
  | .flushCompare op dst a b =>
    .regs (writeS64 dst (BitVec.ofFnLE fun lane : Fin 64 =>
      r.exec[lane] && op.eval (F32.flush (r.signSrc lane a)) (F32.flush (r.signSrc lane b)))) next
  | .flushPacked target op dst a b c =>
    .regs [vector dst fun lane => op.eval target (r.fsrc target lane a.low) (r.fsrc target lane b.low)
        (r.fsrc target lane c.low),
      vector (dst + 1) fun lane => op.eval target (r.fsrc target lane a.high) (r.fsrc target lane b.high)
        (r.fsrc target lane c.high)] next
  | .flushScale target dst mask value denominator numerator =>
    let scaled (lane : Fin 64) :=
      let operands := [r.vsrc lane value, r.vsrc lane denominator, r.vsrc lane numerator]
      F32.flushDivision target .divScale operands
        (F32.divScale target (r.vsrc lane value) (r.vsrc lane denominator) (r.vsrc lane numerator))
    .regs (vector dst (fun lane => (scaled lane).1) ::
      writeS64 mask (BitVec.ofFnLE fun lane : Fin 64 => r.exec[lane] && (scaled lane).2)) next
  | .flushFmas target dst a b c =>
    .regs [vector dst fun lane =>
      let scale := r.mask vccReg lane
      (F32.flushDivision target (.divFmas scale) [r.vsrc lane a, r.vsrc lane b, r.vsrc lane c]
        (F32.divFmas target scale (r.vsrc lane a) (r.vsrc lane b) (r.vsrc lane c), false)).1] next
  | .sdwa op dst a b place =>
    .regs [vector dst fun lane => place.put (op.eval (r.sub lane a) (r.sub lane b))] next
  | .cndmaskSdwa dst a b mask =>
    .regs [vector dst fun lane =>
      if (r.pair mask).getLsbD lane then r.sub lane b else r.sub lane a] next
  | .cvtSdwa target op dst a => .regs [vector dst fun lane => op.eval target (r.sub lane a)] next
  | .vcmpSdwa op dst a b =>
    .regs (writeS64 dst (BitVec.ofFnLE fun lane : Fin 64 => r.exec[lane] && op.eval (r.sub lane a) (r.sub lane b))) next
  | .cndmaskSign dst a b mask =>
    .regs [vector dst fun lane =>
      if (r.pair mask).getLsbD lane then r.signSrc lane b else r.signSrc lane a] next
  | .fmaMix target flushed dst a b c =>
    .regs [vector dst fun lane =>
      (if flushed then FlushOp.eval target (.three .fma false) else F32.fma target)
        (r.mixSrc target lane a) (r.mixSrc target lane b) (r.mixSrc target lane c)] next
  -- Bit 12 of `M0` selects the first source operand.
  | .indexOn src =>
    .regs [.s m0Reg (r.sgpr m0Reg &&& 0xffff0f00 ||| 0x1000 ||| r.ssrc src &&& 0xff)] next
  | .movIndexed limit dst src =>
    let index := src + (r.sgpr m0Reg &&& 0xff).toNat
    if (r.sgpr m0Reg).extractLsb' 12 4 = 1 ∧ index < limit then
      .regs [vector dst fun lane => (r.vgpr index)[lane]] next
    else .fault
  -- The two low bits of each part of the address are ignored (section 8.2.1.1).
  | .sloadOffset count dst base offset constant =>
    let start := (r.pair base).toNat + constant + (r.sgpr offset).toNat / 4 * 4
    .memory .lgkm (.sload dst ((List.range count).map fun k => start + 4 * k))
  | .madConst signed dst carry a b c =>
    let sum (lane : Fin 64) : BitVec 65 :=
      if signed then (r.vsrc lane a).signExtend 65 * (r.vsrc lane b).signExtend 65 + c.signExtend 65
      else (r.vsrc lane a).setWidth 65 * (r.vsrc lane b).setWidth 65 + c.setWidth 65
    .regs (vector dst (fun lane => (sum lane).extractLsb' 0 32) ::
      vector (dst + 1) (fun lane => (sum lane).extractLsb' 32 32) ::
      writeS64 carry (BitVec.ofFnLE fun lane : Fin 64 => r.exec[lane] && (sum lane).msb)) next
  -- Matrix operations ignore EXEC (section 7.1.2).
  | .mfma target shape dst a b c =>
    let addend : Nat → Lanes Word := match c with
      | .inl first => r.block first shape.outputRegs
      | .inr value => fun _ => Vector.replicate 64 value
    -- The manual says that EXEC is ignored. On both devices the second factor counts as zero in inactive lanes,
    -- and a column of the result with no active lane is not computed. So only full waves have a meaning.
    if r.full then
      .regs ((List.range shape.outputRegs).map fun reg => .v (dst + reg) Pending.allLanes
        (shape.result (device target).dot (r.block a shape.inputRegs) (r.block b shape.inputRegs)
          addend reg)) next
    else .fault
  | .matrix target form dst a b c =>
    let addend : Nat → Lanes Word := match c with
      | .inl first => r.block first form.outputRegs
      | .inr value => fun _ => Vector.replicate 64 value
    if r.full then
      .regs ((List.range form.outputRegs).map fun reg => .v (dst + reg) Pending.allLanes
        (form.result ((if form.clamp then (device target).clampedMatrix else (device target).matrix) form.format)
          (r.block a form.inputRegs) (r.block b form.inputRegs) addend reg)) next
    else .fault
  | .matrixScaled target form dst a b c scaleA scaleB =>
    let addend : Nat → Lanes Word := match c with
      | .inl first => r.block first form.outputRegs
      | .inr value => fun _ => Vector.replicate 64 value
    if r.full then
      .regs ((List.range form.outputRegs).map fun reg => .v (dst + reg) Pending.allLanes
        (form.scaledResult ((device target).scaledMatrix form.clamp form.format)
          (r.block a form.inputRegs) (r.block b form.inputRegs) addend
          (r.vgpr scaleA.1, scaleA.2) (r.vgpr scaleB.1, scaleB.2) reg)) next
    else .fault
  | .packFp8 target clamp upper dst a b scale =>
    .regs [vector dst fun lane =>
      let scale := scale.map (r.vsrc lane)
      let half : Half := Fp8.ofF32 target clamp scale (r.vgpr b)[lane] ++ Fp8.ofF32 target clamp scale (r.vgpr a)[lane]
      let old := (r.vgpr dst)[lane]
      if upper then half ++ old.extractLsb' 0 16 else old.extractLsb' 16 16 ++ half] next
  | .unpackFp8 target upper dst src scale =>
    let value (lane : Fin 64) (byte : Nat) : Word :=
      Fp8.toF32 target (scale.map (r.vsrc lane)) ((r.vgpr src)[lane].extractLsb' (16 * upper.toNat + 8 * byte) 8)
    .regs [vector dst (value · 0), vector (dst + 1) (value · 1)] next
  | .bufferStores count src addr resource offset =>
    match r.buffer? resource with
    | none => .fault
    | some buffer =>
      .memory .vm (.store .global ((List.finRange 64).flatMap fun lane =>
        if r.exec[lane] then (List.range count).filterMap fun k =>
          (buffer.address? ((r.vgpr addr)[lane].toNat + offset + 4 * k)).map
            (·, (r.block src count k)[lane])
        else []))
  | .dsRead align dst addr offsets =>
    if ∀ lane : Fin 64, r.exec[lane] → ∀ offset ∈ offsets.head?,
        ((r.vgpr addr)[lane].toNat + offset) % align = 0 then
      .memory .lgkm (.vload .lds dst r.exec (offsets.map fun offset =>
        Vector.ofFn fun lane => some ((r.vgpr addr)[lane].toNat + offset)))
    else .fault
  | .dsWrite align addr words =>
    if ∀ lane : Fin 64, r.exec[lane] → ∀ word ∈ words.head?,
        ((r.vgpr addr)[lane].toNat + word.2) % align = 0 then
      .memory .lgkm (.store .lds ((List.finRange 64).flatMap fun lane =>
        if r.exec[lane] then words.map fun word =>
          ((r.vgpr addr)[lane].toNat + word.2, (r.vgpr word.1)[lane])
        else []) (align / 4))
    else .fault
  -- Section 11.4 requires a full wave and an address aligned to the data size.
  | .dsReadTr16 target dst addr offset =>
    let addresses : Lanes Nat := Vector.ofFn fun lane => (r.vgpr addr)[lane].toNat + offset
    if r.full ∧ ∀ lane : Fin 64, addresses[lane] % 8 = 0 then
      .memory .lgkm (.tload dst addresses (device target).transpose16)
    else .fault
  | .dsReadTr8 .. => match instr.byteLoad? r with
    | none => .fault
    | some byteLoad => .memory .lgkm (.bload byteLoad)
  | .dsBpermute dst addr src offset =>
    .memory .lgkm (.deliver dst r.exec [Vector.ofFn fun lane =>
      let source := Fin.ofNat 64 (((r.vgpr addr)[lane].toNat + offset) / 4)
      if r.exec[source] then (r.vgpr src)[source] else 0])
  -- If several lanes send to one, the highest wins.
  | .dsPermute dst addr src offset =>
    .memory .lgkm (.deliver dst r.exec [Vector.ofFn fun lane =>
      let sender := (List.finRange 64).reverse.find? fun sender =>
        r.exec[sender] && Fin.ofNat 64 (((r.vgpr addr)[sender].toNat + offset) / 4) == lane
      sender.elim 0 fun sender => (r.vgpr src)[sender]])
  -- Both scratch operations count in `VM_CNT` until they complete (section 4.4).
  | .scratchLoad count dst slot =>
    .memory .vm (.deliver dst r.exec ((List.range count).map (r.block (scratchReg + slot) count)))
  | .scratchStore count src slot =>
    .memory .vm (.deliver (scratchReg + slot) r.exec ((List.range count).map (r.block src count)))
  | .trap _ => .fault
  -- LLVM's flat address table expects the lower 48 bits of the aperture base to be zero.
  | .smovSharedBase target dst =>
    .regs (writeS64 dst ((device target).sharedBase ++ (0 : Word))) next
  | .snot64 dst src =>
    let value := Ops.sNotB64 (r.ssrc64 src)
    .regs (writeS64 dst value ++ [.scc (value != 0)]) next
  | .sff1 dst src => .regs [.s dst (Ops.sFf1I32B64 (r.ssrc64 src))] next
  | .mbcnt upper dst a b =>
    .regs [vector dst fun lane =>
      Ops.mbcntU32B32 upper lane.val (r.vsrc lane a) (r.vsrc lane b)] next
  | .addCarry subtract dst carryOut a b carryIn =>
    let result (lane : Fin 64) : Word × Bool :=
      (if subtract then Ops.subbU32 else Ops.addcU32) (r.vsrc lane a) (r.vsrc lane b)
        (r.carry carryIn lane)
    .regs (vector dst (fun lane => (result lane).1) ::
      writeS64 carryOut (BitVec.ofFnLE fun lane : Fin 64 => r.exec[lane] && (result lane).2)) next
  | .shift64 op dst amount value =>
    let shifted (lane : Fin 64) := op.eval (r.vsrc lane amount) (r.vsrc64 lane value)
    .regs [vector dst fun lane => (shifted lane).extractLsb' 0 32,
      vector (dst + 1) fun lane => (shifted lane).extractLsb' 32 32] next
  | .madI64 dst carry a b c =>
    let addend (lane : Fin 64) : BitVec 64 := (r.vgpr (c + 1))[lane] ++ (r.vgpr c)[lane]
    let sum (lane : Fin 64) := Ops.madI64I32 (r.vsrc lane a) (r.vsrc lane b) (addend lane)
    .regs (vector dst (fun lane => (sum lane).extractLsb' 0 32) ::
      vector (dst + 1) (fun lane => (sum lane).extractLsb' 32 32) ::
      writeS64 carry (BitVec.ofFnLE fun lane : Fin 64 =>
        r.exec[lane] && Ops.madI64Carry (r.vsrc lane a) (r.vsrc lane b) (addend lane))) next
  | .load count dst address =>
    match r.locate address with
    | none => .fault
    | some location => location.issue
      (.vload location.space dst r.exec ((List.range count).map fun k => location.address (4 * k)))
  | .store count src address =>
    match r.locate address with
    | none => .fault
    | some location => location.issue (.store location.space ((List.finRange 64).flatMap fun lane =>
      if r.exec[lane] then (List.range count).filterMap fun k =>
        (location.address (4 * k))[lane].map (·, (r.block src count k)[lane])
      else []) count)
  | .narrowLoad form dst address =>
    match r.locate address with
    | none => .fault
    | some location =>
      location.issue (.nload location.space form dst r.exec (location.address 0)
        (match form.place with
          | .word => Vector.replicate 64 0
          | .half .. => r.vgpr dst))
  | .narrowStore short upper src address =>
    match r.locate address with
    | none => .fault
    | some location =>
      let value (lane : Fin 64) := (r.vgpr src)[lane] >>> (if upper then 16 else 0)
      location.issue (.nstore location.space short ((List.finRange 64).filterMap fun lane =>
        if r.exec[lane] then (location.address 0)[lane].map (·, value lane) else none))
  | .atomic op result address data compare =>
    match r.locate address with
    | none => .fault
    | some location => location.issue <| Atomic.pending
      { space := location.space, addresses := location.address 0, mask := r.exec, result
        action := .word op (r.vgpr data)
          (if op = .cmpswap then r.vgpr compare else Vector.replicate 64 0) }
  | .wideAtomic op result address data compare =>
    match r.locate address with
    | none => .fault
    | some location =>
      let pair (first : VReg) : Lanes (BitVec 64) :=
        Vector.ofFn fun lane => (r.vgpr (first + 1))[lane] ++ (r.vgpr first)[lane]
      location.issue <| Atomic.pending
        { space := location.space, addresses := location.address 0, mask := r.exec, result
          action := .wide op (pair data)
            (match op with
              | .cmpswap => pair compare
              | _ => Vector.replicate 64 0) }

end AMDGPU
