import AMDGPU.Semantics.Float32
import Batteries.Data.BitVec.Lemmas

/-!
Per-lane results of integer opcodes, transcribed from the pseudocode of the CDNA3 and CDNA4 ISA
manuals. The opcode numbers and sections (12.x) are the same in both manuals. `Instr.effect` uses these
functions.
-/

namespace AMDGPU.Lowering.Ops

/-! ### VOP1 and VOP2, sections 12.8 and 12.7 -/

/-- `V_NOT_B32`, VOP1 43. -/
def notB32 (a : Word) : Word := ~~~a

/-- `V_FFBH_U32`, VOP1 45: leading zeros, or -1 without a one bit. -/
def ffbhU32 (a : Word) : Word :=
  match (List.range 32).find? fun i => a.getLsbD (31 - i) with
  | some i => BitVec.ofNat 32 i
  | none => BitVec.allOnes 32

/-- `V_FFBH_I32`, VOP1 47: leading bits equal to the sign, or -1 when all bits are equal. The search
starts at 1. -/
def ffbhI32 (a : Word) : Word :=
  match (List.range' 1 31).find? fun i => a.getLsbD (31 - i) != a.getLsbD 31 with
  | some i => BitVec.ofNat 32 i
  | none => BitVec.allOnes 32

/-- `V_MIN_I32`, VOP2 12. -/
def minI32 (a b : Word) : Word := if a.slt b then a else b

/-- `V_MAX_I32`, VOP2 13. -/
def maxI32 (a b : Word) : Word := if b.sle a then a else b

/-- `V_MIN_U32`, VOP2 14. -/
def minU32 (a b : Word) : Word := if a.ult b then a else b

/-- `V_MAX_U32`, VOP2 15. -/
def maxU32 (a b : Word) : Word := if b.ule a then a else b

/-- `V_ASHRREV_I32`, VOP2 17: the amount is the first operand, modulo 32. -/
def ashrrevI32 (amount a : Word) : Word := a.sshiftRight (amount.toNat % 32)

/-- `V_SUB_U32`, VOP2 53. -/
def subU32 (a b : Word) : Word := a - b

/-- `V_ADD_CO_U32` and `V_ADDC_CO_U32`, VOP2 25 and 28: the sum and the carry out. The first has no
carry in. -/
def addcU32 (a b : Word) (carry : Bool) : Word × Bool :=
  let sum := a.toNat + b.toNat + carry.toNat
  (BitVec.ofNat 32 sum, decide (2 ^ 32 ≤ sum))

/-- `V_SUB_CO_U32` and `V_SUBB_CO_U32`, VOP2 26 and 29: the difference and the borrow out. The first
has no borrow in. -/
def subbU32 (a b : Word) (borrow : Bool) : Word × Bool :=
  (a - b - BitVec.ofNat 32 borrow.toNat, decide (a.toNat < b.toNat + borrow.toNat))

/-- The order of two values. False when either is NaN. -/
def Value.less : Value → Value → Bool
  | .nan, _ | _, .nan => false
  | .inf true, .inf true | .inf false, _ => false
  | .inf true, _ => true
  | _, .inf negative => !negative
  | .finite a x, .finite b y => decide (F32.signed a x < F32.signed b y)

def isNaN (a : Word) : Bool := F32.decode a = .nan

/-- A NaN whose highest mantissa bit is clear. -/
def isSignalingNaN (a : Word) : Bool := isNaN a && !a.getLsbD 22

def negativeZero : Word := 0x80000000

/-- `V_MIN_F32`, VOP2 10, with `WAVE_MODE.IEEE` as `ieee`. Subnormal inputs are kept. The bits of a
NaN result only mark it, `FOp2.eval` leaves them unspecified. -/
def minF32 (ieee : Bool) (a b : Word) : Word :=
  if ieee && isSignalingNaN a then a ||| 0x00400000
  else if ieee && isSignalingNaN b then b ||| 0x00400000
  else if isNaN a then b
  else if isNaN b then a
  else if a = 0 ∧ b = negativeZero then b
  else if a = negativeZero ∧ b = 0 then a
  else if Value.less (F32.decode a) (F32.decode b) then a else b

/-- `V_MUL_I32_I24`, VOP2 6. -/
def mulI24 (a b : Word) : Word :=
  (a.extractLsb' 0 24).signExtend 32 * (b.extractLsb' 0 24).signExtend 32

/-- 16-bit results. Up to GFX9 these operations clear the upper half (LLVM, `zeroesHigh16BitsOfDest`). -/
def wide16 (a : BitVec 16) : Word := a.setWidth 32

/-- `V_ADD_U16`, `V_SUB_U16`, `V_LSHLREV_B16` and `V_LSHRREV_B16`, VOP2 38, 39, 42 and 43. -/
def addU16 (a b : Word) : Word := wide16 (a.extractLsb' 0 16 + b.extractLsb' 0 16)
def subU16 (a b : Word) : Word := wide16 (a.extractLsb' 0 16 - b.extractLsb' 0 16)
def lshlrevB16 (amount a : Word) : Word := wide16 (a.extractLsb' 0 16 <<< (amount.toNat % 16))
def lshrrevB16 (amount a : Word) : Word := wide16 (a.extractLsb' 0 16 >>> (amount.toNat % 16))

/-- `V_MUL_LO_U16`, VOP2 41. -/
def mulLoU16 (a b : Word) : Word := wide16 (a.extractLsb' 0 16 * b.extractLsb' 0 16)

/-! ### VOP3, section 12.11 -/

/-- The distance of two unsigned 16-bit numbers. -/
def distance16 (a b : BitVec 16) : Word := wide16 (if b.ult a then a - b else b - a)

/-- `V_SAD_U16`, VOP3 475. -/
def sadU16 (a b c : Word) : Word :=
  c + distance16 (a.extractLsb' 0 16) (b.extractLsb' 0 16) + distance16 (a.extractLsb' 16 16) (b.extractLsb' 16 16)

/-- `V_MED3_I32`, VOP3 471. -/
def med3I32 (a b c : Word) : Word :=
  let largest := maxI32 (maxI32 a b) c
  if largest = a then maxI32 b c else if largest = b then maxI32 a c else maxI32 a b

/-- `V_BFE_U32`, VOP3 456: offset and size modulo 32. -/
def bfeU32 (a offset size : Word) : Word :=
  (a >>> (offset.toNat % 32)) &&& (((1 : Word) <<< (size.toNat % 32)) - 1)

/-- `V_BFI_B32`, VOP3 458: `a` where the mask is set, else `b`. -/
def bfiB32 (mask a b : Word) : Word := (mask &&& a) ||| (~~~mask &&& b)

/-- `V_ALIGNBIT_B32`, VOP3 462: the first operand is the high word. -/
def alignbitB32 (high low amount : Word) : Word :=
  ((high ++ low) >>> (amount.toNat % 32)).extractLsb' 0 32

/-- `V_MAD_I64_I32`, VOP3 489, without its carry out. See `madI64Carry`. -/
def madI64I32 (a b : Word) (c : BitVec 64) : BitVec 64 := a.signExtend 64 * b.signExtend 64 + c

/-- The carry out of `V_MAD_I64_I32`: bit 64 of the sum in 65 bits. -/
def madI64Carry (a b : Word) (c : BitVec 64) : Bool :=
  (a.signExtend 65 * b.signExtend 65 + c.signExtend 65).msb

/-- `V_MUL_HI_U32`, VOP3 646. -/
def mulHiU32 (a b : Word) : Word := BitVec.ofNat 32 (a.toNat * b.toNat / 2 ^ 32)

/-- `V_MUL_HI_I32`, VOP3 647. -/
def mulHiI32 (a b : Word) : Word := BitVec.ofInt 32 (a.toInt * b.toInt / 2 ^ 32)

/-- `V_BCNT_U32_B32`, VOP3 651: the one bits of `a`, added to `b`. -/
def bcntU32B32 (a b : Word) : Word :=
  b + BitVec.ofNat 32 ((List.range 32).countP a.getLsbD)

/-- `V_MBCNT_LO_U32_B32` and, with `upper`, `V_MBCNT_HI_U32_B32`, VOP3 652 and 653: the one bits of
`mask` that belong to lanes below `lane`, added to `b`. -/
def mbcntU32B32 (upper : Bool) (lane : Nat) (mask b : Word) : Word :=
  let below := (List.range 32).countP fun bit =>
    mask.getLsbD bit && decide (bit + (if upper then 32 else 0) < lane)
  b + BitVec.ofNat 32 below

/-- `V_BFM_B32`, VOP3 659: `size` ones from bit `offset`, both modulo 32. -/
def bfmB32 (size offset : Word) : Word :=
  ((1 : Word) <<< (size.toNat % 32) - 1) <<< (offset.toNat % 32)

/-- `V_LSHLREV_B64`, VOP3 655: the amount is the first operand, modulo 64. -/
def lshlrevB64 (amount : Word) (a : BitVec 64) : BitVec 64 := a <<< (amount.toNat % 64)

/-- `V_LSHRREV_B64`, VOP3 656. -/
def lshrrevB64 (amount : Word) (a : BitVec 64) : BitVec 64 := a >>> (amount.toNat % 64)

/-- `V_ASHRREV_I64`, VOP3 657. -/
def ashrrevI64 (amount : Word) (a : BitVec 64) : BitVec 64 := a.sshiftRight (amount.toNat % 64)

/-! ### VOP3P, section 12.10 -/

/-- `V_PK_ADD_U16`, VOP3P 10. -/
def pkAddU16 (a b : Word) : Word :=
  (a.extractLsb' 16 16 + b.extractLsb' 16 16) ++ (a.extractLsb' 0 16 + b.extractLsb' 0 16)

/-- `V_PK_SUB_U16`, VOP3P 11. -/
def pkSubU16 (a b : Word) : Word :=
  (a.extractLsb' 16 16 - b.extractLsb' 16 16) ++ (a.extractLsb' 0 16 - b.extractLsb' 0 16)

/-! ### Comparisons, section 12.9

The result is the lane's bit. An inactive lane's bit is 0. -/

inductive Compare | lt | eq | le | gt | ne | ge
  deriving DecidableEq, Repr

/-- `V_CMP_{LT,EQ,LE,GT,NE,GE}_I32`, VOPC 193 to 198. -/
def cmpI32 : Compare → Word → Word → Bool
  | .lt, a, b => a.slt b
  | .eq, a, b => a == b
  | .le, a, b => a.sle b
  | .gt, a, b => b.slt a
  | .ne, a, b => a != b
  | .ge, a, b => b.sle a

/-- `V_CMP_{LT,EQ,LE,GT,NE,GE}_U32`, VOPC 201 to 206. -/
def cmpU32 : Compare → Word → Word → Bool
  | .lt, a, b => a.ult b
  | .eq, a, b => a == b
  | .le, a, b => a.ule b
  | .gt, a, b => b.ult a
  | .ne, a, b => a != b
  | .ge, a, b => b.ule a

/-- `V_CMP_{LT,EQ,LE,GT,NE,GE}_U16`, VOPC 169 to 174, on the lower halves. -/
def cmpU16 (compare : Compare) (a b : Word) : Bool :=
  cmpU32 compare (wide16 (a.extractLsb' 0 16)) (wide16 (b.extractLsb' 0 16))

/-- `V_CMP_*_I64` and `V_CMP_*_U64`, VOPC 225 to 230 and 233 to 238. -/
def cmp64 (signed : Bool) : Compare → BitVec 64 → BitVec 64 → Bool
  | .lt, a, b => if signed then a.slt b else a.ult b
  | .eq, a, b => a == b
  | .le, a, b => if signed then a.sle b else a.ule b
  | .gt, a, b => if signed then b.slt a else b.ult a
  | .ne, a, b => a != b
  | .ge, a, b => if signed then b.sle a else b.ule a

/-- `V_CMP_O_F32` and `V_CMP_U_F32`, VOPC 71 and 72: neither operand is NaN, or one is. -/
def cmpOrderedF32 (a b : Word) : Bool := !isNaN a && !isNaN b
def cmpUnorderedF32 (a b : Word) : Bool := isNaN a || isNaN b

/-! ### SOP1 and SOP2, sections 12.3 and 12.1

`SCC` becomes whether the result is nonzero. -/

/-- `S_BITSET1_B32`, SOP1 26: the destination with one bit set. It leaves `SCC` alone. -/
def sBitset1B32 (old bit : Word) : Word := old ||| (1 : Word) <<< (bit.toNat % 32)

/-- `S_NOT_B64`, SOP1 5. -/
def sNotB64 (a : BitVec 64) : BitVec 64 := ~~~a

/-- `S_FF1_I32_B64`, SOP1 17: the lowest one bit, or -1 without one. It leaves `SCC` alone. -/
def sFf1I32B64 (a : BitVec 64) : Word :=
  match (List.range 64).find? a.getLsbD with
  | some i => BitVec.ofNat 32 i
  | none => BitVec.allOnes 32

/-- `S_XOR_B64`, SOP2 17. -/
def sXorB64 (a b : BitVec 64) : BitVec 64 := a ^^^ b

end AMDGPU.Lowering.Ops
