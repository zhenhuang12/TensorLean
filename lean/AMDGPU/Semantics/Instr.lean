import AMDGPU.Semantics.Matrix
import AMDGPU.Semantics.Ops

/-!
Decoded instructions of the CDNA wave64 targets. Scalar registers use the operand numbering of
the ISA, so `VCC` is 106 and 107, `M0` is 124 and `EXEC` is 126 and 127. Encoded modifiers that an instruction
here does not carry are rejected by the decoder.

Vector registers 0 to 255 are the VGPRs and 256 to 511 the accumulator registers, which the
instructions modeled here treat alike. From 512 on they stand for the dwords of scratch memory at
constant offsets. That memory is private to a lane, so it behaves like registers.
-/

namespace AMDGPU

abbrev SReg := Nat
abbrev VReg := Nat

def vccReg : SReg := 106
def execReg : SReg := 126
def m0Reg : SReg := 124
def accReg : VReg := 256
def scratchReg : VReg := 512

inductive SSrc where
  | reg (index : SReg)
  | lit (value : Word)
  deriving DecidableEq, Repr

/-- A 64-bit scalar operand. A literal is extended as the instruction specifies. -/
inductive SSrc64 where
  | reg (low : SReg)
  | lit (value : BitVec 64)
  deriving DecidableEq, Repr

inductive VSrc where
  | vgpr (index : VReg)
  | scalar (source : SSrc)
  deriving DecidableEq, Repr

/-- A 64-bit operand of a vector instruction. -/
inductive VSrc64 where
  | vgpr (low : VReg)
  | scalar (source : SSrc64)
  deriving DecidableEq, Repr

/-- A floating-point operand, negated where `negative` is set. -/
structure FSrc where
  source : VSrc
  negative : Bool := false
  deriving DecidableEq, Repr

/-- A binary64 operand. `NEG` flips the sign bit. -/
structure FSrc64 where
  source : VSrc64
  negative : Bool := false
  deriving DecidableEq, Repr

/-- The operands of both halves of a packed 32-bit operation, after `OP_SEL` and `NEG`. -/
structure PkSrc where
  low : FSrc
  high : FSrc
  deriving DecidableEq, Repr

/-- A float operand of a comparison, whose modifiers only change the sign bit. -/
structure SignSrc where
  source : VSrc
  absolute : Bool
  negative : Bool
  deriving DecidableEq, Repr

/-- An operand of `V_FMA_MIX_F32`: a binary32 number, or the lower or upper binary16 number of a register. -/
structure MixSrc where
  source : VSrc
  half : Option Bool := none
  negative : Bool := false
  deriving DecidableEq, Repr

/-- The part of a register that SDWA selects. -/
inductive Select
  | word
  | half (upper : Bool)
  | byte (index : Fin 4)
  deriving DecidableEq, Repr

/-- An SDWA operand: the selected part, extended to 32 bits. -/
structure SubSrc where
  source : VSrc
  select : Select := .word
  signed : Bool := false
  deriving DecidableEq, Repr

inductive Cond | scc0 | scc1 | vccz | vccnz | execz | execnz
  deriving DecidableEq, Repr

/-- `lshlAddU32` shifts the first operand by 1 to 4. The bit field operations take the offset from bits 0
to 4 and the width from bits 16 to 22 of the second operand. -/
inductive SOp2
  | addI32 | subI32 | mulI32 | andB32 | lshlB32 | lshrB32 | ashrI32
  | addU32 | subU32 | minI32 | minU32 | orB32 | xorB32 | andn2B32
  | bfeU32 | bfeI32 | mulHiU32 | mulHiI32 | lshlAddU32 (shift : Nat)
  | maxI32 (target : Target) | maxU32 (target : Target)
  /-- `S_BITSET1_B32`, whose first operand is its destination. -/
  | bitset1B32
  deriving DecidableEq, Repr

inductive SOp1 | not | abs
  deriving DecidableEq, Repr

inductive SaveOp | and | or | andn2
  deriving DecidableEq, Repr

inductive SOp64 | or | andn2 | xor | nor | orn2
  deriving DecidableEq, Repr

/-- 64-bit shifts, whose first operand is the amount. -/
inductive VShift64 | lshl | lshr | ashr
  deriving DecidableEq, Repr

inductive SCmp
  | lgU32 | gtI32 | geI32 | ltI32 | bitcmp0 | leI32 | gtU32 | geU32 | ltU32 | leU32 | bitcmp1
  deriving DecidableEq, Repr

inductive VOp1 | mov | bfrev | not | ffbhU32 | ffbhI32
  deriving DecidableEq, Repr

/-- `andWord1` is `V_AND_B32` with SDWA selecting the upper half of the first operand. -/
inductive VOp2
  | and | or | xor | lshlrev | lshrrev | addU32 | mulLoU32 | mulU24 | andWord1
  | cvtPkBf16 (target : Target)
  /-- With binary32 denormals flushed, as gfx950 does in that mode. -/
  | cvtPkBf16Flush (target : Target)
  /-- With `FP16_OVFL` set. -/
  | cvtPkBf16Clamp (target : Target)
  | minI32 | maxI32 | minU32 | maxU32 | ashrrev | subU32 | mulHiU32 | mulHiI32 | bcnt | bfm
  | pkAddU16 | pkSubU16 | mulI24 | lshlrevB16 | lshrrevB16 | addU16 | subU16
  /-- `V_SUB_U32` with `CLAMP`: zero in place of a negative difference. -/
  | subClampU32
  | mulLoU16
  | packB32F16 (target : Target)
  | cvtPkF16F32 (target : Target)
  deriving DecidableEq, Repr

inductive VOp3
  | addLshl | add3 | xad | lshlAdd | lshlOr | andOr | or3 | bfeI32 | perm | bfeU32 | bfi | alignbit
  | bitop3 (table : BitVec 8) | min3I32 | med3I32 | madU24 | bitop3Half (target : Target) (table : BitVec 8)
  | sadU16
  deriving DecidableEq, Repr

/-- `ldexp` takes an integer second operand. -/
inductive FOp2 | add | mul | max | min | ldexp | subrev
  deriving DecidableEq, Repr

/-- One-operand operations with an exact definition. Integer and binary16 operands have no `NEG`. -/
inductive FOp1
  | floor | ceil | trunc | rndne | cvtF32I32 | cvtF32U32 | cvtI32F32 | cvtU32F32 | cvtF16F32 | cvtF32F16
  | cvtF32Bf16
  deriving DecidableEq, Repr

inductive FOp3 | fma | max3 | maximum3
  deriving DecidableEq, Repr

/-- `V_CMP_GT_I32` is the separate instruction `vcmpGtI32`. -/
inductive VCmp
  | eqF32 | gtF32 | neqF32 | ordF32 | unordF32
  | ltF32 | leF32 | geF32 | lgF32 | ngeF32 | nlgF32 | ngtF32 | nleF32 | nltF32
  | i32 (compare : Lowering.Ops.Compare) | u32 (compare : Lowering.Ops.Compare)
  | u16 (compare : Lowering.Ops.Compare)
  deriving DecidableEq, Repr

/-- Approximate operations ("trans" operations in table 12). -/
inductive ApproxOp | exp | log | rcp | sqrt | rsq | rcpIflag
  deriving DecidableEq, Repr

inductive PkOp2 | add | mul
  deriving DecidableEq, Repr

/-- Binary32 operations that depend on the denormal mode, for `Instr.flush`. -/
inductive FlushOp
  | one (op : FOp1)
  | two (op : FOp2) (clamp : Bool)
  | three (op : FOp3) (clamp : Bool)
  | divFixup
  deriving DecidableEq, Repr

inductive FlushPk | two (op : PkOp2) | fma
  deriving DecidableEq, Repr

/-- DPP lane selections. Rows have 16 lanes. -/
inductive Dpp where
  | quadPerm (s0 s1 s2 s3 : Fin 4)
  | rowRor (count : Fin 16)
  | rowHalfMirror | rowMirror
  /-- Lanes without a source in their row read zero, as with every other selection under bound control 1. -/
  | rowShr (count : Fin 16)
  /-- The last lane of the previous row, or lane 31 for the last two rows. The manual's rule has no other
  case: the remaining lanes keep their own operand, as gfx942 shows. -/
  | rowBcast15 | rowBcast31
  deriving DecidableEq, Repr

/-- Where a vector memory instruction finds the data of a lane. -/
inductive Address where
  | buffer (addr : VReg) (resource : SReg) (offset : Nat)
  /-- With an offset from a scalar register. -/
  | bufferBase (target : Target) (addr : VReg) (resource : SReg) (base : SSrc) (offset : Nat)
  /-- Record `addr` of a structured buffer, for an access of `bytes` bytes that fits into a record. -/
  | bufferIndex (addr : VReg) (resource : SReg) (bytes : Nat)
  | lds (addr : VReg) (offset : Nat)
  /-- `addr` is the first register of a 64-bit address. -/
  | global (addr : VReg) (offset : Int)
  /-- A 64-bit scalar base and an unsigned 32-bit offset for each lane. -/
  | globalBase (base : SReg) (addr : VReg) (offset : Int)
  | flat (target : Target) (addr : VReg) (offset : Nat)
  deriving DecidableEq, Repr

/-- Where the result of an 8- or 16-bit load goes: a whole register, or one half (D16). -/
inductive Place
  | word
  | half (target : Target) (upper : Bool)
  deriving DecidableEq, Repr

/-- An 8-bit load or, with `short`, a 16-bit load. -/
structure NarrowLoad where
  short : Bool
  signed : Bool
  place : Place
  deriving DecidableEq, Repr

/-- Atomic operations on 32-bit words. `addF32Global` is `ADD_F32` outside LDS, which flushes
denormals whatever the mode says. -/
inductive AtomicOp
  | swap | cmpswap | add | sub | rsub | smin | umin | smax | umax | and | or | xor | inc | dec
  | addF32 (target : Target) | addF32Global (target : Target)
  /-- Two BF16 additions in one word. -/
  | pkAddBf16 (target : Target)
  deriving DecidableEq, Repr

/-- Atomic operations on 64-bit words, the `_X2` ones and `ADD_F64`. -/
inductive WideAtomicOp
  | add | cmpswap | swap | sub | smin | umin | smax | umax | and | or | xor | inc | dec
  | addF64 (target : Target)
  deriving DecidableEq, Repr

/-- An operand of a binary16 operation: one half of a register or constant. -/
structure HalfSrc where
  source : VSrc
  upper : Bool := false
  negative : Bool := false
  deriving DecidableEq, Repr

/-- `BUFFER_WBL2` and `BUFFER_INV` with `SC1` set (CDNA3 ISA, tables 50 and 51, CDNA4 ISA, tables 51 and 52). -/
inductive CacheOp | writeBack | invalidate
  deriving DecidableEq, Repr

inductive Instr where
  /-- Idle for `states` wait states. -/
  | nop (states : Nat)
  /-- Write the L2 cache back, or invalidate the vector L1 cache and what the L2 cache holds of other memory. -/
  | cacheControl (op : CacheOp)
  | branch (offset : Int)
  | endpgm
  | barrier
  /-- Wait until at most `vm` vector-memory operations are outstanding, and with `lgkm` until every
  LDS and scalar-memory operation is complete. Partial `lgkm` waits are not decoded, because a
  scalar load may count twice. -/
  | waitcnt (vm : Option Nat) (lgkm : Bool)
  | smov (dst : SReg) (src : SSrc)
  | smov64 (dst : SReg) (src : SSrc64)
  | sop2 (op : SOp2) (dst : SReg) (a b : SSrc)
  | sand64 (dst : SReg) (a b : SSrc64)
  | scselect64 (dst : SReg) (a b : SSrc64)
  | scmpEqU32 (a b : SSrc)
  | sload (count : Nat) (dst base : SReg) (offset : Nat)
  | readfirstlane (dst : SReg) (src : VReg)
  | vop1 (op : VOp1) (dst : VReg) (a : VSrc)
  | vop2 (op : VOp2) (dst : VReg) (a b : VSrc)
  | vop3 (op : VOp3) (dst : VReg) (a b c : VSrc)
  | vcmpGtI32 (dst : SReg) (a b : VSrc)
  | vcndmask (dst : VReg) (a b : VSrc) (mask : SReg)
  | movDpp (dst src : VReg) (select : Dpp)
  /-- Packed operations take consecutive registers. -/
  | pk2 (target : Target) (op : PkOp2) (dst a b : VReg)
  | pkFma (target : Target) (dst a b c : VReg)
  | bufferLoad (count : Nat) (dst addr : VReg) (resource : SReg) (offset : Nat)
  | bufferStore (src addr : VReg) (resource : SReg) (offset : Nat)
  | dsWrite64 (addr data : VReg) (offset : Nat)
  | dsRead32 (dst addr : VReg) (offset : Nat)
  | cbranch (cond : Cond) (offset : Int)
  /-- Wait until the LDS and scalar-memory counter is at most `count`, which is positive. -/
  | waitLgkm (count : Nat)
  /-- Both partial waits. -/
  | waitBoth (vm lgkm : Nat)
  | sop1 (op : SOp1) (dst : SReg) (a : SSrc)
  /-- `S_ADDC_U32` and `S_SUBB_U32`, with the carry or borrow in `SCC`. -/
  | saddCarry (subtract : Bool) (dst : SReg) (a b : SSrc)
  | sshift64 (op : VShift64) (dst : SReg) (value : SSrc64) (amount : SSrc)
  | scmp64 (equal : Bool) (a b : SSrc64)
  /-- Save `EXEC` in `dst` and combine it with `src`. -/
  | saveexec (op : SaveOp) (dst : SReg) (src : SSrc64)
  | sop64 (op : SOp64) (dst : SReg) (a b : SSrc64)
  | scselect32 (dst : SReg) (a b : SSrc)
  | scmp (op : SCmp) (a b : SSrc)
  /-- Lane moves ignore `EXEC`. -/
  | readlane (dst : SReg) (src : VReg) (lane : SSrc)
  | writelane (dst : VReg) (src lane : SSrc)
  | fop2 (target : Target) (op : FOp2) (dst : VReg) (a b : FSrc)
  | fop3 (target : Target) (op : FOp3) (dst : VReg) (a b c : FSrc)
  | fop1 (target : Target) (op : FOp1) (dst : VReg) (a : FSrc)
  /-- Results clamped to [0, 1]. -/
  | fclamp2 (target : Target) (op : FOp2) (dst : VReg) (a b : FSrc)
  | fclamp3 (target : Target) (op : FOp3) (dst : VReg) (a b c : FSrc)
  /-- `V_ADD_F32` with the first operand fetched from another lane. -/
  | addDpp (target : Target) (dst a b : VReg) (select : Dpp)
  | vcmp (op : VCmp) (dst : SReg) (a b : VSrc)
  | approx (target : Target) (op : ApproxOp) (dst : VReg) (a : VSrc)
  | divScale (target : Target) (dst : VReg) (mask : SReg) (value denominator numerator : VSrc)
  | divFmas (target : Target) (dst : VReg) (a b c : VSrc)
  | divFixup (target : Target) (dst : VReg) (value denominator numerator : VSrc)
  /-- `c` is the first register of a pair. `carry` receives the carry-out. -/
  | madU64 (dst : VReg) (carry : SReg) (a b : VSrc) (c : VReg)
  | pkSel2 (target : Target) (op : PkOp2) (dst : VReg) (a b : PkSrc)
  | pkSelFma (target : Target) (dst : VReg) (a b c : PkSrc)
  | pkMov (dst : VReg) (low high : VSrc)
  | permlane32Swap (a b : VReg)
  | permlane16Swap (a b : VReg)
  | vmov64 (dst : VReg) (src : VSrc64)
  | lshlAdd64 (dst : VReg) (a : VSrc64) (shift : Nat) (b : VSrc64)
  | vcmp64 (signed : Bool) (compare : Lowering.Ops.Compare) (dst : SReg) (a b : VSrc64)
  /-- A float comparison with `ABS` or `NEG`. -/
  | vcmpSign (op : VCmp) (dst : SReg) (a b : SignSrc)
  /-- Binary64 operations. `V_DIV_SCALE_F64` and `V_DIV_FMAS_F64` have their own instructions, for their mask. -/
  | f64 (target : Target) (op : F64Op) (dst : VReg) (a b c : FSrc64)
  | f64Scale (target : Target) (dst : VReg) (mask : SReg) (value denominator numerator : FSrc64)
  | f64Fmas (target : Target) (dst : VReg) (a b c : FSrc64)
  /-- With `flush`, a denormal binary32 result or operand becomes zero. -/
  | cvtF32F64 (target : Target) (flush : Bool) (dst : VReg) (a : FSrc64)
  | cvtF64F32 (target : Target) (flush : Bool) (dst : VReg) (a : VSrc)
  | vcmpLtF64 (dst : SReg) (a b : FSrc64)
  /-- `V_LDEXP_F64`, whose second operand is a 32-bit integer. -/
  | f64Ldexp (target : Target) (dst : VReg) (a : FSrc64) (power : VSrc)
  | cvtIntF64 (signed : Bool) (dst : VReg) (a : FSrc64)
  | cvtF64Int (signed : Bool) (dst : VReg) (a : VSrc)
  /-- Every comparison of binary64 values but `V_CMP_LT_F64`, by the outcomes of `F64.compare`. -/
  | vcmpF64 (accept : BitVec 4) (dst : SReg) (a b : FSrc64)
  /-- The result goes to the lower or `upper` half of `dst`. -/
  | f16 (target : Target) (op : F16Op) (upper : Bool) (dst : VReg) (a b c : HalfSrc)
  /-- Two operations at once, with the operands of the lower half first. -/
  | pkF16 (target : Target) (op : F16Op) (dst : VReg) (a b c : HalfSrc × HalfSrc)
  /-- `V_CVT_PK_BF8_F32`, like `packFp8`. -/
  | packBf8 (target : Target) (clamp upper : Bool) (dst a b : VReg)
  /-- A buffer load of `count` dwords for each lane that puts them into LDS, from the address in `M0` on. All
  lanes add `base` to their offset. Its meaning is `Instr.transfer?`. -/
  | ldsLoad (target : Target) (count : Nat) (addr : VReg) (resource : SReg) (base : SSrc := .lit 0)
  /-- `S_SETREG_IMM32_B32` on `MODE`. The mode is no part of the state: `Decode.codeInMode` gives every
  instruction the meaning it has in its mode and sets `resolved`. Otherwise the instruction faults. -/
  | setMode (offset width value : Nat) (resolved : Bool)
  /-- The operations of `fop1`, `fop2`, `fop3` and `divFixup` with binary32 denormals flushed. Unused operands
  are zero. -/
  | flush (target : Target) (op : FlushOp) (dst : VReg) (a b c : FSrc)
  | flushCompare (op : VCmp) (dst : SReg) (a b : SignSrc)
  | flushPacked (target : Target) (op : FlushPk) (dst : VReg) (a b c : PkSrc)
  | flushScale (target : Target) (dst : VReg) (mask : SReg) (value denominator numerator : VSrc)
  | flushFmas (target : Target) (dst : VReg) (a b c : VSrc)
  /-- The result goes to `place`, with zeros around it. -/
  | sdwa (op : VOp2) (dst : VReg) (a b : SubSrc) (place : Select)
  | cndmaskSdwa (dst : VReg) (a b : SubSrc) (mask : SReg)
  /-- `movDpp` that only writes the rows of 16 lanes in `rows`. -/
  | movDppRows (rows : BitVec 4) (dst src : VReg) (select : Dpp)
  /-- A conversion of a selected part of a register. -/
  | cvtSdwa (target : Target) (op : FOp1) (dst : VReg) (a : SubSrc)
  | vcmpSdwa (op : VCmp) (dst : SReg) (a b : SubSrc)
  /-- `V_CNDMASK_B32` with `ABS` or `NEG`. -/
  | cndmaskSign (dst : VReg) (a b : SignSrc) (mask : SReg)
  /-- `movDpp` with bound control 0: a lane without an active source keeps its value. -/
  | movDppKeep (dst src : VReg) (select : Dpp)
  /-- A float operation on a DPP operand. With `flush`, denormals are flushed. With `keep`, bound control is 0. -/
  | fop2Dpp (target : Target) (flush keep : Bool) (op : FOp2) (dst a b : VReg) (select : Dpp)
  /-- `V_FMA_MIX_F32`, which the manuals call `V_MAD_MIX_F32`. With `flush`, binary32 denormals are flushed. -/
  | fmaMix (target : Target) (flush : Bool) (dst : VReg) (a b c : MixSrc)
  /-- `S_SET_GPR_IDX_ON` for the first source operand. It puts the index into `M0`. -/
  | indexOn (src : SSrc)
  /-- `V_MOV_B32` with VGPR indexing: the source is register `src` plus the index in `M0`. An index that leads to
  register `limit` or beyond has no meaning. -/
  | movIndexed (limit : Nat) (dst src : VReg)
  /-- `sload` with an offset from a scalar register and a constant one. -/
  | sloadOffset (count : Nat) (dst base offset : SReg) (constant : Nat)
  | dsPermute (dst addr src : VReg) (offset : Nat)
  /-- `V_MAD_U64_U32` and, with `signed`, `V_MAD_I64_I32` with a constant addend. -/
  | madConst (signed : Bool) (dst : VReg) (carry : SReg) (a b : VSrc) (c : BitVec 64)
  /-- `D = A * B + C`. Without a register, `C` is a constant. -/
  | mfma (target : Target) (shape : MfmaShape) (dst a b : VReg) (c : VReg ⊕ Word)
  | matrix (target : Target) (form : MatrixForm) (dst a b : VReg) (c : VReg ⊕ Word)
  /-- `V_MFMA_SCALE_F32_*`: each scale is a byte of a register. -/
  | matrixScaled (target : Target) (form : MatrixForm) (dst a b : VReg) (c : VReg ⊕ Word)
    (scaleA scaleB : VReg × Fin 4)
  /-- `V_CVT_PK_FP8_F32` and, with a scale, `V_CVT_SCALEF32_PK_FP8_F32`. The result goes to the lower or `upper`
  half of `dst`. `clamp` is `FP16_OVFL`. -/
  | packFp8 (target : Target) (clamp upper : Bool) (dst a b : VReg) (scale : Option VSrc)
  /-- `V_CVT_PK_F32_FP8` and, with a scale, `V_CVT_SCALEF32_PK_F32_FP8` of one half of `src`. -/
  | unpackFp8 (target : Target) (upper : Bool) (dst src : VReg) (scale : Option VSrc)
  | bufferStores (count : Nat) (src addr : VReg) (resource : SReg) (offset : Nat)
  /-- LDS words at `offsets` from the address, each part aligned to `align` bytes. -/
  | dsRead (align : Nat) (dst addr : VReg) (offsets : List Nat)
  | dsWrite (align : Nat) (addr : VReg) (words : List (VReg × Nat))
  | dsReadTr16 (target : Target) (dst addr : VReg) (offset : Nat)
  /-- Its meaning is `Instr.byteLoad?`. -/
  | dsReadTr8 (target : Target) (dst addr : VReg) (offset : Nat)
  | dsBpermute (dst addr src : VReg) (offset : Nat)
  /-- `slot` counts dwords of scratch memory. -/
  | scratchLoad (count : Nat) (dst : VReg) (slot : Nat)
  | scratchStore (count : Nat) (src : VReg) (slot : Nat)
  /-- `S_TRAP`. No trap handler is modeled, so it ends the model's description of the program. -/
  | trap (id : Nat)
  /-- `S_MOV_B64` of `src_shared_base`, operand 235: the first flat address of LDS. -/
  | smovSharedBase (target : Target) (dst : SReg)
  | snot64 (dst : SReg) (src : SSrc64)
  | sff1 (dst : SReg) (src : SSrc64)
  /-- Count the mask bits of lower lanes, in the lower or `upper` half of the wave. -/
  | mbcnt (upper : Bool) (dst : VReg) (a b : VSrc)
  /-- `carryOut` receives the carry or, with `subtract`, the borrow. -/
  | addCarry (subtract : Bool) (dst : VReg) (carryOut : SReg) (a b : VSrc) (carryIn : Option SReg)
  | shift64 (op : VShift64) (dst : VReg) (amount : VSrc) (value : VSrc64)
  | madI64 (dst : VReg) (carry : SReg) (a b : VSrc) (c : VReg)
  | load (count : Nat) (dst : VReg) (address : Address)
  | store (count : Nat) (src : VReg) (address : Address)
  | narrowLoad (form : NarrowLoad) (dst : VReg) (address : Address)
  /-- Store the lowest 8 or, with `short`, 16 bits of the lower or `upper` half of a register. -/
  | narrowStore (short upper : Bool) (src : VReg) (address : Address)
  /-- `compare` is only read by `cmpswap`. `result` receives the value from before the operation. -/
  | atomic (op : AtomicOp) (result : Option VReg) (address : Address) (data compare : VReg)
  /-- The 64-bit form. `result`, `data` and `compare` are the first of two registers. -/
  | wideAtomic (op : WideAtomicOp) (result : Option VReg) (address : Address) (data compare : VReg)
  deriving DecidableEq, Repr

namespace Instr

def srcRegs : VSrc → List VReg
  | .vgpr index => [index]
  | .scalar _ => []

def scalarRegs : VSrc → List SReg
  | .scalar (.reg index) => [index]
  | _ => []

def ssrcRegs : SSrc → List SReg
  | .reg index => [index]
  | .lit _ => []

def ssrc64Regs : SSrc64 → List SReg
  | .reg low => [low, low + 1]
  | .lit _ => []

def srcRegs64 : VSrc64 → List VReg
  | .vgpr low => [low, low + 1]
  | .scalar _ => []

def scalarRegs64 : VSrc64 → List SReg
  | .scalar source => ssrc64Regs source
  | .vgpr _ => []

def addressRegs : Address → List VReg
  | .buffer addr _ _ | .bufferBase _ addr _ _ _ | .bufferIndex addr _ _ | .lds addr _ | .globalBase _ addr _ => [addr]
  | .global addr _ | .flat _ addr _ => [addr, addr + 1]

def addressScalars : Address → List SReg
  | .buffer _ resource _ | .bufferIndex _ resource _ => [resource, resource + 1, resource + 2, resource + 3]
  | .bufferBase _ _ resource base _ => ssrcRegs base ++ [resource, resource + 1, resource + 2, resource + 3]
  | .globalBase base _ _ => [base, base + 1]
  | _ => []

/-- The register whose other half a D16 load may keep. -/
def keptRegs (form : NarrowLoad) (dst : VReg) : List VReg :=
  match form.place with
  | .word => []
  | .half .. => [dst]

def atomicRegs (op : AtomicOp) (data compare : VReg) : List VReg :=
  if op = .cmpswap then [data, compare] else [data]

/-- The registers a 64-bit atomic operation takes data from. -/
def wideAtomicRegs (op : WideAtomicOp) (data compare : VReg) : List VReg :=
  match op with
  | .cmpswap => [data, data + 1, compare, compare + 1]
  | _ => [data, data + 1]

def optionalRegs (source : Option VSrc) : List VReg := source.elim [] srcRegs
def optionalScalarRegs (source : Option VSrc) : List SReg := source.elim [] scalarRegs

def subRegs (operand : SubSrc) : List VReg := srcRegs operand.source
def subScalarRegs (operand : SubSrc) : List SReg := scalarRegs operand.source

def carryRegs : Option SReg → List SReg
  | some mask => [mask, mask + 1]
  | none => []

def halfRegs (operands : List HalfSrc) : List VReg := operands.flatMap (srcRegs ·.source)
def halfScalarRegs (operands : List HalfSrc) : List SReg := operands.flatMap (scalarRegs ·.source)

def pkRegs (operand : PkSrc) : List VReg := srcRegs operand.low.source ++ srcRegs operand.high.source
def pkScalarRegs (operand : PkSrc) : List SReg :=
  scalarRegs operand.low.source ++ scalarRegs operand.high.source

/-- `count` registers from `first`. -/
def block (first count : Nat) : List Nat := (List.range count).map (first + ·)

/-- The registers of a matrix addend, if it is not a constant. -/
def addendBlock (count : Nat) : VReg ⊕ Word → List VReg
  | .inl first => block first count
  | .inr _ => []

def addendRegs (shape : MfmaShape) : VReg ⊕ Word → List VReg := addendBlock shape.outputRegs

/-- Vector registers an instruction writes. -/
@[simp] def vwrites : Instr → List VReg
  | .vop1 _ dst _ | .vop2 _ dst _ _ | .vop3 _ dst _ _ _ | .vcndmask dst _ _ _ | .movDpp dst _ _
  | .fop1 _ _ dst _ | .fclamp2 _ _ dst _ _ | .fclamp3 _ _ dst _ _ _
  | .writelane dst _ _ | .fop2 _ _ dst _ _ | .fop3 _ _ dst _ _ _ | .addDpp _ dst _ _ _
  | .approx _ _ dst _ | .divScale _ dst _ _ _ _ | .divFmas _ dst _ _ _ | .divFixup _ dst _ _ _
  | .dsRead32 dst _ _ | .dsBpermute dst _ _ _ | .mbcnt _ dst _ _ | .addCarry _ dst _ _ _ _
  | .cvtF32F64 _ _ dst _ | .flush _ _ dst _ _ _ | .flushScale _ dst _ _ _ _ | .flushFmas _ dst _ _ _
  | .narrowLoad _ dst _ | .packFp8 _ _ _ dst _ _ _ | .sdwa _ dst _ _ _ | .cndmaskSdwa dst _ _ _ | .movDppRows _ dst _ _
  | .cvtSdwa _ _ dst _ | .cndmaskSign dst _ _ _ | .movDppKeep dst _ _ | .fop2Dpp _ _ _ _ dst _ _ _ | .fmaMix _ _ dst _ _ _
  | .movIndexed _ dst _ | .dsPermute dst _ _ _
  | .cvtIntF64 _ dst _ | .f16 _ _ _ dst _ _ _ | .pkF16 _ _ dst _ _ _ | .packBf8 _ _ _ dst _ _ => [dst]
  | .atomic _ result _ _ _ => result.toList
  | .wideAtomic _ result _ _ _ => result.toList.flatMap fun dst => [dst, dst + 1]
  | .pk2 _ _ dst _ _ | .pkFma _ dst _ _ _ | .madU64 dst _ _ _ _ | .pkSel2 _ _ dst _ _
  | .pkSelFma _ dst _ _ _ | .flushPacked _ _ dst _ _ _ | .pkMov dst _ _ | .dsReadTr16 _ dst _ _ | .shift64 _ dst _ _
  | .dsReadTr8 _ dst _ _ | .unpackFp8 _ _ dst _ _
  | .f64 _ _ dst _ _ _ | .f64Scale _ dst _ _ _ _ | .f64Fmas _ dst _ _ _ | .cvtF64F32 _ _ dst _
  | .f64Ldexp _ dst _ _ | .cvtF64Int _ dst _
  | .madI64 dst _ _ _ _ | .vmov64 dst _ | .lshlAdd64 dst _ _ _ | .madConst _ dst _ _ _ _ => [dst, dst + 1]
  | .permlane32Swap a b | .permlane16Swap a b => [a, b]
  | .mfma _ shape dst _ _ _ => block dst shape.outputRegs
  | .matrix _ form dst _ _ _ | .matrixScaled _ form dst _ _ _ _ _ => block dst form.outputRegs
  | .bufferLoad count dst _ _ _ | .scratchLoad count dst _ | .load count dst _ => block dst count
  | .dsRead _ dst _ offsets => block dst offsets.length
  | .scratchStore count _ slot => block (scratchReg + slot) count
  | _ => []

/-- Vector registers an instruction reads. -/
@[simp] def vreads : Instr → List VReg
  | .readfirstlane _ src | .readlane _ src _ => [src]
  | .vop1 _ _ a | .approx _ _ _ a => srcRegs a
  | .vop2 _ _ a b | .vcmpGtI32 _ a b | .vcndmask _ a b _ | .vcmp _ _ a b | .pkMov _ a b
  | .mbcnt _ _ a b | .addCarry _ _ _ a b _ | .madConst _ _ _ a b _ => srcRegs a ++ srcRegs b
  | .vmov64 _ src => srcRegs64 src
  | .f64 _ _ _ a b c | .f64Scale _ _ _ a b c | .f64Fmas _ _ a b c =>
    srcRegs64 a.source ++ srcRegs64 b.source ++ srcRegs64 c.source
  | .cvtF32F64 _ _ _ a => srcRegs64 a.source
  | .cvtF64F32 _ _ _ a | .cvtF64Int _ _ a => srcRegs a
  | .f64Ldexp _ _ a power => srcRegs64 a.source ++ srcRegs power
  | .cvtIntF64 _ _ a => srcRegs64 a.source
  | .vcmpF64 _ _ a b => srcRegs64 a.source ++ srcRegs64 b.source
  -- The other half of the result.
  | .f16 _ _ _ dst a b c => dst :: halfRegs [a, b, c]
  | .pkF16 _ _ _ a b c => halfRegs [a.1, a.2, b.1, b.2, c.1, c.2]
  | .packBf8 _ _ _ dst a b => [dst, a, b]
  | .vcmpLtF64 _ a b => srcRegs64 a.source ++ srcRegs64 b.source
  | .lshlAdd64 _ a _ b | .vcmp64 _ _ _ a b => srcRegs64 a ++ srcRegs64 b
  | .vcmpSign _ _ a b | .flushCompare _ _ a b | .cndmaskSign _ a b _ => srcRegs a.source ++ srcRegs b.source
  | .sdwa _ _ a b _ | .cndmaskSdwa _ a b _ | .vcmpSdwa _ _ a b => subRegs a ++ subRegs b
  | .cvtSdwa _ _ _ a => subRegs a
  | .fmaMix _ _ _ a b c => srcRegs a.source ++ srcRegs b.source ++ srcRegs c.source
  | .movIndexed limit _ src => block src (limit - src)
  | .shift64 _ _ amount value => srcRegs amount ++ srcRegs64 value
  | .vop3 _ _ a b c | .divScale _ _ _ a b c | .divFmas _ _ a b c | .divFixup _ _ a b c
  | .flushScale _ _ _ a b c | .flushFmas _ _ a b c =>
    srcRegs a ++ srcRegs b ++ srcRegs c
  | .fop1 _ _ _ a => srcRegs a.source
  | .fop2 _ _ _ a b | .fclamp2 _ _ _ a b => srcRegs a.source ++ srcRegs b.source
  | .fop3 _ _ _ a b c | .fclamp3 _ _ _ a b c | .flush _ _ _ a b c => srcRegs a.source ++ srcRegs b.source ++ srcRegs c.source
  | .movDpp _ src _ => [src]
  -- Lanes outside the rows keep their value.
  | .movDppRows _ dst src _ | .movDppKeep dst src _ => [dst, src]
  | .fop2Dpp _ _ keep _ dst a b _ => (if keep then [dst] else []) ++ [a, b]
  | .addDpp _ _ a b _ | .permlane32Swap a b | .permlane16Swap a b => [a, b]
  | .madU64 _ _ a b c | .madI64 _ _ a b c => c :: (c + 1) :: (srcRegs a ++ srcRegs b)
  | .pk2 _ _ _ a b => [a, a + 1, b, b + 1]
  | .pkFma _ _ a b c => [a, a + 1, b, b + 1, c, c + 1]
  | .pkSel2 _ _ _ a b => pkRegs a ++ pkRegs b
  | .pkSelFma _ _ a b c | .flushPacked _ _ _ a b c => pkRegs a ++ pkRegs b ++ pkRegs c
  | .mfma _ shape _ a b c =>
    block a shape.inputRegs ++ block b shape.inputRegs ++ addendRegs shape c
  | .matrix _ form _ a b c =>
    block a form.inputRegs ++ block b form.inputRegs ++ addendBlock form.outputRegs c
  | .matrixScaled _ form _ a b c scaleA scaleB => scaleA.1 :: scaleB.1 ::
    (block a form.inputRegs ++ block b form.inputRegs ++ addendBlock form.outputRegs c)
  -- The other half of the result keeps its value.
  | .packFp8 _ _ _ dst a b scale => dst :: a :: b :: optionalRegs scale
  | .unpackFp8 _ _ _ src scale => src :: optionalRegs scale
  | .bufferLoad _ _ addr _ _ | .ldsLoad _ _ addr _ _ | .dsRead32 _ addr _ | .dsRead _ _ addr _ | .dsReadTr16 _ _ addr _
  | .dsReadTr8 _ _ addr _ => [addr]
  | .bufferStore src addr _ _ => [src, addr]
  | .bufferStores count src addr _ _ => addr :: block src count
  | .dsWrite64 addr data _ => [addr, data, data + 1]
  | .dsWrite _ addr words => addr :: words.map Prod.fst
  | .load _ _ address => addressRegs address
  | .store count src address => addressRegs address ++ block src count
  | .narrowLoad form dst address => addressRegs address ++ keptRegs form dst
  | .narrowStore _ _ src address => src :: addressRegs address
  | .atomic op _ address data compare => addressRegs address ++ atomicRegs op data compare
  | .wideAtomic op _ address data compare => addressRegs address ++ wideAtomicRegs op data compare
  | .dsBpermute _ addr src _ | .dsPermute _ addr src _ => [addr, src]
  | .scratchLoad count _ slot => block (scratchReg + slot) count
  | .scratchStore count src _ => block src count
  | _ => []

/-- Scalar registers an instruction writes. -/
@[simp] def swrites : Instr → List SReg
  | .smov dst _ | .sop2 _ dst _ _ | .scselect32 dst _ _ | .readfirstlane dst _
  | .readlane dst _ _ | .sff1 dst _ | .sop1 _ dst _ | .saddCarry _ dst _ _ => [dst]
  | .smov64 dst _ | .sand64 dst _ _ | .sop64 _ dst _ _ | .scselect64 dst _ _ | .vcmpGtI32 dst _ _
  | .vcmp _ dst _ _ | .vcmp64 _ _ dst _ _ | .vcmpSign _ dst _ _ | .flushCompare _ dst _ _ | .flushScale _ _ dst _ _ _ | .f64Scale _ _ dst _ _ _
  | .vcmpLtF64 dst _ _ | .vcmpF64 _ dst _ _
  | .madConst _ _ dst _ _ _ | .divScale _ _ dst _ _ _ | .madU64 _ dst _ _ _ | .madI64 _ dst _ _ _
  | .snot64 dst _ | .smovSharedBase _ dst | .sshift64 _ dst _ _ | .addCarry _ _ dst _ _ _ => [dst, dst + 1]
  | .saveexec _ dst _ => [dst, dst + 1, execReg, execReg + 1]
  | .sload count dst _ _ | .sloadOffset count dst _ _ _ => block dst count
  | .indexOn _ => [m0Reg]
  | .vcmpSdwa _ dst _ _ => [dst, dst + 1]
  | _ => []

/-- Scalar registers an instruction reads as operands. -/
@[simp] def soperands : Instr → List SReg
  | .smov _ src | .sop1 _ _ src => ssrcRegs src
  | .smov64 _ src | .snot64 _ src | .sff1 _ src | .saveexec _ _ src => ssrc64Regs src
  | .sshift64 _ _ value amount => ssrc64Regs value ++ ssrcRegs amount
  | .sop2 _ _ a b | .scmpEqU32 a b | .scmp _ a b | .scselect32 _ a b | .writelane _ a b
  | .saddCarry _ _ a b =>
    ssrcRegs a ++ ssrcRegs b
  | .sand64 _ a b | .sop64 _ _ a b | .scselect64 _ a b | .scmp64 _ a b => ssrc64Regs a ++ ssrc64Regs b
  | .sload _ _ base _ => [base, base + 1]
  | .sloadOffset _ _ base offset _ => [base, base + 1, offset]
  | .indexOn src => m0Reg :: ssrcRegs src
  | .movIndexed .. => [m0Reg]
  | .ldsLoad _ _ _ resource base =>
    m0Reg :: (ssrcRegs base ++ [resource, resource + 1, resource + 2, resource + 3])
  | .readlane _ _ lane => ssrcRegs lane
  | .vop1 _ _ a | .approx _ _ _ a => scalarRegs a
  | .vop2 _ _ a b | .vcmpGtI32 _ a b | .vcndmask _ a b _ | .vcmp _ _ a b | .pkMov _ a b
  | .madU64 _ _ a b _ | .madI64 _ _ a b _ | .mbcnt _ _ a b | .addCarry _ _ _ a b _
  | .madConst _ _ _ a b _ => scalarRegs a ++ scalarRegs b
  | .vmov64 _ src => scalarRegs64 src
  | .f64 _ _ _ a b c | .f64Scale _ _ _ a b c | .f64Fmas _ _ a b c =>
    scalarRegs64 a.source ++ scalarRegs64 b.source ++ scalarRegs64 c.source
  | .cvtF32F64 _ _ _ a => scalarRegs64 a.source
  | .cvtF64F32 _ _ _ a | .cvtF64Int _ _ a => scalarRegs a
  | .f64Ldexp _ _ a power => scalarRegs64 a.source ++ scalarRegs power
  | .cvtIntF64 _ _ a => scalarRegs64 a.source
  | .vcmpF64 _ _ a b => scalarRegs64 a.source ++ scalarRegs64 b.source
  | .f16 _ _ _ _ a b c => halfScalarRegs [a, b, c]
  | .pkF16 _ _ _ a b c => halfScalarRegs [a.1, a.2, b.1, b.2, c.1, c.2]
  | .packFp8 _ _ _ _ _ _ scale | .unpackFp8 _ _ _ _ scale => optionalScalarRegs scale
  | .vcmpLtF64 _ a b => scalarRegs64 a.source ++ scalarRegs64 b.source
  | .lshlAdd64 _ a _ b | .vcmp64 _ _ _ a b => scalarRegs64 a ++ scalarRegs64 b
  | .vcmpSign _ _ a b | .flushCompare _ _ a b | .cndmaskSign _ a b _ => scalarRegs a.source ++ scalarRegs b.source
  | .sdwa _ _ a b _ | .cndmaskSdwa _ a b _ | .vcmpSdwa _ _ a b => subScalarRegs a ++ subScalarRegs b
  | .cvtSdwa _ _ _ a => subScalarRegs a
  | .fmaMix _ _ _ a b c => scalarRegs a.source ++ scalarRegs b.source ++ scalarRegs c.source
  | .shift64 _ _ amount value => scalarRegs amount ++ scalarRegs64 value
  | .vop3 _ _ a b c | .divScale _ _ _ a b c | .divFmas _ _ a b c | .divFixup _ _ a b c
  | .flushScale _ _ _ a b c | .flushFmas _ _ a b c =>
    scalarRegs a ++ scalarRegs b ++ scalarRegs c
  | .fop1 _ _ _ a => scalarRegs a.source
  | .fop2 _ _ _ a b | .fclamp2 _ _ _ a b => scalarRegs a.source ++ scalarRegs b.source
  | .fop3 _ _ _ a b c | .fclamp3 _ _ _ a b c | .flush _ _ _ a b c => scalarRegs a.source ++ scalarRegs b.source ++ scalarRegs c.source
  | .pkSel2 _ _ _ a b => pkScalarRegs a ++ pkScalarRegs b
  | .pkSelFma _ _ a b c | .flushPacked _ _ _ a b c => pkScalarRegs a ++ pkScalarRegs b ++ pkScalarRegs c
  | .bufferLoad _ _ _ resource _ | .bufferStore _ _ resource _
  | .bufferStores _ _ _ resource _ => [resource, resource + 1, resource + 2, resource + 3]
  | .load _ _ address | .store _ _ address | .narrowLoad _ _ address | .narrowStore _ _ _ address
  | .atomic _ _ address _ _ | .wideAtomic _ _ address _ _ => addressScalars address
  | _ => []

/-- Scalar registers an instruction reads as lane masks or branch conditions. -/
@[simp] def smasks : Instr → List SReg
  | .vcndmask _ _ _ mask | .cndmaskSdwa _ _ _ mask | .cndmaskSign _ _ _ mask => [mask, mask + 1, execReg, execReg + 1]
  | .addCarry _ _ _ _ _ carryIn => carryRegs carryIn ++ [execReg, execReg + 1]
  | .divFmas .. | .flushFmas .. | .f64Fmas .. => [vccReg, vccReg + 1, execReg, execReg + 1]
  | .cbranch cond _ => match cond with
    | .scc0 | .scc1 => []
    | .vccz | .vccnz => [vccReg, vccReg + 1]
    | .execz | .execnz => [execReg, execReg + 1]
  | .nop _ | .cacheControl _ | .branch _ | .endpgm | .barrier | .waitcnt .. | .waitLgkm _ | .smov .. | .smov64 ..
  | .sop2 .. | .sand64 .. | .sop64 .. | .scselect64 .. | .scselect32 .. | .scmpEqU32 .. | .scmp ..
  | .sload .. | .sloadOffset .. | .indexOn .. | .readlane .. | .writelane .. | .trap _ | .setMode .. | .smovSharedBase ..
  | .snot64 .. | .sff1 .. | .waitBoth .. | .sop1 .. | .saddCarry .. | .sshift64 .. | .scmp64 .. => []
  | _ => [execReg, execReg + 1]

/-- Vector registers an instruction reads or writes. -/
def vregs (instr : Instr) : List VReg := instr.vwrites ++ instr.vreads

/-- Scalar registers an instruction reads or writes, including `EXEC` of vector instructions. -/
def sregs (instr : Instr) : List SReg := instr.swrites ++ (instr.soperands ++ instr.smasks)

end Instr

end AMDGPU
