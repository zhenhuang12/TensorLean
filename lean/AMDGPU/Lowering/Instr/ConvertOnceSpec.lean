import AMDGPU.Lowering.Instr.RoundOnceSpec
import AMDGPU.Lowering.Instr.MixedFmaSpec

/-!
The remaining forms of `cvt` between `.f64`, the float types of up to 32 bits and the integer types of 8 to 64 bits. A
conversion to a float type rounds once. A conversion to an integer type takes the integer of the mode and clamps it.
-/

namespace AMDGPU.Lowering.Rows

/-- An integer as a value. -/
def integerValue (z : ℤ) : Value := .finite (decide (z < 0)) |(z : ℚ)|

/-- The integer that a `width`-bit type reads from the low bits of a word. -/
def ShortWidth.read (width : ShortWidth) (signed : Bool) (word : Word) : ℤ :=
  let low : ℤ := word.toNat % 2 ^ width.bits
  if signed ∧ 2 ^ (width.bits - 1) ≤ low then low - 2 ^ width.bits else low

def readWide (signed : Bool) (code : Double) : ℤ := if signed then code.toInt else code.toNat

/-- `cvt.rn.{f32|f16|bf16}.f64`. -/
def fromDouble (target : Target) (result : Element) (dst a temp p : Nat) : List Instr :=
  [.vop1 .mov temp (.vgpr a), .vop1 .mov (temp + 1) (.vgpr (a + 1))] ++ narrowOnce target result dst temp p

def FromDoubleExpected : Prop :=
  ∀ (target : Target) (result : Element) (dst a temp p : Nat) (r : Regs), result ≠ .f64 → p + 4 ≤ execReg →
    a + 2 ≤ temp → (dst < temp ∨ temp + 12 ≤ dst) →
    TypedResult (fromDouble target result dst a temp p) r dst ((List.range 12).map (temp + ·)) ((List.range 4).map (p + ·))
      fun lane value => result.HoldsOnce (F64.decode (r.vsrc64 lane (.vgpr a))) value

/-- `cvt.rn.{f32|f16|bf16}` from `.s8`, `.u8`, `.s16`, `.u16`, `.s32` and `.u32`. Two shifts extend the integer, and binary64
holds it exactly. -/
def fromShort (target : Target) (width : ShortWidth) (signed : Bool) (result : Element) (dst : Nat) (a : VSrc) (temp p : Nat) :
    List Instr :=
  let above : VSrc := .scalar (.lit (BitVec.ofNat 32 (32 - width.bits)))
  [.vop2 .lshlrev (temp + 2) above a,
    .vop2 (if signed then .ashrrev else .lshrrev) (temp + 2) above (.vgpr (temp + 2)),
    .cvtF64Int signed temp (.vgpr (temp + 2))] ++ narrowOnce target result dst temp p

def FromShortExpected : Prop :=
  ∀ (target : Target) (width : ShortWidth) (signed : Bool) (result : Element) (dst : Nat) (a : VSrc) (temp p : Nat) (r : Regs),
    result ≠ .f64 → p + 4 ≤ execReg → (dst < temp ∨ temp + 12 ≤ dst) →
    TypedResult (fromShort target width signed result dst a temp p) r dst ((List.range 12).map (temp + ·))
      ((List.range 4).map (p + ·)) fun lane value =>
        result.HoldsOnce (integerValue (width.read signed (r.vsrc lane a))) value

/-- The low word for the conversion of a 64-bit integer. An integer from `2 ^ 52` on has more bits than binary64. Its last
twelve bits become `0x800`, or 0 if they are 0, which leaves it on the same side of every number of up to 25 bits. -/
def stickyLow (signed : Bool) (high low : Word) : Word :=
  let last : Word := VOp2.lshlrev.eval 11 (VOp2.minU32.eval 1 (0xfff &&& low))
  let kept : Word := VOp2.lshlrev.eval 12 (VOp2.lshrrev.eval 12 low)
  let large : Word := VOp2.lshrrev.eval (if signed then 21 else 20) ((if signed then 0x100000 else 0) + high)
  if large ≠ 0 then kept ||| last else low

/-- `cvt.rn.{f32|f16|bf16}` from `.s64` and `.u64`. -/
def fromWide (target : Target) (signed : Bool) (result : Element) (dst a temp p : Nat) : List Instr :=
  let lit (word : Word) : VSrc := .scalar (.lit word)
  [.vop2 .and (temp + 4) (lit 0xfff) (.vgpr a),
    .vop2 .minU32 (temp + 4) (lit 1) (.vgpr (temp + 4)),
    .vop2 .lshlrev (temp + 4) (lit 11) (.vgpr (temp + 4)),
    .vop2 .lshrrev (temp + 5) (lit 12) (.vgpr a),
    .vop2 .lshlrev (temp + 5) (lit 12) (.vgpr (temp + 5)),
    .vop2 .or (temp + 4) (.vgpr (temp + 5)) (.vgpr (temp + 4)),
    .vop2 .addU32 (temp + 5) (lit (if signed then 0x100000 else 0)) (.vgpr (a + 1)),
    .vop2 .lshrrev (temp + 5) (lit (if signed then 21 else 20)) (.vgpr (temp + 5)),
    .vcmp (.u32 .ne) p (lit 0) (.vgpr (temp + 5)),
    .vcndmask (temp + 2) (.vgpr a) (.vgpr (temp + 4)) p,
    .vop1 .mov (temp + 3) (.vgpr (a + 1))] ++
  (pairToDouble target signed temp (temp + 2) (temp + 4) ++ narrowOnce target result dst temp p)

def FromWideExpected : Prop :=
  ∀ (target : Target) (signed : Bool) (result : Element) (dst a temp p : Nat) (r : Regs), result ≠ .f64 → p + 4 ≤ execReg →
    a + 2 ≤ temp → (dst < temp ∨ temp + 12 ≤ dst) →
    TypedResult (fromWide target signed result dst a temp p) r dst ((List.range 12).map (temp + ·)) ((List.range 4).map (p + ·))
      fun lane value => result.HoldsOnce (integerValue (readWide signed (r.vsrc64 lane (.vgpr a)))) value

/-- `cvt{.rni|.rzi|.rmi|.rpi}` from `.f64` to the integer types of up to 32 bits. -/
def DoubleToShortExpected : Prop :=
  ∀ (target : Target) (mode : IntegerRound) (width : ShortWidth) (signed : Bool) (dst a temp : Nat) (r : Regs), dst ≠ temp →
    TypedResult [.f64 target mode.opcode64 temp (doubleRegister a) (doubleLiteral 0) (doubleLiteral 0),
        .cvtIntF64 signed temp (doubleRegister temp),
        .vop2 (if signed then .minI32 else .minU32) temp (.scalar (.lit (BitVec.ofInt 32 (width.high signed)))) (.vgpr temp),
        .vop2 (if signed then .maxI32 else .maxU32) dst (.scalar (.lit (BitVec.ofInt 32 (width.low signed)))) (.vgpr temp)]
      r dst [temp, temp + 1] [] fun lane value =>
        ClampedInteger mode (width.low signed) (width.high signed) (r.vsrc64 lane (.vgpr a)) value

/-- `cvt{.rni|.rzi|.rmi|.rpi}` from any float type to `.s64` and `.u64`. The operand is widened, which is exact. -/
def ElementToWideExpected : Prop :=
  ∀ (target : Target) (source : Element) (mode : IntegerRound) (signed : Bool) (dst : Nat) (low high : VSrc) (temp : Nat)
    (r : Regs), high ≠ .vgpr temp → (dst + 2 ≤ temp ∨ temp + 8 ≤ dst) →
    DoubleResult (widenElement target source temp low high ++ doubleToPair target mode signed dst temp (temp + 2)) r dst
      ((List.range 8).map (temp + ·)) fun lane value => r.exec[lane] = true →
        ∃ operand : Double, F64.decode operand = source.value (r.vsrc lane low) (r.vsrc lane high) ∧
          ClampedInteger mode (integerLow signed 64) (integerHigh signed 64) operand value

end AMDGPU.Lowering.Rows
