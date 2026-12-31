import AMDGPU.Semantics.Float32
import Batteries.Data.BitVec.Lemmas

/-!
Results of the scalar and vector ALU operations on register bits. Section numbers refer to the
CDNA4 manual. Floating-point modes are those of the captured kernels: round to nearest even, keep
denormals, `IEEE = 1`. Every NaN result goes through `withNaN`, so its bits are not specified.
-/

namespace AMDGPU

namespace F32

def isNaN (bits : Word) : Bool := decide (decode bits = .nan)
def isSignaling (bits : Word) : Bool := isNaN bits && !bits.getLsbD 22
def quiet (bits : Word) : Word := bits ||| 0x400000
def isInf (bits : Word) : Bool := bits &&& 0x7fffffff == 0x7f800000
def isZero (bits : Word) : Bool := bits &&& 0x7fffffff == 0
/-- The biased exponent field. -/
def exponent (bits : Word) : Nat := (bits.extractLsb' 23 8).toNat
def isDenormal (bits : Word) : Bool := exponent bits == 0 && !isZero bits

def lessValue : Value → Value → Bool
  | .nan, _ | _, .nan => false
  | .inf a, .inf b => a && !b
  | .inf a, _ => a
  | _, .inf b => !b
  | .finite a x, .finite b y => decide (signed a x < signed b y)

/-- Ordered comparisons are false on NaN. Zeros of both signs are equal. -/
def less (a b : Word) : Bool := lessValue (decode a) (decode b)
def equal (a b : Word) : Bool := !isNaN a && !isNaN b && !less a b && !less b a

/-- `V_MAX_F32` with `IEEE = 1`, up to the bits of a NaN. -/
def maxValue (a b : Word) : Word :=
  if isSignaling a then quiet a
  else if isSignaling b then quiet b
  else if isNaN a then b
  else if isNaN b then a
  else if isZero a && isZero b then (if a = 0 then a else b)
  else if less a b then b else a

def max (target : Target) (a b : Word) : Word := withNaN target .max [a, b] (maxValue a b)

/-- `V_MAX3_F32`: the pseudocode takes the maximum twice. -/
def max3 (target : Target) (a b c : Word) : Word :=
  withNaN target .max3 [a, b, c] (maxValue (maxValue a b) c)

/-- `V_MAXIMUM3_F32`: a NaN operand gives a NaN. -/
def maximum3 (target : Target) (a b c : Word) : Word :=
  withNaN target .maximum3 [a, b, c] <|
    if isNaN a || isNaN b || isNaN c then canonicalNaN else maxValue (maxValue a b) c

/-- `V_SUBREV_F32`: `b - a`. -/
def subrev (target : Target) (a b : Word) : Word :=
  withNaN target .subrev [a, b] (addValue (decode b) (decode (a ^^^ 0x80000000)))

/-- `a * 2 ^ power`, rounded once, up to the bits of a NaN. -/
def scale (a : Word) (power : Int) : Word :=
  match decode a with
  | .nan => canonicalNaN
  | .inf _ => a
  | .finite negative magnitude => ofExact (signed negative magnitude * (2 : ℚ) ^ power) negative

/-- `V_LDEXP_F32`. -/
def ldexp (target : Target) (a : Word) (power : Word) : Word :=
  withNaN target .ldexp [a, power] (scale a power.toInt)

/-- `f32_to_bf16`, to nearest even with denormals kept. The codes are ordered like the values, so
rounding is an integer rounding of the upper half. -/
def toBf16 (target : Target) (bits : Word) : Half :=
  if isNaN bits then ((device target).nanBf16 bits).val
  else (bits + 0x7fff + (bits >>> 16 &&& 1)).extractLsb' 16 16

/-- The same with `FP16_OVFL` set, where a finite operand gets no infinity. -/
def toBf16Clamped (target : Target) (bits : Word) : Half :=
  let result := toBf16 target bits
  if result &&& 0x7fff = 0x7f80 ∧ bits &&& 0x7fffffff ≠ 0x7f800000 then
    (device target).bf16Overflow (bits.getLsbD 31)
  else result

/-- BF16 is the upper half of a binary32 code. -/
def ofBf16 (bits : Half) : Word := bits ++ (0 : Half)

/-- |numerator / denominator| for finite operands. -/
def quotient? (denominator numerator : Word) : Option ℚ :=
  match decode denominator, decode numerator with
  | .finite _ d, .finite _ n => some (n / d)
  | _, _ => none

/-- `V_DIV_SCALE_F32` up to the bits of a NaN: the scaled value, and whether the quotient needs
scaling back.

The manual requires the value to be the denominator or the numerator. It tests
`1.0 / 64'F(S1.f32) == DENORM.f64`, which no binary32 denominator satisfies, and it does not say whether
`S2.f32 / S1.f32 == DENORM.f32` rounds first. Both devices decide by the exponent fields alone and differ
from the pseudocode for a denominator exponent from 253 on, a numerator exponent of 24, and
exponents 96 or more apart whose quotient is not denormal. `device` decides all these cases. -/
def divScaleValue (target : Target) (value denominator numerator : Word) : Word × Bool :=
  let smallest : ℚ := (2 : ℚ) ^ (-126 : ℤ)
  let undocumented := (device target).divScale value denominator numerator
  let quotient := quotient? denominator numerator
  let quotientDenormal := quotient.any fun q => decide (q < smallest)
  let roundsToNormal := quotient.any fun q =>
    decide (smallest ≤ Spec.Numerics.FloatFormat.fp32.round q)
  let farBelow := decide (exponent numerator + 96 ≤ exponent denominator)
  if value ≠ denominator ∧ value ≠ numerator then undocumented
  else if isZero numerator || isZero denominator then (canonicalNaN, undocumented.2)
  else if exponent denominator + 96 ≤ exponent numerator then
    (if value = denominator then scale value 64 else value, true)
  else if isDenormal denominator then (scale value 64, false)
  else if 253 ≤ exponent denominator || exponent numerator = 24 then undocumented
  else if quotientDenormal != farBelow || quotientDenormal && roundsToNormal then undocumented
  else if quotientDenormal then (if value = numerator then scale value 64 else value, true)
  else if exponent numerator ≤ 23 then (scale value 64, false)
  else (value, false)

/-- `V_DIV_SCALE_F32`. -/
def divScale (target : Target) (value denominator numerator : Word) : Word × Bool :=
  let result := divScaleValue target value denominator numerator
  (withNaN target .divScale [value, denominator, numerator] result.1, result.2)

/-- `V_DIV_FMAS_F32`. The scaling with `VCC` set is left to `device`. -/
def divFmas (target : Target) (scaled : Bool) (a b c : Word) : Word :=
  let sum := fma target a b c
  withNaN target (.divFmas scaled) [a, b, c] <|
    if scaled || isDenormal sum then (device target).divFmas scaled a b c else sum

/-- `V_DIV_FIXUP_F32` up to the bits of a NaN. The test for exponent 255 in the manual cannot be
reached. -/
def divFixupValue (target : Target) (value denominator numerator : Word) : Word :=
  let negative := denominator.getLsbD 31 ^^ numerator.getLsbD 31
  let sign : Word := if negative then 0x80000000 else 0
  if isNaN numerator then quiet numerator
  else if isNaN denominator then quiet denominator
  else if isZero denominator && isZero numerator then 0xffc00000
  else if isInf denominator && isInf numerator then 0xffc00000
  else if isZero denominator || isInf numerator then sign ||| 0x7f800000
  else if isInf denominator || isZero numerator then sign
  else if exponent numerator + 150 < exponent denominator then (device target).divUnderflow negative
  else if isNaN value then (device target).divFixupNaN value denominator numerator
  else sign ||| (value &&& 0x7fffffff)

/-- `V_DIV_FIXUP_F32`. -/
def divFixup (target : Target) (value denominator numerator : Word) : Word :=
  withNaN target .divFixup [value, denominator, numerator]
    (divFixupValue target value denominator numerator)

/-! ### Flushed denormals

`FP_DENORM` 0 of `MODE` (section 6.4) flushes binary32 operands and results to zeros of the same sign. -/

def flush (bits : Word) : Word := if isDenormal bits then bits &&& 0x80000000 else bits

/-- Flush the result of an operation that rounds. -/
def flushRounded (target : Target) (op : FloatOp) (operands : List Word) (value : Word) : Word :=
  if value &&& 0x7fffffff = 0x00800000 ∧ (device target).tiny op operands then value &&& 0x80000000
  else flush value

/-- An operation of the division sequence. Only values without denormals have the meaning they have in the
other mode. -/
def flushDivision (target : Target) (op : FloatOp) (operands : List Word) (value : Word × Bool) :
    Word × Bool :=
  if operands.any isDenormal || isDenormal value.1 || value.1 &&& 0x7fffffff == 0x00800000 then
    (device target).divFlushed op operands
  else value

end F32

/-- `V_PERM_B32`: one byte of the result. Byte 0 is the lowest byte of `low`. -/
def permByte (high low : Word) (select : BitVec 8) : BitVec 8 :=
  let byte (index : Nat) : BitVec 8 := (high ++ low).extractLsb' (8 * index) 8
  let code := select.toNat
  if 13 ≤ code then 0xff
  else if code = 12 then 0
  else if 8 ≤ code then (if (byte (2 * (code - 8) + 1)).msb then 0xff else 0)
  else byte code

def perm (high low select : Word) : Word :=
  let byte (index : Nat) := permByte high low (select.extractLsb' (8 * index) 8)
  byte 3 ++ byte 2 ++ byte 1 ++ byte 0

/-- `V_BITOP3_B32`: each result bit is looked up in the truth table. -/
def bitop3 (table : BitVec 8) (a b c : Word) : Word :=
  BitVec.ofFnLE fun bit : Fin 32 =>
    table.getLsbD (4 * (a.getLsbD bit).toNat + 2 * (b.getLsbD bit).toNat + (c.getLsbD bit).toNat)

/-- `V_BFE_I32`: `width` bits from `offset`, sign-extended. -/
def bfeI32 (value offset width : Word) : Word :=
  let bits := width.toNat % 32
  if bits = 0 then 0
  else ((value.sshiftRight (offset.toNat % 32)) <<< (32 - bits)).sshiftRight (32 - bits)

end AMDGPU
