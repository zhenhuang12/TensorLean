import AMDGPU.Semantics.Float32Value

/-!
Binary64 codes and the exact results of the binary64 instructions, before the choice of a NaN. The modes are
those of every captured kernel: round to nearest even and keep denormals.
-/

namespace AMDGPU

abbrev Double := BitVec 64

/-- Binary64 operations. `divFmas` holds the bit of `VCC`. -/
inductive F64Op
  | add | mul | fma | rcp | divScale | divFmas (scale : Bool) | divFixup
  | min | max | sqrt | rsq | trunc | ceil | rndne | floor | ldexp
  deriving DecidableEq, Repr

namespace F64

open Spec.Numerics (FloatFormat)

def format : FloatFormat := ⟨11, 52, 1023, .ieee⟩

def canonicalNaN : Double := 0x7ff8000000000000

def exponent (bits : Double) : Nat := (bits.extractLsb' 52 11).toNat

def decode (bits : Double) : Value :=
  let negative := bits.getLsbD 63
  let mantissa := (bits.extractLsb' 0 52).toNat
  if exponent bits = 2047 then if mantissa = 0 then .inf negative else .nan
  else if exponent bits = 0 then .finite negative (mantissa * (2 : ℚ) ^ (-1074 : ℤ))
  else .finite negative ((mantissa + 2 ^ 52) * (2 : ℚ) ^ ((exponent bits : ℤ) - 1075))

/-- The code of a magnitude representable in binary64, or infinity above the largest. -/
def encode (negative : Bool) (magnitude : ℚ) : Double :=
  let sign : Double := if negative then 0x8000000000000000 else 0
  if format.maxFinite < magnitude then sign ||| 0x7ff0000000000000
  else
    let exponent := max (Int.log 2 magnitude) (-1022)
    let significand := (magnitude / (2 : ℚ) ^ (exponent - 52)).floor.toNat
    if significand < 2 ^ 52 then sign ||| BitVec.ofNat 64 significand
    else sign ||| BitVec.ofNat 64 ((exponent + 1022).toNat * 2 ^ 52 + significand)

/-- Round an exact result. An exact zero takes the sign `zeroNegative`. -/
def ofExact (exact : ℚ) (zeroNegative : Bool) : Double :=
  if exact = 0 then encode zeroNegative 0
  else encode (exact < 0) |format.round exact|

def infinity (negative : Bool) : Double := if negative then 0xfff0000000000000 else 0x7ff0000000000000

def ofValue : Value → Double
  | .nan => canonicalNaN
  | .inf negative => infinity negative
  | .finite negative magnitude => ofExact (F32.signed negative magnitude) negative

def addValue : Value → Value → Double
  | .nan, _ | _, .nan => canonicalNaN
  | .inf a, .inf b => if a = b then infinity a else canonicalNaN
  | .inf a, _ | _, .inf a => infinity a
  | .finite a x, .finite b y => ofExact (F32.signed a x + F32.signed b y) (a && b)

/-- `a < b`, false on NaN. -/
def less (a b : Double) : Bool :=
  match decode a, decode b with
  | .nan, _ | _, .nan => false
  | .inf a, .inf b => a && !b
  | .inf a, _ => a
  | _, .inf b => !b
  | .finite a x, .finite b y => decide (F32.signed a x < F32.signed b y)

def isNaN (bits : Double) : Bool := decide (decode bits = .nan)
def isSignaling (bits : Double) : Bool := isNaN bits && !bits.getLsbD 51
def isZero (bits : Double) : Bool := bits &&& 0x7fffffffffffffff == 0

/-- `V_CMP_*_F64`. The low four bits of the opcode are the outcomes that the comparison accepts: less, equal,
greater, and unordered. -/
def compare (accept : BitVec 4) (a b : Double) : Bool :=
  if isNaN a || isNaN b then accept.getLsbD 3
  else if less a b then accept.getLsbD 0
  else if less b a then accept.getLsbD 2
  else accept.getLsbD 1

/-- `V_MIN_F64` and, without `least`, `V_MAX_F64` with `IEEE = 1`, up to the bits of a NaN. Negative zero is
below positive zero. -/
def extremum (least : Bool) (a b : Double) : Double :=
  if isSignaling a || isSignaling b then canonicalNaN
  else if isNaN a then b
  else if isNaN b then a
  else if isZero a && isZero b then (if a.getLsbD 63 = least then a else b)
  else if (if least then less a b else !less a b) then a else b

/-- `a * 2 ^ power`, rounded once, up to the bits of a NaN. -/
def scale (a : Double) (power : ℤ) : Double :=
  match decode a with
  | .finite negative magnitude => ofExact (F32.signed negative magnitude * (2 : ℚ) ^ power) negative
  | value => ofValue value

/-- `V_FLOOR_F64` and similar operations. An integer 0 keeps the sign of the operand. -/
def toIntegral (round : ℚ → ℤ) (bits : Double) : Double :=
  match decode bits with
  | .finite negative magnitude => ofExact (round (F32.signed negative magnitude)) negative
  | _ => bits

/-- Conversion to an integer between `low` and `high`: towards zero, saturating, and 0 for a NaN. -/
def toInteger (low high : ℤ) (bits : Double) : Word :=
  match decode bits with
  | .nan => 0
  | .inf negative => BitVec.ofInt 32 (if negative then low else high)
  | .finite negative magnitude =>
    BitVec.ofInt 32 (Max.max low (Min.min high (if negative then -⌊magnitude⌋ else ⌊magnitude⌋)))

/-- `V_CVT_I32_F64` and `V_CVT_U32_F64`. -/
def toInt (signed : Bool) (bits : Double) : Word :=
  if signed then toInteger (-2 ^ 31) (2 ^ 31 - 1) bits else toInteger 0 (2 ^ 32 - 1) bits

/-- `V_CVT_F64_I32` and `V_CVT_F64_U32`, which are exact. -/
def ofInt (signed : Bool) (bits : Word) : Double :=
  ofExact (if signed then bits.toInt else bits.toNat : ℤ) false

/-- Exponents of ordinary operands, for which `V_DIV_SCALE_F64` does nothing. -/
def ordinary (bits : Double) : Bool := decide (640 ≤ exponent bits ∧ exponent bits ≤ 1406)

/-- `V_DIV_FIXUP_F64` for a finite denominator and numerator that are not zero, or a special case that decides
the result. `none` where the exponents reach `UNDERFLOW_F64` or `OVERFLOW_F64`, which the manual does not
define. -/
def divFixup? (value denominator numerator : Double) : Option Double :=
  let negative := denominator.getLsbD 63 ^^ numerator.getLsbD 63
  match decode denominator, decode numerator with
  | .nan, _ | _, .nan | .inf _, .inf _ => some canonicalNaN
  | .inf _, .finite .. => some (encode negative 0)
  | .finite .., .inf _ => some (infinity negative)
  | .finite _ d, .finite _ n =>
    if d = 0 then some (if n = 0 then canonicalNaN else infinity negative)
    else if n = 0 then some (encode negative 0)
    else if ordinary denominator && ordinary numerator && decide (decode value ≠ .nan) then
      some ((if negative then 0x8000000000000000 else 0) ||| value &&& 0x7fffffffffffffff)
    else none

end F64

end AMDGPU
