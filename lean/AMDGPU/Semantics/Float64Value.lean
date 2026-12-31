import AMDGPU.Semantics.Float32Value

/-!
Binary64 codes and the exact results of the binary64 instructions, before the choice of a NaN. The modes are
those of every captured kernel: round to nearest even and keep denormals.
-/

namespace AMDGPU

abbrev Double := BitVec 64

/-- Binary64 operations. `divFmas` holds the bit of `VCC`. -/
inductive F64Op | add | mul | fma | rcp | divScale | divFmas (scale : Bool) | divFixup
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
