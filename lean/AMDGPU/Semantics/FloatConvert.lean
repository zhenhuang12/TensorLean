import AMDGPU.Semantics.Arith

/-!
Conversions, rounding to integers and the clamp modifier (section 12.7 of the CDNA4 manual). Binary16
values follow `FLOAT_DENORM_MODE_16_64 = 3`, which keeps denormals.
-/

namespace AMDGPU

namespace F32

/-- `i32_to_f32` and `u32_to_f32`, rounded to nearest even. -/
def ofInt (value : ℤ) : Word := ofExact value false

/-- Conversion to an integer between `low` and `high`: towards zero, saturating, and 0 for a NaN. -/
def toInteger (low high : ℤ) (bits : Word) : Word :=
  match decode bits with
  | .nan => 0
  | .inf negative => BitVec.ofInt 32 (if negative then low else high)
  | .finite negative magnitude =>
    BitVec.ofInt 32 (Max.max low (min high (if negative then -⌊magnitude⌋ else ⌊magnitude⌋)))

/-- The nearest integer, and the even one of two. -/
def nearestEven (value : ℚ) : ℤ :=
  let low := ⌊value⌋
  if value - low < 1 / 2 ∨ value - low = 1 / 2 ∧ low % 2 = 0 then low else low + 1

/-- `V_FLOOR_F32` and similar operations. An integer 0 keeps the sign of the operand. -/
def toIntegral (target : Target) (op : FloatOp) (round : ℚ → ℤ) (bits : Word) : Word :=
  withNaN target op [bits] <| match decode bits with
    | .finite negative magnitude => ofExact (round (signed negative magnitude)) negative
    | _ => bits

/-- The output modifier `CLAMP` with `DX10_CLAMP = 1`: into [0, 1], and 0 for a NaN. -/
def clamp (bits : Word) : Word :=
  if isNaN bits || bits.getLsbD 31 then 0
  else if less 0x3f800000 bits then 0x3f800000 else bits

end F32

namespace F16

/-- What a binary16 code stands for. -/
def decode (bits : Half) : Value :=
  let negative := bits.getLsbD 15
  let exponent := (bits.extractLsb' 10 5).toNat
  let mantissa := (bits.extractLsb' 0 10).toNat
  if exponent = 31 then if mantissa = 0 then .inf negative else .nan
  else if exponent = 0 then .finite negative (mantissa * (2 : ℚ) ^ (-24 : ℤ))
  else .finite negative ((mantissa + 2 ^ 10) * (2 : ℚ) ^ ((exponent : ℤ) - 25))

/-- The code of a magnitude representable in binary16, or infinity above the largest. -/
def encode (negative : Bool) (magnitude : ℚ) : Half :=
  let sign : Half := if negative then 0x8000 else 0
  if Spec.Numerics.FloatFormat.fp16.maxFinite < magnitude then sign ||| 0x7c00
  else
    let exponent := max (Int.log 2 magnitude) (-14)
    let significand := (magnitude / (2 : ℚ) ^ (exponent - 10)).floor.toNat
    if significand < 2 ^ 10 then sign ||| BitVec.ofNat 16 significand
    else sign ||| BitVec.ofNat 16 ((exponent + 14).toNat * 2 ^ 10 + significand)

/-- `f32_to_f16`, rounded to nearest even. -/
def ofF32 (target : Target) (bits : Word) : Half :=
  match F32.decode bits with
  | .nan => ((device target).nanF16 bits).val
  | .inf negative => encode negative (2 ^ 16)
  | .finite negative magnitude => encode negative (Spec.Numerics.FloatFormat.fp16.round magnitude)

/-- `f16_to_f32` of the lower half of a register, which is exact. -/
def toF32 (target : Target) (bits : Word) : Word :=
  F32.withNaN target .cvtF32F16 [bits] (F32.ofValue (decode (bits.extractLsb' 0 16)))

/-- An operand of `V_PACK_B32_F16`. -/
def packed (target : Target) (bits : Half) : Half :=
  if Half.isNaN16 bits && !bits.getLsbD 9 then ((device target).nanPack bits).val else bits

/-- Round an exact result. An exact zero takes the sign `zeroNegative`. -/
def ofExact (exact : ℚ) (zeroNegative : Bool) : Half :=
  if exact = 0 then encode zeroNegative 0
  else encode (exact < 0) |Spec.Numerics.FloatFormat.fp16.round exact|

def canonicalNaN : Half := 0x7e00

def addValue : Value → Value → Half
  | .nan, _ | _, .nan => canonicalNaN
  | .inf a, .inf b => if a = b then encode a (2 ^ 16) else canonicalNaN
  | .inf a, _ | _, .inf a => encode a (2 ^ 16)
  | .finite a x, .finite b y => ofExact (F32.signed a x + F32.signed b y) (a && b)

def ofValue : Value → Half
  | .nan => canonicalNaN
  | .inf negative => encode negative (2 ^ 16)
  | .finite negative magnitude => ofExact (F32.signed negative magnitude) negative

def isNaN (bits : Half) : Bool := decide (decode bits = .nan)
def isSignaling (bits : Half) : Bool := isNaN bits && !bits.getLsbD 9
def isZero (bits : Half) : Bool := bits &&& 0x7fff == 0
def less (a b : Half) : Bool := F32.lessValue (decode a) (decode b)

/-- `V_MIN_F16` and, without `least`, `V_MAX_F16` with `IEEE = 1`, up to the bits of a NaN. -/
def extremum (least : Bool) (a b : Half) : Half :=
  if isSignaling a || isSignaling b then canonicalNaN
  else if isNaN a then b
  else if isNaN b then a
  else if isZero a && isZero b then (if a.getLsbD 15 = least then a else b)
  else if (if least then less a b else !less a b) then a else b

end F16

/-- A binary16 operation. As for binary32, a NaN result is some NaN chosen by `device target`. -/
def F16Op.eval (target : Target) (op : F16Op) (a b c : Half) : Half :=
  let (operands, result) := match op with
    | .add => ([a, b], F16.addValue (F16.decode a) (F16.decode b))
    | .mul => ([a, b], F16.ofValue (F32.exactMul (F16.decode a) (F16.decode b)))
    | .fma => ([a, b, c], F16.addValue (F32.exactMul (F16.decode a) (F16.decode b)) (F16.decode c))
    | .min => ([a, b], F16.extremum true a b)
    | .max => ([a, b], F16.extremum false a b)
  if F16.isNaN result then ((device target).nanHalf op operands).val else result

end AMDGPU
