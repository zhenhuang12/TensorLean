import AMDGPU.Semantics.FloatConvert

/-!
Binary64 instructions on register bits. As for binary32, a NaN result is some NaN chosen by `device target`.
-/

namespace AMDGPU

namespace F64

/-- `result`, with an unspecified NaN in place of a NaN. -/
def withNaN (target : Target) (op : F64Op) (operands : List Double) (result : Double) : Double :=
  if decode result = .nan then ((device target).nan64 op operands).val else result

def fma (a b c : Double) : Double := addValue (F32.exactMul (decode a) (decode b)) (decode c)

/-- `V_DIV_SCALE_F64` leaves ordinary operands alone. -/
def divScale (target : Target) (value denominator numerator : Double) : Double × Bool :=
  if (value = denominator ∨ value = numerator) ∧ ordinary denominator ∧ ordinary numerator then (value, false)
  else (device target).division64 .divScale [value, denominator, numerator]

/-- `V_CVT_F32_F64`. -/
def toF32 (target : Target) (bits : Double) : Word :=
  if decode bits = .nan then ((device target).nan64To32 bits).val else F32.ofValue (decode bits)

/-- `V_CVT_F64_F32`. -/
def ofF32 (target : Target) (bits : Word) : Double :=
  withNaN target .add [bits.setWidth 64] (ofValue (F32.decode bits))

end F64

/-- Operations with one result. -/
def F64Op.eval (target : Target) (op : F64Op) (a b c : Double) : Double :=
  let undocumented := ((device target).division64 op [a, b, c]).1
  match op with
  | .add => F64.withNaN target op [a, b] (F64.addValue (F64.decode a) (F64.decode b))
  | .mul => F64.withNaN target op [a, b] (F64.ofValue (F32.exactMul (F64.decode a) (F64.decode b)))
  | .fma => F64.withNaN target op [a, b, c] (F64.fma a b c)
  | .rcp => (device target).recip64 a
  | .sqrt => (device target).squareRoot64 a
  | .rsq => (device target).reciprocalSquareRoot64 a
  | .min => F64.withNaN target op [a, b] (F64.extremum true a b)
  | .max => F64.withNaN target op [a, b] (F64.extremum false a b)
  | .floor => F64.withNaN target op [a] (F64.toIntegral Int.floor a)
  | .ceil => F64.withNaN target op [a] (F64.toIntegral Int.ceil a)
  | .trunc => F64.withNaN target op [a] (F64.toIntegral (fun x => if x < 0 then ⌈x⌉ else ⌊x⌋) a)
  | .rndne => F64.withNaN target op [a] (F64.toIntegral F32.nearestEven a)
  -- The second operand is a 32-bit integer, extended with zeros.
  | .ldexp => F64.withNaN target op [a, b] (F64.scale a (b.setWidth 32).toInt)
  | .divScale => (F64.divScale target a b c).1
  -- The manual scales by 2^64 and allows a denormal result to be flushed.
  | .divFmas scale =>
    let sum := F64.fma a b c
    let denormal := F64.exponent sum = 0 ∧ sum &&& 0x7fffffffffffffff ≠ 0
    if scale ∨ denormal then undocumented else F64.withNaN target op [a, b, c] sum
  | .divFixup => match F64.divFixup? a b c with
    | some result => F64.withNaN target op [a, b, c] result
    | none => undocumented

end AMDGPU
