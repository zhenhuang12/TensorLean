import Spec.Numerics.FloatFormat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Floor

/-!
Binary32 arithmetic on register bits, rounded to nearest even with subnormals kept
(`FLOAT_ROUND_MODE_32 = 0`, `FLOAT_DENORM_MODE_32 = 3`). A NaN result is the canonical quiet NaN.
The hardware may return another NaN payload, so statements about NaN bits are not supported.
-/

namespace AMDGPU

open Spec.Numerics

abbrev Word := BitVec 32

/-- What a binary32 code stands for. Zero keeps its sign. -/
inductive Value where
  | nan
  | inf (negative : Bool)
  | finite (negative : Bool) (magnitude : ℚ)
  deriving DecidableEq, Repr

namespace F32

def canonicalNaN : Word := 0x7fc00000

def decode (bits : Word) : Value :=
  let negative := bits.getLsbD 31
  let exponent := (bits.extractLsb' 23 8).toNat
  let mantissa := (bits.extractLsb' 0 23).toNat
  if exponent = 255 then if mantissa = 0 then .inf negative else .nan
  else if exponent = 0 then .finite negative (mantissa * (2 : ℚ) ^ (-149 : ℤ))
  else .finite negative ((mantissa + 2 ^ 23) * (2 : ℚ) ^ ((exponent : ℤ) - 150))

/-- The code of a magnitude representable in binary32, or infinity above the largest. -/
def encode (negative : Bool) (magnitude : ℚ) : Word :=
  let sign : Word := if negative then 0x80000000 else 0
  if FloatFormat.fp32.maxFinite < magnitude then sign ||| 0x7f800000
  else
    let exponent := max (Int.log 2 magnitude) (-126)
    let significand := (magnitude / (2 : ℚ) ^ (exponent - 23)).floor.toNat
    if significand < 2 ^ 23 then sign ||| BitVec.ofNat 32 significand
    else sign ||| BitVec.ofNat 32 ((exponent + 126).toNat * 2 ^ 23 + significand)

/-- Round an exact result. An exact zero takes the sign `zeroNegative`. -/
def ofExact (exact : ℚ) (zeroNegative : Bool) : Word :=
  if exact = 0 then encode zeroNegative 0
  else encode (exact < 0) |FloatFormat.fp32.round exact|

def signed (negative : Bool) (magnitude : ℚ) : ℚ := if negative then -magnitude else magnitude

def addValue : Value → Value → Word
  | .nan, _ | _, .nan => canonicalNaN
  | .inf a, .inf b => if a = b then encode a (2 ^ 128) else canonicalNaN
  | .inf a, _ | _, .inf a => encode a (2 ^ 128)
  | .finite a x, .finite b y => ofExact (signed a x + signed b y) (a && b)

/-- The product before rounding. -/
def exactMul : Value → Value → Value
  | .nan, _ | _, .nan => .nan
  | .inf a, .inf b => .inf (a ^^ b)
  | .inf a, .finite b y | .finite b y, .inf a => if y = 0 then .nan else .inf (a ^^ b)
  | .finite a x, .finite b y => .finite (a ^^ b) (x * y)

def ofValue : Value → Word
  | .nan => canonicalNaN
  | .inf negative => encode negative (2 ^ 128)
  | .finite negative magnitude => ofExact (signed negative magnitude) negative

def add (a b : Word) : Word := addValue (decode a) (decode b)
def mul (a b : Word) : Word := ofValue (exactMul (decode a) (decode b))
/-- Fused multiply-add rounds once. -/
def fma (a b c : Word) : Word := addValue (exactMul (decode a) (decode b)) (decode c)

theorem addValue_comm (a b : Value) : addValue a b = addValue b a := by
  cases a <;> cases b <;> simp only [addValue]
  · rename_i p q
    by_cases h : p = q
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · rw [add_comm, Bool.and_comm]

theorem add_comm (a b : Word) : add a b = add b a := addValue_comm _ _

end F32

end AMDGPU
