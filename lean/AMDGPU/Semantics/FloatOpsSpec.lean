import AMDGPU.Semantics.Arith
import AMDGPU.Semantics.FloatArithSpec
import Mathlib.Order.WithBot

/-!
Expected results of the remaining binary32 operations on register bits: negation, comparison,
maximum, scaling by a power of two, the conversions to and from bf16, and the special cases of
division. Each statement is written from the values and does not mention the bit manipulation.
-/

namespace AMDGPU.F32

open Spec.Numerics

/-- Position of a value on the extended number line. NaN has none, and both zeros have the same. -/
def order : Value → Option (WithBot (WithTop ℚ))
  | .nan => none
  | .inf true => some ⊥
  | .inf false => some ⊤
  | .finite negative magnitude => some ((signed negative magnitude : ℚ) : WithTop ℚ)

def opposite : Value → Value
  | .nan => .nan
  | .inf negative => .inf !negative
  | .finite negative magnitude => .finite (!negative) magnitude

/-- The bit tests name the classes of values. -/
def ClassesExpected : Prop :=
  ∀ bits : Word,
    (isNaN bits = true ↔ decode bits = .nan) ∧
    (isInf bits = true ↔ ∃ s, decode bits = .inf s) ∧
    (isZero bits = true ↔ ∃ s, decode bits = .finite s 0) ∧
    (isDenormal bits = true ↔ ∃ s m, decode bits = .finite s m ∧ 0 < m ∧ m < 2 ^ (-126 : ℤ))

/-- The `NEG` modifier. An addition with a negated operand is the rounded difference. -/
def NegateExpected : Prop :=
  (∀ target bits, decode (negate target bits) = opposite (decode bits)) ∧
  (∀ target bits x, number? bits = some x → number? (negate target bits) = some (-x)) ∧
  (∀ target a b x y, number? a = some x → number? b = some y → NoOverflow (x - y) →
    number? (add target a (negate target b)) = some (FloatFormat.fp32.round (x - y)))

/-- Comparisons follow the number line and are false when an operand is NaN. -/
def CompareExpected : Prop :=
  ∀ a b : Word,
    (less a b = true ↔ ∃ p q, order (decode a) = some p ∧ order (decode b) = some q ∧ p < q) ∧
    (equal a b = true ↔ ∃ p, order (decode a) = some p ∧ order (decode b) = some p)

/-- The maximum of two values that are not NaN. One quiet NaN is ignored, a signaling NaN or two quiet
ones give some NaN, and the maximum of two zeros is negative only if both are. -/
def MaxExpected : Prop :=
  ∀ (target : Target) (a b : Word),
    (∀ p q, order (decode a) = some p → order (decode b) = some q →
      order (decode (max target a b)) = some (p ⊔ q) ∧ (max target a b = a ∨ max target a b = b)) ∧
    (∀ s t, decode a = .finite s 0 → decode b = .finite t 0 →
      decode (max target a b) = .finite (s && t) 0) ∧
    (isSignaling a = true ∨ isSignaling b = true → decode (max target a b) = .nan) ∧
    (isSignaling a = false → isSignaling b = false → decode a = .nan →
      decode (max target a b) = decode b ∧ (decode b ≠ .nan → max target a b = b)) ∧
    (isSignaling a = false → isSignaling b = false → decode a ≠ .nan → decode b = .nan →
      max target a b = a)

/-- `scale` multiplies by a power of two and rounds once. -/
def ScaleExpected : Prop :=
  ∀ (bits : Word) (power : ℤ), decode (scale bits power) =
    match decode bits with
    | .finite s m => rounded (signed s m * 2 ^ power) s
    | other => other

/-- So does `V_LDEXP_F32`, by the signed integer in its second operand. -/
def LdexpExpected : Prop :=
  ∀ (target : Target) (bits power : Word), decode (ldexp target bits power) =
    match decode bits with
    | .finite s m => rounded (signed s m * 2 ^ power.toInt) s
    | other => other

/-- The exact value rounds to a finite bf16. -/
def FitsBf16 (exact : ℚ) : Prop := |FloatFormat.bf16.round exact| ≤ FloatFormat.bf16.maxFinite

/-- The conversion to bf16 rounds the number once to nearest even, keeps subnormals and the sign,
and gives infinity past the largest finite bf16. -/
def ToBf16Expected : Prop :=
  (∀ target bits, decode bits = .nan → decodeBf16 (toBf16 target bits) = .nan) ∧
  (∀ target bits s, decode bits = .inf s → decodeBf16 (toBf16 target bits) = .inf s) ∧
  (∀ target bits s m, decode bits = .finite s m →
    (FitsBf16 (signed s m) →
      decodeBf16 (toBf16 target bits) = .finite s |FloatFormat.bf16.round (signed s m)|) ∧
    (¬ FitsBf16 (signed s m) → decodeBf16 (toBf16 target bits) = .inf s))

/-- Widening is exact, and converting back gives the same value. -/
def OfBf16Expected : Prop :=
  ∀ (target : Target) (code : Half), decode (ofBf16 code) = decodeBf16 code ∧
    decodeBf16 (toBf16 target (ofBf16 code)) = decodeBf16 code

/-- The quotient of two values where IEEE 754 fixes it without rounding: NaN, infinities and zeros.
`none` for a quotient of nonzero numbers. -/
def specialQuotient : Value → Value → Option Value
  | .nan, _ | _, .nan => some .nan
  | .inf _, .inf _ => some .nan
  | .inf a, .finite b _ => some (.inf (a ^^ b))
  | .finite a _, .inf b => some (.finite (a ^^ b) 0)
  | .finite a x, .finite b y =>
    if y = 0 then if x = 0 then some .nan else some (.inf (a ^^ b))
    else if x = 0 then some (.finite (a ^^ b) 0) else none

/-- `V_DIV_FIXUP_F32` gives the IEEE quotient in every special case, whatever the first operand is.
For nonzero numbers it returns the first operand with the sign of the quotient, unless the exponents
put the quotient below the binary32 range, where the manual leaves the result open. -/
def DivFixupExpected : Prop :=
  ∀ (target : Target) (value denominator numerator : Word),
    (∀ q, specialQuotient (decode numerator) (decode denominator) = some q →
      decode (divFixup target value denominator numerator) = q) ∧
    (∀ a b x y, decode numerator = .finite a x → decode denominator = .finite b y → x ≠ 0 → y ≠ 0 →
      exponent denominator ≤ exponent numerator + 150 → ∀ s m, decode value = .finite s m →
      decode (divFixup target value denominator numerator) = .finite (a ^^ b) m)

end AMDGPU.F32
