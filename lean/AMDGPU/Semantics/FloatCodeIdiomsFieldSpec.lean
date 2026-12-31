import AMDGPU.Semantics.FloatCodeIdiomsSpec
import Mathlib.Data.Int.Log

/-!
The facts of `FloatCodeIdiomsSpec` over any ordered field, such as the reals, and for codes that are natural
numbers of any size. These are the domain of the lemmas in `PtxSem/Semantics/FloatCodeIdioms.lean`, and
each part names the lemma it corresponds to. `CodeValueExpected` connects them to registers.
-/

namespace AMDGPU.F32.AnyField

/-- The exponent and mantissa fields of a code. -/
def exponentOf (n : ℕ) : ℕ := n / 2 ^ 23 % 2 ^ 8
def mantissaOf (n : ℕ) : ℕ := n % 2 ^ 23

/-- The value of a code, by its fields. None for infinities and NaN. -/
def codeValue (𝕜 : Type*) [Field 𝕜] (n : ℕ) : Option 𝕜 :=
  let sign : 𝕜 := if n / 2 ^ 31 = 1 then -1 else 1
  if exponentOf n = 255 then none
  else if exponentOf n = 0 then some (sign * mantissaOf n * 2 ^ (-149 : ℤ))
  else some (sign * (2 ^ 23 + mantissaOf n) * 2 ^ ((exponentOf n : ℤ) - 150))

/-- The lower end of the reduced range, about `2/3`, and the number of binades the reduction removes. -/
abbrev reductionStart : ℕ := 0x3F2AAAAB
def binadesOf (n : ℕ) : ℤ := ((n : ℤ) - reductionStart) / 2 ^ 23

universe u

/-- `decode_fp32`: a register holds the value of its code. -/
def CodeValueExpected (𝕜 : Type u) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] : Prop :=
  ∀ bits : Word, codeValue 𝕜 bits.toNat = (number? bits).map (Rat.cast : ℚ → 𝕜)

variable (𝕜 : Type u) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- `expField_le`, `normal_of_le`, `abs_normal`, `log_normal`, `clog_normal`: magnitude and logarithms of a
value by the fields of its code. -/
def FieldsExpected : Prop :=
  ∀ (n : ℕ) (y : 𝕜), codeValue 𝕜 n = some y →
    exponentOf n ≤ 254 ∧ ((2 : 𝕜) ^ (-126 : ℤ) ≤ |y| → 1 ≤ exponentOf n) ∧
    (1 ≤ exponentOf n → |y| = (2 ^ 23 + mantissaOf n) * 2 ^ ((exponentOf n : ℤ) - 150) ∧
      Int.log 2 |y| = (exponentOf n : ℤ) - 127 ∧
      Int.clog 2 |y| = (exponentOf n : ℤ) - 127 + (if mantissaOf n = 0 then 0 else 1))

/-- `decode_pow2`, `expFloor`, `expFloor_subnormal`, `expCeil`, `biasedExp`: powers of two at the exponent. -/
def PowersExpected : Prop :=
  (∀ e : ℕ, 1 ≤ e → e ≤ 254 → codeValue 𝕜 (e * 2 ^ 23) = some ((2 : 𝕜) ^ ((e : ℤ) - 127))) ∧
  ∀ (n : ℕ) (y : 𝕜), codeValue 𝕜 n = some y →
    ((2 : 𝕜) ^ (-126 : ℤ) ≤ |y| → codeValue 𝕜 (n &&& 0x7F800000) = some ((2 : 𝕜) ^ Int.log 2 |y|) ∧
      (exponentOf n : ℤ) = Int.log 2 |y| + 127) ∧
    (|y| < (2 : 𝕜) ^ (-126 : ℤ) → n &&& 0x7F800000 = 0) ∧
    ((2 : 𝕜) ^ (-126 : ℤ) ≤ |y| → |y| ≤ (2 : 𝕜) ^ (127 : ℤ) →
      codeValue 𝕜 ((n + 0x7FFFFF) % 2 ^ 32 &&& 0x7F800000) = some ((2 : 𝕜) ^ Int.clog 2 |y|))

/-- `logRed_value`: the reduced code is that of `y * 2 ^ (-K)`. -/
def ReductionExpected : Prop :=
  ∀ (n : ℕ) (y : 𝕜), n < 2 ^ 31 → codeValue 𝕜 n = some y → (2 : 𝕜) ^ (-126 : ℤ) ≤ |y| →
    codeValue 𝕜 ((n : ℤ) - binadesOf n * 2 ^ 23).toNat = some (y * 2 ^ (-binadesOf n))

/-- `and_expMask`, `shr_and_expField`, `logRed_and`, `logRed_range` do not mention a value.
`NaturalCodeExpected` states them for the same codes. -/
def AllExpected : Prop :=
  CodeValueExpected 𝕜 ∧ FieldsExpected 𝕜 ∧ PowersExpected 𝕜 ∧ ReductionExpected 𝕜 ∧ NaturalCodeExpected

end AMDGPU.F32.AnyField
