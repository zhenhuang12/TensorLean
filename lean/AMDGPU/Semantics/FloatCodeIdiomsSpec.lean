import AMDGPU.Semantics.FloatArithSpec
import AMDGPU.Semantics.Wave

/-!
Expected effect of integer instructions on a register that holds a binary32 number `y`: masking,
shifting or offsetting its code gives powers of two at `y`'s exponent, the exponent as an integer,
or `y` scaled into one binade. The operations are those of `VOp2.eval`.
-/

namespace AMDGPU.F32

/-- The exponent field of a code, a number below 256. -/
def exponentField (bits : Word) : ℕ := bits.toNat / 2 ^ 23 % 2 ^ 8

/-- `v_and_b32 0x7f800000` of any code, infinities and NaN included, keeps the exponent field. -/
def ExponentMaskExpected : Prop :=
  ∀ bits : Word, (VOp2.and.eval 0x7f800000 bits).toNat = exponentField bits * 2 ^ 23

/-- `v_lshrrev_b32 23`, then `v_and_b32 255`, of any code gives the exponent field. -/
def ExponentShiftExpected : Prop :=
  ∀ bits : Word, (VOp2.and.eval 255 (VOp2.lshrrev.eval 23 bits)).toNat = exponentField bits

/-- `v_and_b32 0x7f800000` keeps the exponent: the power of two at or below a normal `|y|`, and
zero for a subnormal. -/
def ExponentFloorExpected : Prop :=
  ∀ (bits : Word) (y : ℚ), number? bits = some y →
    ((2 : ℚ) ^ (-126 : ℤ) ≤ |y| →
      number? (VOp2.and.eval 0x7f800000 bits) = some (2 ^ Int.log 2 |y|)) ∧
    (|y| < (2 : ℚ) ^ (-126 : ℤ) → VOp2.and.eval 0x7f800000 bits = 0)

/-- Adding `0x7fffff` first gives the power of two at or above `|y|`. -/
def ExponentCeilExpected : Prop :=
  ∀ (bits : Word) (y : ℚ), number? bits = some y → (2 : ℚ) ^ (-126 : ℤ) ≤ |y| →
    |y| ≤ (2 : ℚ) ^ (127 : ℤ) →
    number? (VOp2.and.eval 0x7f800000 (VOp2.addU32.eval 0x7fffff bits)) =
      some (2 ^ Int.clog 2 |y|)

/-- `v_lshrrev_b32 23`, then `v_and_b32 255`: the biased exponent as an integer. -/
def BiasedExponentExpected : Prop :=
  ∀ (bits : Word) (y : ℚ), number? bits = some y → (2 : ℚ) ^ (-126 : ℤ) ≤ |y| →
    ((VOp2.and.eval 255 (VOp2.lshrrev.eval 23 bits)).toNat : ℤ) = Int.log 2 |y| + 127

/-- `v_lshlrev_b32 23` of a biased exponent: the code of the power of two. -/
def PowerOfTwoExpected : Prop :=
  ∀ exponent : Word, 1 ≤ exponent.toNat → exponent.toNat ≤ 254 →
    number? (VOp2.lshlrev.eval 23 exponent) = some (2 ^ ((exponent.toNat : ℤ) - 127))

/-- The code of the lower end `c` of the reduced range, about `2/3`. -/
def reductionBase : Word := 0x3f2aaaab

/-- The exponent part removed by the reduction, `(bits - c) & 0xff800000`. -/
def reductionOffset (bits : Word) : Word := VOp2.and.eval 0xff800000 (bits - reductionBase)

/-- The number of binades `k` that the reduction removes, for any code: the distance from the base,
divided by `2 ^ 23` and rounded down. -/
def reductionExponent (bits : Word) : ℤ := ((bits.toNat : ℤ) - reductionBase.toNat) / 2 ^ 23

/-- The offset of every code without a sign bit, infinities and NaN included, is `k * 2 ^ 23` modulo
`2 ^ 32`. With a sign bit the masked difference is the same number, so the domain is every code. -/
def ReductionOffsetExpected : Prop :=
  ∀ bits : Word, ((reductionOffset bits).toNat : ℤ) = reductionExponent bits * 2 ^ 23 % 2 ^ 32

/-- The reduced code `n - k * 2 ^ 23` of every code `n` lies in the binade from the base. It does not
wrap, so it is the register's content. -/
def ReductionRangeExpected : Prop :=
  ∀ bits : Word,
    ((bits - reductionOffset bits).toNat : ℤ) = bits.toNat - reductionExponent bits * 2 ^ 23 ∧
    reductionBase.toNat ≤ (bits - reductionOffset bits).toNat ∧
    (bits - reductionOffset bits).toNat < reductionBase.toNat + 2 ^ 23

/-- The same four facts for codes as natural numbers of any size, the domain of the PTX lemmas
`and_expMask`, `shr_and_expField`, `logRed_and` and `logRed_range`. -/
def NaturalCodeExpected : Prop :=
  ∀ n : ℕ,
    let base : ℕ := 0x3f2aaaab
    let exponent : ℤ := ((n : ℤ) - base) / 2 ^ 23
    n &&& 0x7f800000 = n / 2 ^ 23 % 2 ^ 8 * 2 ^ 23 ∧
    n / 2 ^ 23 &&& 255 = n / 2 ^ 23 % 2 ^ 8 ∧
    (n < 2 ^ 31 → (n + 2 ^ 32 - base) % 2 ^ 32 &&& 0xff800000 = (exponent * 2 ^ 23 % 2 ^ 32).toNat) ∧
    (base : ℤ) ≤ n - exponent * 2 ^ 23 ∧ (n : ℤ) - exponent * 2 ^ 23 < base + 2 ^ 23

/-- The reduction of a logarithm: subtracting the offset, `k * 2 ^ 23` as a signed integer, scales
a positive normal `y` by `2 ^ (-k)` into `[c, 2 c)`. -/
def LogReductionExpected : Prop :=
  ∀ (bits : Word) (y : ℚ), number? bits = some y → (2 : ℚ) ^ (-126 : ℤ) ≤ y →
    ∃ k : ℤ, (reductionOffset bits).toInt = k * 2 ^ 23 ∧
      number? (bits - reductionOffset bits) = some (y * 2 ^ (-k)) ∧
      ∃ c, number? reductionBase = some c ∧ c ≤ y * 2 ^ (-k) ∧ y * 2 ^ (-k) < 2 * c

end AMDGPU.F32
