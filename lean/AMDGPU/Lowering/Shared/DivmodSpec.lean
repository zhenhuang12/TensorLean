import Spec.Lowering.FastDivmodV2
import Mathlib.Data.Int.Notation

/-!
Integer meaning of a layout condition, and the expected contract of `FastDivmodDivisorV2`,
written from the quotient formula of `cutlass/cute/core.py` without importing proofs.
-/

namespace AMDGPU.Shared

open Spec Layout

/-- The value of an integer expression, by C's rules. A condition holds when it is nonzero. Array
elements have no value here. -/
def intValue (value : String → ℤ) : Expr → ℤ
  | .var name => value name
  | .get _ _ => 0
  | .lit k => k
  | .add a b => intValue value a + intValue value b
  | .sub a b => intValue value a - intValue value b
  | .mul a b => intValue value a * intValue value b
  | .div a b => (intValue value a).tdiv (intValue value b)
  | .mod a b => (intValue value a).tmod (intValue value b)
  | .ite c a b => if intValue value c ≠ 0 then intValue value a else intValue value b
  | .lt a b => if intValue value a < intValue value b then 1 else 0
  | .le a b => if intValue value a ≤ intValue value b then 1 else 0
  | .eq a b => if intValue value a = intValue value b then 1 else 0
  | .ne a b => if intValue value a ≠ intValue value b then 1 else 0
  | .and a b => if intValue value a ≠ 0 ∧ intValue value b ≠ 0 then 1 else 0
  | .or a b => if intValue value a ≠ 0 ∨ intValue value b ≠ 0 then 1 else 0
  | .not a => if intValue value a = 0 then 1 else 0
  | .pow a b => intValue value a ^ (intValue value b).toNat
  | .as _ p => intValue value p

def Holds (value : String → ℤ) (condition : Expr) : Prop := intValue value condition ≠ 0

/-- The fields of a divisor named `x`. -/
def divisorFields (divisor multiplier shift1 shift2 encoded : ℕ) : String → ℤ
  | "x.divisor" => divisor
  | "x.multiplier" => multiplier
  | "x.shift1" => shift1
  | "x.shift2" => shift2
  | "x.encodedDivisor" => encoded
  | _ => 0

/-- The quotient the kernel computes from the encoding, in unsigned 32-bit arithmetic. -/
def encodedQuotient (n multiplier shift1 shift2 : ℕ) : ℕ :=
  let high := n * multiplier / 2 ^ 32
  ((n - high) / 2 ^ shift1 + high) / 2 ^ shift2

/-- The contract says that the kernel's quotient is the quotient, for a positive divisor. -/
def FastDivmodV2Expected : Prop :=
  ∀ divisor multiplier shift1 shift2 encoded n : ℕ, multiplier < 2 ^ 32 →
    (Holds (divisorFields divisor multiplier shift1 shift2 encoded)
        (Expr.fastDivmodV2 (.var "x") (.lit n)) ↔
      divisor = 0 ∨ encodedQuotient n multiplier shift1 shift2 = n / divisor)

/-- The divisor in the encoding is the divisor carried beside it. -/
def FastDivmodV2EncodingExpected : Prop :=
  ∀ divisor multiplier shift1 shift2 encoded : ℕ,
    Holds (divisorFields divisor multiplier shift1 shift2 encoded)
      (Expr.fastDivmodV2Encoding (.var "x")) ↔ encoded = divisor

/-- Something other than a source variable has no fields, so its contract never holds. -/
def FastDivmodV2OtherExpected : Prop :=
  ∀ (value : String → ℤ) (k : ℤ) (n : Expr),
    ¬Holds value (Expr.fastDivmodV2 (.lit k) n) ∧ ¬Holds value (Expr.fastDivmodV2Encoding (.lit k))

/-- Encodings that meet the contract at every nonnegative `Int32` dividend. -/
def FastDivmodV2Accepts : Prop :=
  ∀ n : ℕ, n < 2 ^ 31 →
    Holds (divisorFields 1 1 0 0 1) (Expr.fastDivmodV2 (.var "x") (.lit n)) ∧
    Holds (divisorFields 3 1431655766 1 1 3) (Expr.fastDivmodV2 (.var "x") (.lit n)) ∧
    Holds (divisorFields 7 613566757 1 2 7) (Expr.fastDivmodV2 (.var "x") (.lit n))

/-- A multiplier one too small breaks the contract at some dividend. -/
def FastDivmodV2Rejects : Prop :=
  ∃ n : ℕ, n < 2 ^ 31 ∧
    ¬Holds (divisorFields 3 1431655765 1 1 3) (Expr.fastDivmodV2 (.var "x") (.lit n))

end AMDGPU.Shared
