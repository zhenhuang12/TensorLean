import AMDGPU.Semantics.Accuracy
import AMDGPU.Semantics.FloatArithSpec
import AMDGPU.Symbolic.ValueEval

/-!
Expected distance between the bits of a compiled exponential, logarithm or quotient and the real function
that `Term.readMath` names. The accuracy of the approximate instructions is the premise `Approximate`.
-/

namespace AMDGPU.Symbolic.Contracts

/-- The operation has the exact value `value`, and its bits hold a number within `bound` of it. -/
def Near (target : AMDGPU.Target) (op : MathOp) (args : List Word) (value bound : ℝ) : Prop :=
  Exact.math op (args.map .ofBits) = .finite value ∧
    ∃ r : ℚ, F32.number? (op.eval target args) = some r ∧ |(r : ℝ) - value| ≤ bound

/-- `e ^ x` for `x ≤ 88`. The relative error grows with `|x|`, and a result below the normal range can be
flushed. -/
def ExponentialNearExpected : Prop := ∀ target, Approximate (device target) → ∀ (a : Word) (x : ℚ),
  F32.number? a = some x → x ≤ 88 → |x| ≤ 2 ^ (20 : ℕ) →
    Near target .exp [a] (Real.exp x) ((|(x : ℝ)| + 1) * 2 ^ (-22 : ℤ) * Real.exp x + 2 ^ (-126 : ℤ))

/-- `log₂ x`, `ln x` and `ln x + m` for every positive number `x`, denormal ones included. -/
def LogarithmNearExpected : Prop := ∀ target, Approximate (device target) → ∀ (a b : Word) (x m : ℚ),
  F32.number? a = some x → 0 < x →
    Near target .log2 [a] (Real.logb 2 x) (2 ^ (-22 : ℤ) * |Real.logb 2 x| + 2 ^ (-125 : ℤ)) ∧
    Near target .log [a] (Real.log x) (2 ^ (-21 : ℤ) * |Real.log x| + 2 ^ (-125 : ℤ)) ∧
    (F32.number? b = some m → |m| ≤ 2 ^ (100 : ℕ) →
      Near target .logAdd [a, b] (Real.log x + m)
        (2 ^ (-21 : ℤ) * (|Real.log x| + |(m : ℝ)|) + 2 ^ (-125 : ℤ)))

/-- `x / y` for operands that need no scaling and a quotient in the same range. -/
def QuotientNearExpected : Prop := ∀ target, Approximate (device target) → ∀ (a b : Word) (x y : ℚ),
  F32.number? a = some x → F32.number? b = some y → 2 ^ (-102 : ℤ) ≤ |x| →
  2 ^ (-125 : ℤ) ≤ |y| → |y| ≤ 2 ^ (125 : ℤ) → 2 ^ (-95 : ℤ) ≤ |x / y| → |x / y| < 2 ^ (95 : ℤ) →
    Near target .quotient [a, b] (x / y) ((2 ^ (-24 : ℤ) + 2 ^ (-42 : ℤ)) * |(x : ℝ) / y|)

end AMDGPU.Symbolic.Contracts
