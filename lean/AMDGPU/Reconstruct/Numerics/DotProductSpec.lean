import AMDGPU.Reconstruct.Numerics.StandardModelSpec

/-!
Error of a dot product computed in binary32 by any tree of `mul`, `fma` and `add`, for any
association and order.
-/

namespace AMDGPU.Reconstruct.Numerics

/-- A computation of a sum of products. Operands are register values. -/
inductive DotTree where
  | mul (a b : Word)
  | fma (a b : Word) (addend : DotTree)
  | add (left right : DotTree)
  deriving Repr

namespace DotTree

/-- What the instructions compute. -/
def value (target : Target) : DotTree → Word
  | mul a b => F32.mul target a b
  | fma a b addend => F32.fma target a b (addend.value target)
  | add left right => F32.add target (left.value target) (right.value target)

/-- The factors of each product. -/
def pairs : DotTree → List (Word × Word)
  | mul a b => [(a, b)]
  | fma a b addend => (a, b) :: addend.pairs
  | add left right => left.pairs ++ right.pairs

/-- The largest number of roundings between a product and the result. -/
def depth : DotTree → ℕ
  | mul _ _ => 1
  | fma _ _ addend => addend.depth + 1
  | add left right => max left.depth right.depth + 1

end DotTree

/-- The number of a finite register value. Used only where `FiniteOperands` holds. -/
def numberOf (bits : Word) : ℚ := (F32.number? bits).getD 0

def product (pair : Word × Word) : ℚ := numberOf pair.1 * numberOf pair.2

namespace DotTree

/-- No operand is an infinity or NaN. -/
def FiniteOperands (tree : DotTree) : Prop :=
  ∀ pair ∈ tree.pairs, (F32.number? pair.1).isSome ∧ (F32.number? pair.2).isSome

def exact (tree : DotTree) : ℚ := (tree.pairs.map product).sum

/-- The sum of the products' magnitudes, which cancellation does not reduce. -/
def magnitude (tree : DotTree) : ℚ := (tree.pairs.map fun pair => |product pair|).sum

/-- Largest growth of a value through the roundings. -/
def growth (tree : DotTree) : ℚ := (1 + unit32) ^ tree.depth

/-- The part of the error that comes from underflow of products. -/
def underflow (tree : DotTree) : ℚ := tree.growth * tree.pairs.length * eta32

/-- Even the largest partial result stays below the overflow threshold of binary32. -/
def InRange (tree : DotTree) : Prop :=
  F32.NoOverflow (tree.growth * tree.magnitude + tree.underflow)

end DotTree

/-- The result is a number within a relative error of the products' magnitudes plus the underflow
term. -/
def ForwardErrorExpected : Prop :=
  ∀ (target : Target) (tree : DotTree), tree.FiniteOperands → tree.InRange →
    ∃ result, F32.number? (tree.value target) = some result ∧
      |result - tree.exact| ≤ (tree.growth - 1) * tree.magnitude + tree.underflow

/-- The result is, up to the underflow term, the exact dot product of slightly changed products:
product `i` is multiplied by a factor within `growth - 1` of 1. -/
def BackwardErrorExpected : Prop :=
  ∀ (target : Target) (tree : DotTree), tree.FiniteOperands → tree.InRange →
    ∃ result, F32.number? (tree.value target) = some result ∧
      ∃ factors : List ℚ, factors.length = tree.pairs.length ∧
        (∀ factor ∈ factors, |factor - 1| ≤ tree.growth - 1) ∧
        |result - (List.zipWith (fun pair factor => product pair * factor) tree.pairs factors).sum| ≤
          tree.underflow

end AMDGPU.Reconstruct.Numerics
