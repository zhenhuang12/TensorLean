import AMDGPU.Semantics.Accuracy
import AMDGPU.Semantics.Arith
import AMDGPU.Reconstruct.Numerics.DotProductSpec

/-!
Error of the BF16 matrix instructions (`V_MFMA_F32_*_BF16`). The manual promises fused multiply-add
with rounding to nearest even and denormals kept, whatever `MODE` and `EXEC` say, but not the order
of the additions. `AMDGPU.FusedDot` states that as a hypothesis, and the bounds hold for every order.
-/

namespace AMDGPU.Reconstruct.Numerics

/-- The product of two bf16 codes, as a number. Used only for finite codes. -/
def halfProduct (pair : Half × Half) : ℚ :=
  numberOf (F32.ofBf16 pair.1) * numberOf (F32.ofBf16 pair.2)

def FiniteHalves (pairs : List (Half × Half)) : Prop :=
  ∀ pair ∈ pairs, (F32.number? (F32.ofBf16 pair.1)).isSome ∧ (F32.number? (F32.ofBf16 pair.2)).isSome

def exactSum (pairs : List (Half × Half)) : ℚ := (pairs.map halfProduct).sum

def magnitudeSum (pairs : List (Half × Half)) : ℚ := (pairs.map fun pair => |halfProduct pair|).sum

/-- Growth through `count` roundings. -/
def roundings (count : ℕ) : ℚ := (1 + unit32) ^ count

/-- What `count` fused steps on values of total magnitude `size` can add. -/
def accumulationError (count : ℕ) (size : ℚ) : ℚ :=
  (roundings count - 1) * size + count * roundings count * eta32

/-- The largest partial result such an accumulation can have. -/
def accumulationSize (count : ℕ) (size : ℚ) : ℚ :=
  roundings count * size + count * roundings count * eta32

/-- One output element of a matrix instruction. -/
def MatrixElementExpected : Prop :=
  ∀ device, FusedDot device → ∀ (pairs : List (Half × Half)) (addend : Word) (start : ℚ),
    F32.number? addend = some start → FiniteHalves pairs →
    F32.NoOverflow (accumulationSize pairs.length (|start| + magnitudeSum pairs)) →
    ∃ r, F32.number? (device.dot pairs addend) = some r ∧
      |r - (start + exactSum pairs)| ≤
        accumulationError pairs.length (|start| + magnitudeSum pairs)

/-- The factors of element `(i, j)`: row `i` of `A` and column `j` of `B`. -/
def factors (shape : MfmaShape) (a b : Nat → Lanes Word) (i j : Nat) : List (Half × Half) :=
  (List.range shape.depth).map fun k => (shape.factor a i k, shape.factor b j k)

/-- Every element of `D = A * B + C`, at the register and lane where the instruction puts it. -/
def MatrixProductExpected : Prop :=
  ∀ target, FusedDot (device target) →
    ∀ (shape : MfmaShape) (a b c : Nat → Lanes Word) (reg : Nat) (lane : Fin 64) (start : ℚ),
    let pairs := factors shape a b (shape.row reg lane) (lane.val % shape.side)
    F32.number? (c reg)[lane] = some start → FiniteHalves pairs →
    F32.NoOverflow (accumulationSize shape.depth (|start| + magnitudeSum pairs)) →
    ∃ r, F32.number? (shape.result (device target).dot a b c reg)[lane] = some r ∧
      |r - (start + exactSum pairs)| ≤ accumulationError shape.depth (|start| + magnitudeSum pairs)

/-- A chain of matrix instructions, each adding to the result of the one before. -/
def chain (device : Device) (steps : ℕ → List (Half × Half)) (start : Word) : ℕ → Word
  | 0 => start
  | k + 1 => device.dot (steps k) (chain device steps start k)

/-- All products of the first `count` steps. -/
def chainPairs (steps : ℕ → List (Half × Half)) (count : ℕ) : List (Half × Half) :=
  (List.range count).flatMap steps

/-- After any number of steps the error is that of one accumulation of all the products. -/
def ChainExpected : Prop :=
  ∀ device, FusedDot device → ∀ (steps : ℕ → List (Half × Half)) (init : Word) (start : ℚ) (count : ℕ),
    let pairs := chainPairs steps count
    F32.number? init = some start → FiniteHalves pairs →
    F32.NoOverflow (accumulationSize pairs.length (|start| + magnitudeSum pairs)) →
    ∃ r, F32.number? (chain device steps init count) = some r ∧
      |r - (start + exactSum pairs)| ≤
        accumulationError pairs.length (|start| + magnitudeSum pairs)

end AMDGPU.Reconstruct.Numerics
