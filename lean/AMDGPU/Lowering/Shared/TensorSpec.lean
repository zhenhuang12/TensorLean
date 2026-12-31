import Spec.Syntax
import Spec.SpecDefinition
import Spec.TensorOps.Tensor
import Spec.TensorOps.Linalg
import Spec.TensorOps.Random
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum

/-!
Expected behaviour of the shared tensor representation, calls, products, random stream and
kernel specification, written from the PyTorch and Philox definitions without importing proofs.
-/

namespace AMDGPU.Shared

open Spec Spec.Tensor

/-! ### Syntax.lean -/

section
open scoped Spec

/-- `f(a, b)` and `f(a, name := v)` are Lean applications. -/
def CallSyntaxExpected : Prop :=
  ∀ (f : ℕ → (second : ℕ) → ℕ) (a b : ℕ), f(a, b) = f a b ∧ f(a, second := b) = f a b

/-- `~m` complements a mask at every entry. -/
def ComplementExpected : Prop :=
  ∀ (n : ℕ) (m : Fin n → Bool) (i : Fin n), (~m) i = !(m i)

end

/-! ### SpecDefinition.lean -/

/-- A stateless specification covers every input, keeps the unit state and gives no layout. -/
def SpecDefaultsExpected : Prop :=
  ∀ (In Out : Type) (f : Unit → In → Out),
    let spec : KernelSpec In Out := { f_math := f }
    (∀ s x, spec.Pre s x) ∧ (∀ s x, spec.f_machine s x = s) ∧ spec.f_math = f ∧
      spec.Layout.isNone

/-- A specification keeps a given precondition, state update and output function. -/
def SpecFieldsExpected : Prop :=
  ∀ (In Out State : Type) (pre : State → In → Prop) (next : State → In → State)
    (f : State → In → Out),
    let spec : KernelSpec In Out State := { Pre := pre, f_machine := next, f_math := f }
    spec.Pre = pre ∧ spec.f_machine = next ∧ spec.f_math = f

/-! ### TensorOps/Tensor.lean -/

/-- Tensors are curried functions. Every form of indexing reads the same entry. -/
def IndexingExpected : Prop :=
  ∀ (α : Type) (m n : ℕ) (x : Tensor α [m, n]) (i : Fin m) (j : Fin n),
    x[i, j] = x i j ∧ x[i][j] = x i j ∧ x[i.val] = x i

/-- `torch.nan_to_num(x, neginf=v)` replaces `-∞` alone. -/
def NanToNumExpected : Prop :=
  ∀ (α : Type) (m n : ℕ) (x : Tensor (WithBot α) [m, n]) (v : α) (i : Fin m) (j : Fin n),
    (x i j = ⊥ → nan_to_num x v i j = v) ∧
    ∀ a : α, x i j = (a : WithBot α) → nan_to_num x v i j = a

/-- Storing the entries of a tensor does not change it, whatever its shape. -/
def MemoExpected : Prop :=
  ∀ (α : Type) (s : List ℕ) (x : Tensor α s), memo x = x ∧ (memoBox x).shape = s

/-- A condition on an optional input holds when it is absent, and is the condition when given. -/
def OptionalExpected : Prop :=
  ∀ (α : Type) (p : α → Prop) [DecidablePred p] (a : α),
    decide (∀ b, (none : Option α) = some b → p b) = true ∧
    decide (∀ b, some a = some b → p b) = decide (p a)

/-! ### TensorOps/Linalg.lean -/

/-- The dot, matrix-vector, vector-matrix, matrix and batched matrix products. -/
def MatmulExpected : Prop :=
  ∀ (m k n b : ℕ) (x y : Tensor ℚ [k]) (A : Tensor ℚ [m, k]) (B : Tensor ℚ [k, n])
    (C : Tensor ℚ [b, m, k]) (D : Tensor ℚ [b, k, n]),
    (x @ y : ℚ) = ∑ l, x l * y l ∧
    (∀ i, (A @ y) i = ∑ l, A i l * y l) ∧
    (∀ j, (x @ B) j = ∑ l, x l * B l j) ∧
    (∀ i j, (A @ B) i j = ∑ l, A i l * B l j) ∧
    (∀ c i j, (C @ D) c i j = ∑ l, C c i l * D c l j)

/-- `x.mT` swaps the last two dimensions, under batch dimensions as well. -/
def TransposeExpected : Prop :=
  ∀ (b m n : ℕ) (x : Tensor ℚ [m, n]) (y : Tensor ℚ [b, m, n]),
    (∀ i j, xᵀ j i = x i j) ∧ ∀ c i j, yᵀ c j i = y c i j

/-- `torch.inverse` is a two-sided inverse of a matrix with nonzero determinant. -/
def InverseExpected : Prop :=
  ∀ (n : ℕ) (x : Tensor ℚ [n, n]), (Matrix.of x).det ≠ 0 → ∀ i j,
    ∑ l, x i l * inverse x l j = (if i = j then 1 else 0) ∧
    ∑ l, inverse x i l * x l j = (if i = j then 1 else 0)

/-- A product that reads the right operand transposed gives a different result. -/
def MatmulRejectsTransposed : Prop :=
  ∃ A B : Tensor ℚ [2, 2], (A @ B) ≠ (A @ Bᵀ)

/-! ### TensorOps/Random.lean -/

/-- Random123's known-answer vectors for Philox-4x32 with ten rounds (`kat_vectors`). The generator
writes counters in the same order as Random123. -/
def PhiloxExpected : Prop :=
  philox 10 0 ![0, 0, 0, 0] = ![0x6627e8d5, 0xe169c58d, 0xbc57ac4c, 0x9b00dbd8] ∧
  philox 10 0xffffffffffffffff ![0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff] =
    ![0x408f276d, 0x41c83b0e, 0xa20bc7c6, 0x6d5451fd] ∧
  philox 10 0x299f31d0a4093822 ![0x243f6a88, 0x85a308d3, 0x13198a2e, 0x03707344] =
    ![0xd16cfe09, 0x94fdcceb, 0x5001e420, 0x24126ea1]

/-- No rounds leave the counters unchanged. -/
def PhiloxZeroRounds : Prop :=
  ∀ (seed : BitVec 64) (c : Fin 4 → BitVec 32), philox 0 seed c = c

end AMDGPU.Shared
