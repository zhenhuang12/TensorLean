import Spec.TensorOps.Pointwise
import Spec.TensorOps.Reduction
import Spec.TensorOps.Indexing
import Spec.TensorOps.Sorting
import Spec.TensorOps.NN

/-!
Expected behaviour of the shared tensor operations, written from the PyTorch definitions
without importing proofs. Analytic functions are over `ℝ`, the type specifications are stated on.
-/

namespace AMDGPU.Shared

open Spec Spec.Tensor

/-! ### TensorOps/Pointwise.lean -/

/-- Over `ℝ` the analytic functions are Mathlib's. -/
def AnalyticExpected : Prop :=
  ∀ x : ℝ, exp x = Real.exp x ∧ log x = Real.log x ∧ sqrt x = Real.sqrt x ∧
    tanh x = Real.tanh x ∧ (Transcendental.pi : ℝ) = Real.pi ∧ cos x = Real.cos x ∧
    sin x = Real.sin x ∧
    erf x = 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)

/-- On a tensor they act on each entry. -/
def AnalyticEntrywiseExpected : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ) (i : Fin n), exp x i = exp (x i) ∧ log x i = log (x i) ∧
    sqrt x i = sqrt (x i) ∧ tanh x i = tanh (x i) ∧
    (Transcendental.pi : Fin n → ℝ) i = Real.pi ∧ erf x i = erf (x i) ∧
    cos x i = cos (x i) ∧ sin x i = sin (x i)

/-- Arithmetic with a scalar, on either side, acts on each entry of a tensor of any rank. -/
def ScalarArithmeticExpected : Prop :=
  ∀ (m n : ℕ) (x : Tensor ℝ [m, n]) (c : ℝ) (i : Fin m) (j : Fin n),
    (c * x : Tensor ℝ [m, n]) i j = c * x i j ∧ (x * c : Tensor ℝ [m, n]) i j = x i j * c ∧
    (x / c : Tensor ℝ [m, n]) i j = x i j / c ∧ (x + c : Tensor ℝ [m, n]) i j = x i j + c ∧
    (x - c : Tensor ℝ [m, n]) i j = x i j - c

/-- The same for a tensor given as a function of its index, and decimal constants. -/
def ScalarFunctionExpected : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ) (c : ℝ) (i : Fin n),
    (c * x : Fin n → ℝ) i = c * x i ∧ (x / c : Fin n → ℝ) i = x i / c ∧
    (0.5 : Fin n → ℝ) i = 1 / 2

/-- The scalar passed to the helpers keeps its side of a non-commutative operation. -/
def ScalarSideExpected : Prop :=
  ∀ (m n : ℕ) (f : ℝ → ℝ → ℝ) (x : Tensor ℝ [m, n]) (c : ℝ) (i : Fin m) (j : Fin n),
    withScalarRight f x c i j = f (x i j) c ∧ withScalarLeft f c x i j = f c (x i j)

/-- The activation functions, from their PyTorch formulas. -/
def ActivationsExpected : Prop :=
  ∀ x : ℝ,
    rsqrt x = (Real.sqrt x)⁻¹ ∧ sigmoid x = 1 / (1 + Real.exp (-x)) ∧
    silu x = x / (1 + Real.exp (-x)) ∧
    gelu x = x / 2 * (1 + erf (x / Real.sqrt 2)) ∧
    gelu_tanh x =
      x / 2 * (1 + Real.tanh (Real.sqrt (2 / Real.pi) * (x + 44715 / 1000000 * x ^ 3)))

/-- Functions defined by cases. -/
def CasesExpected : Prop :=
  ∀ x lo hi beta threshold : ℝ,
    relu x = max x 0 ∧ clamp lo hi x = min (max x lo) hi ∧ clamp_min x lo = max x lo ∧
    clamp_max x hi = min x hi ∧ (0 < x → sign x = 1) ∧ (x < 0 → sign x = -1) ∧ sign (0 : ℝ) = 0 ∧
    (beta * x > threshold → softplus beta threshold x = x) ∧
    (beta * x ≤ threshold → softplus beta threshold x = Real.log (1 + Real.exp (beta * x)) / beta)

/-- They act on each entry of a tensor. -/
def CasesEntrywiseExpected : Prop :=
  ∀ (m n : ℕ) (x : Tensor ℝ [m, n]) (lo hi beta threshold : ℝ) (i : Fin m) (j : Fin n),
    relu x i j = relu (x i j) ∧ clamp lo hi x i j = clamp lo hi (x i j) ∧
    clamp_min x lo i j = clamp_min (x i j) lo ∧ clamp_max x hi i j = clamp_max (x i j) hi ∧
    sign x i j = sign (x i j) ∧
    softplus beta threshold x i j = softplus beta threshold (x i j)

/-! ### TensorOps/Reduction.lean -/

/-- Sums, means and nonzero counts are along the last dimension, for each leading index. -/
def SumsExpected : Prop :=
  ∀ (b n : ℕ) (x : Tensor ℝ [b, n]) (m : Tensor Bool [b, n]) (i : Fin b),
    sum x i = ∑ j, x i j ∧ mean x i = (∑ j, x i j) / n ∧
    (count_nonzero m : Tensor ℕ [b]) i = (Finset.univ.filter fun j => m i j = true).card

/-- `amax` of magnitudes is `0` for an empty row, otherwise the attained maximum. -/
def AmaxExpected : Prop :=
  ∀ (b n : ℕ) (x : Tensor ℝ [b, n]) (i : Fin b), (∀ j, 0 ≤ x i j) →
    (∀ j, x i j ≤ amax x i) ∧ (0 < n → ∃ j, amax x i = x i j) ∧ (n = 0 → amax x i = 0)

/-- `amax` of scores is `-∞` exactly for a row of only `-∞`. -/
def AmaxMaskedExpected : Prop :=
  ∀ (b n : ℕ) (x : Tensor (WithBot ℝ) [b, n]) (i : Fin b),
    (∀ j, x i j ≤ amax x i) ∧ (amax x i = ⊥ ↔ ∀ j, x i j = ⊥)

/-- Broadcasting repeats a row's value along the last dimension. -/
def BcastExpected : Prop :=
  ∀ (b n : ℕ) (x : Tensor ℝ [b]) (i : Fin b) (j : Fin n),
    (bcast x : Tensor ℝ [b, n]) i j = x i

/-- Softmax of unmasked scores. -/
def SoftmaxExpected : Prop :=
  ∀ (b n : ℕ) (x : Tensor ℝ [b, n]) (i : Fin b) (j : Fin n),
    softmax x i j = Real.exp (x i j) / ∑ k, Real.exp (x i k)

/-- A masked entry gets `0`, the others share the mass of the unmasked entries, and a row of only
`-∞` gives `0` (PyTorch gives NaN). -/
def SoftmaxMaskedExpected : Prop :=
  ∀ (b n : ℕ) (x : Tensor (WithBot ℝ) [b, n]) (i : Fin b) (j : Fin n),
    let mass : Fin n → ℝ := fun k => if x i k = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (x i k))
    softmax x i j = mass j / ∑ k, mass k ∧ (x i j = ⊥ → softmax x i j = 0)

/-- Log-sum-exp, with `-∞` left out and returned for a row of only `-∞`. -/
def LogsumexpExpected : Prop :=
  ∀ (b n : ℕ) (x : Tensor ℝ [b, n]) (y : Tensor (WithBot ℝ) [b, n]) (i : Fin b),
    (logsumexp x : Tensor ℝ [b]) i = Real.log (∑ j, Real.exp (x i j)) ∧
    ((∀ j, y i j = ⊥) → (logsumexp y : Tensor (WithBot ℝ) [b]) i = ⊥) ∧
    ((∃ j, y i j ≠ ⊥) → (logsumexp y : Tensor (WithBot ℝ) [b]) i =
      ((Real.log (∑ j, if y i j = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (y i j))) : ℝ) :
        WithBot ℝ))

/-! ### TensorOps/Sorting.lean -/

/-- `argmax` is the first index of a maximum. -/
def ArgmaxExpected : Prop :=
  ∀ (n : ℕ) [NeZero n] (x : Tensor ℚ [n]),
    (∀ j, x j ≤ x (argmax x)) ∧ ∀ i, (∀ j, x j ≤ x i) → argmax x ≤ i

/-- `sort` is the nonincreasing rearrangement. -/
def SortExpected : Prop :=
  ∀ (n : ℕ) (x : Tensor ℚ [n]),
    (∀ i j, i ≤ j → Tensor.sort x j ≤ Tensor.sort x i) ∧
    (List.ofFn (Tensor.sort x)).Perm (List.ofFn x)

/-- `argsort` visits every index once, larger entries first, equal entries by index. -/
def ArgsortExpected : Prop :=
  ∀ (n : ℕ) (x : Tensor ℚ [n]),
    Function.Bijective (argsort x) ∧
    ∀ i j, i < j → x (argsort x j) < x (argsort x i) ∨
      (x (argsort x j) = x (argsort x i) ∧ argsort x i < argsort x j)

/-- Prefix sums include the current entry. -/
def CumsumExpected : Prop :=
  ∀ (n : ℕ) (x : Tensor ℚ [n]) (i : Fin n),
    cumsum x i = ∑ j, if j ≤ i then x j else 0

/-- The affine recurrence starts at `0` and applies the entries in order. -/
def AffineScanExpected : Prop :=
  (∀ a b : Tensor ℚ [0], affineScan a b = 0) ∧
  ∀ (n : ℕ) (a b : Tensor ℚ [n + 1]),
    affineScan a b = a (Fin.last n) *
      affineScan (n := n) (fun i => a i.castSucc) (fun i => b i.castSucc) + b (Fin.last n)

/-- `nonzero` lists exactly the masked indices, increasing. -/
def NonzeroExpected : Prop :=
  ∀ (n : ℕ) (m : Tensor Bool [n]),
    (nonzero m).Pairwise (· < ·) ∧ ∀ i, i ∈ nonzero m ↔ m i = true

/-- Selected entries come first, in order, then the fill value. -/
def MaskedSelectExpected : Prop :=
  ∀ (n : ℕ) (x : Tensor ℚ [n]) (m : Tensor Bool [n]) (fill : ℚ) (j : Fin n),
    (∀ h : j.val < (nonzero m).length, masked_select x m fill j = x ((nonzero m)[j.val])) ∧
    ((nonzero m).length ≤ j.val → masked_select x m fill j = fill)

end AMDGPU.Shared
