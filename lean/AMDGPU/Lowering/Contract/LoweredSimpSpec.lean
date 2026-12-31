import AMDGPU.Lowering.LoweredSimp
import Mathlib.Basic.Real.Basic

/-!
Expected meaning of the terms `amd_lowered_simp` leaves, and the arithmetic it must reach on a
layout with every feature an attention kernel uses, written without importing proofs.
-/

namespace AMDGPU.Lowering.Contract

open Spec Spec.Tensor Spec.Numerics

/-- Quantifying over indices is quantifying over each dimension below its size. -/
def IndexQuantifiersExpected : Prop :=
  ∀ (m : ℕ) (n : Fin m → ℕ) (P : ℕ → ℕ → Prop),
    let shape : Shape := .dim m fun i => .dim (n i) fun _ => .scalar
    let at' (i : Index shape) : Prop := P i.1.val i.2.1.val
    ((∀ i, at' i) ↔ ∀ (a : ℕ) (inA : a < m) (b : ℕ), b < n ⟨a, inA⟩ → P a b) ∧
    ((∃ i, at' i) ↔ ∃ (a : ℕ) (inA : a < m) (b : ℕ), b < n ⟨a, inA⟩ ∧ P a b)

/-- Integers are an index exactly when each is in its dimension, whose size may depend on the
outer ones. They then name one index. -/
def IndexIntegersExpected : Prop :=
  (∀ (m : ℕ) (n : Fin m → ℕ) (a b c : ℤ),
    let shape : Shape := .dim m fun i => .dim (n i) fun _ => .scalar
    (InShape shape [a, b] ↔ ∃ i : Fin m, a = i ∧ 0 ≤ b ∧ b < n i) ∧
    ¬InShape shape [] ∧ ¬InShape shape [a] ∧ ¬InShape shape [a, b, c]) ∧
  ∀ (shape : Shape) (ints : List ℤ), InShape shape ints ↔ ∃! i : Index shape, i.toInts = ints

/-- Integers of every width, signed in two's complement and unsigned. -/
def LoadIntExpected : Prop :=
  ∀ (memory : Memory) (address : ℕ),
    let low : Word := memory.read address
    let double : BitVec 64 := memory.read (address + 4) ++ low
    let half : BitVec 16 := memory (address + 1) ++ memory address
    loadInt memory address .w8 true = (memory address).toInt ∧
    loadInt memory address .w8 false = (memory address).toNat ∧
    loadInt memory address .w16 true = half.toInt ∧ loadInt memory address .w16 false = half.toNat ∧
    loadInt memory address .w32 true = low.toInt ∧ loadInt memory address .w32 false = low.toNat ∧
    loadInt memory address .w64 true = double.toInt ∧
    loadInt memory address .w64 false = double.toNat

/-- One element against `allclose`: a bound relative to the specified real, exact infinities, and no
missing value. Without a tolerance the element is exact. -/
def ElementHoldsExpected : Prop :=
  ∀ (a b : ℝ) (p q : ℚ),
    let real (x : ℝ) : Option (SrcValue ℝ) := some (.real (.ofReal x))
    let close := ElementHolds (𝕜 := ℝ) (some (.allclose p q))
    (close (real a) (real b) ↔ |a - b| ≤ p + q * |b|) ∧
    (close (some (.real ⊤)) (some (.real ⊤)) ↔ 0 ≤ p) ∧ ¬close (some (.real ⊥)) (some (.real ⊤)) ∧
    ¬close (real a) (some (.real ⊤)) ∧ ¬close (some (.real ⊤)) (real b) ∧ ¬close none (real b) ∧
    (ElementHolds none (real a) (real b) ↔ a = b)

/-- One element against a bound relative to its scale. Without a scale the floor is left. In a format
with a choice of its own the element meets that choice, in another it is exact. -/
def ScaledHoldsExpected : Prop :=
  ∀ (a b s : ℝ) (p q : ℚ),
    let real (x : ℝ) : Option (SrcValue ℝ) := some (.real (.ofReal x))
    let choice (format : Option FloatFormat) : Prop := ChoiceHolds (𝕜 := ℝ)
      [(.bf16, .allclose p q), (.fp32, .scaled p q), (.fp16, .calcDiff p)] format
      (real a) (real b) (real s)
    (ScaledHolds p q (real a) (real b) (real s) ↔ |a - b| ≤ p * |s| + q) ∧
    (ScaledHolds p q (real a) (real b) none ↔ |a - b| ≤ q) ∧
    ¬ScaledHolds p q none (real b) (real s) ∧ ¬ScaledHolds p q (some (.real ⊤)) (real b) (real s) ∧
    ¬ScaledHolds p q (real a) (some (.real ⊤)) (real s) ∧
    (choice (some .bf16) ↔ |a - b| ≤ p + q * |b|) ∧ (choice (some .fp32) ↔ |a - b| ≤ p * |s| + q) ∧
    ¬choice (some .fp16) ∧ (choice (some .e4m3fn) ↔ a = b) ∧ (choice none ↔ a = b)

/-- A view for each feature: a BF16 matrix with strides, FP8 behind a cast, a scalar, a grid
extent, an optional tensor and an output to a tolerance. -/
structure Values (m n : ℕ) where
  matrix : Fin m → Fin n → ℝ
  small : ℝ
  length : ℤ
  groups : ℕ
  bias : Option ℝ
  result : Fin m → ℝ

def featureViews (m n : ℕ) (p q : ℚ) : List (TensorLayout (Values m n)) :=
  [{ shape := .dim m fun _ => .dim n fun _ => .scalar, tensor := Values.matrix
     var := fun _ _ => .var "X"
     f_layout := some fun i j => .add (.mul (.lit (i : ℕ)) (.var "stride")) (.lit (j : ℕ)) },
   { shape := .scalar, tensor := Values.small, var := .as (.float .e4m3fn) (.var "X")
     f_layout := some (.lit 5) },
   { shape := .scalar, tensor := Values.length, var := .var "length", f_layout := none },
   { shape := .scalar, tensor := Values.groups, var := .var "gridDim.x", f_layout := none },
   { shape := .scalar, tensor := Values.bias, var := .var "B", f_layout := some (.lit 1) },
   { shape := .dim m fun _ => .scalar, tensor := Values.result, var := fun _ => .var "Y"
     f_layout := some fun i => .lit (i : ℕ), tolerance := some (.allclose p q) }]

def featureBinding : Binding := Binding.ofVars [("X", .kernarg 0 (.pointer (.float .bf16))),
  ("Y", .kernarg 8 (.pointer (.float .fp32))), ("B", .kernarg 16 (.pointer (.float .fp16))),
  ("stride", .kernarg 24 (.int .w32 true)), ("length", .kernarg 28 (.int .w32 true))]

/-- The lowered views say what each cell's code stands for, at an address computed from arguments. -/
def FeatureViewsExpected : Prop :=
  ∀ (m n : ℕ) (p q : ℚ) (values : Values m n) (L : Dispatch) (memory : Memory),
    let pointer (offset : ℕ) : ℤ := loadNat L.kernarg offset 8
    let stride := loadInt L.kernarg 24 .w32 true
    let holds (format : FloatFormat) (count : ℕ) (address : ℤ) (x : ℝ) : Prop :=
      0 ≤ address ∧ ∃ r : ℚ, (r : ℝ) = x ∧
        floatValue format (loadNat memory address.toNat count) = some (.ofReal r)
    lower (𝕜 := ℝ) featureBinding L (featureViews m n p q) values memory ↔
      (∀ (i : Fin m) (j : Fin n), holds .bf16 2 (pointer 0 + 2 * (i * stride + j)) (values.matrix i j)) ∧
      holds .e4m3fn 1 (pointer 0 + 5) values.small ∧
      loadInt L.kernarg 28 .w32 true = values.length ∧ L.groups.x = values.groups ∧
      (∀ x, values.bias = some x → holds .fp16 2 (pointer 16 + 2) x) ∧
      ∀ i : Fin m, ∃ a : ℝ, holds .fp32 4 (pointer 8 + 4 * i) a ∧
        |a - values.result i| ≤ p + q * |values.result i|

structure NotationInput (n : ℕ) where
  allocated : Tensor ℝ [n]
  boxed : Tensor ℝ [n]
  scale : ℝ

/-- Three inputs in the layout notation: one the host allocates, one copied by boxes, and an element
of an array named by a numeral. -/
def notationViews (n : ℕ) : Option (List (TensorLayout (Unit × NotationInput n))) :=
  with (P, Q, V, count)
    [ { tensor := input.allocated[i] var := P allocated := count layout := i },
      { tensor := input.boxed[i] var := Q box := (64, count) swizzle := 128 layout := i },
      { tensor := input.scale var := V[1] } ]

def notationBinding : Binding := Binding.ofVars [("P", .kernarg 0 (.pointer (.float .fp32))),
  ("Q", .kernarg 8 (.pointer (.float .fp32))), ("V", .kernarg 16 (.pointer (.float .fp32))),
  ("count", .kernarg 24 (.int .w32 true))]

/-- The allocation and the box say nothing of the stored elements. Each view gives the cell at its
own pointer. -/
def NotationViewsExpected : Prop :=
  ∀ (n : ℕ) (views : List (TensorLayout (Unit × NotationInput n))) (input : NotationInput n)
    (L : Dispatch) (memory : Memory), notationViews n = some views →
    let holds (address : ℤ) (x : ℝ) : Prop :=
      0 ≤ address ∧ ∃ r : ℚ, (r : ℝ) = x ∧
        floatValue .fp32 (loadNat memory address.toNat 4) = some (.ofReal r)
    let pointer (offset : ℕ) : ℤ := loadNat L.kernarg offset 8
    lower (𝕜 := ℝ) notationBinding L views ((), input) memory ↔
      (∀ i : Fin n, holds (pointer 0 + 4 * i) (input.allocated i)) ∧
      (∀ i : Fin n, holds (pointer 8 + 4 * i) (input.boxed i)) ∧ holds (pointer 16 + 4) input.scale

end AMDGPU.Lowering.Contract
