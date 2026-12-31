import Mathlib.Data.Fin.Basic

/-!
Recurrences of values that a loop carries, and their closed forms. The statements are about sequences and
do not mention an instruction set. `MetaTheory.Recurrence` contains the proofs.
-/

namespace AMDGPU.Symbolic.Recurrence

/-- An associative binary operator with two-sided identity (commutativity NOT required). -/
structure AssocOpLaw (α : Type*) where
  add : α → α → α
  zero : α
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x

/-- Semiring laws needed for `f(k + 1) = a(k) ⊗ f(k) ⊕ b(k)` (commutativity NOT required). -/
structure SemiringLaw (α : Type*) extends AssocOpLaw α where
  mul : α → α → α
  one : α
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_zero : ∀ x, mul x zero = zero
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

/-- Left-to-right ordered sum `⨁_{j < k} term j`, preserving iteration order for non-commutative `⊕`. -/
def sumUp {α : Type*} (add : α → α → α) (zero : α) (term : ℕ → α) : ℕ → α
  | 0 => zero
  | k + 1 => add (sumUp add zero term k) (term k)

/-- Descending ordered product `⨂_{lo ≤ i < hi} a i = a(hi - 1) ⊗ ⋯ ⊗ a(lo)` (`one` when `hi ≤ lo`). -/
def prodDown {α : Type*} (S : SemiringLaw α) (a : ℕ → α) (lo : ℕ) : ℕ → α
  | 0 => S.one
  | k + 1 => if lo ≤ k then S.mul (a k) (prodDown S a lo k) else S.one

/-- General semiring closed form for `f(k + 1) = a(k) ⊗ f(k) ⊕ b(k)`. -/
def semiringForm {α : Type*} (S : SemiringLaw α) (a b : ℕ → α) (init : α) (k : ℕ) : α :=
  S.add (S.mul (prodDown S a 0 k) init)
        (sumUp S.add S.zero (fun j => S.mul (prodDown S a (j + 1) k) (b j)) k)

/-- A family of `r` loop-carried states with acyclic (topologically ordered) dependencies:
state `i`'s coefficients `a_fn i` and `b_fn i` may depend on `k` and on strictly earlier
states `j < i` (at any iteration `≤ N`, e.g., both `m(k)` and `m(k + 1)` in online softmax). -/
structure AcyclicSystem (r : ℕ) where
  α : Fin r → Type
  S : ∀ i : Fin r, SemiringLaw (α i)
  init : ∀ i : Fin r, α i
  a_fn : (i : Fin r) → (∀ j : Fin r, j < i → ℕ → α j) → ℕ → α i
  b_fn : (i : Fin r) → (∀ j : Fin r, j < i → ℕ → α j) → ℕ → α i

/-- Stratified closed form solved in topological dependency order `0, 1, ..., r - 1`. -/
def AcyclicSystem.closed {r : ℕ} (sys : AcyclicSystem r) : ∀ i : Fin r, ℕ → sys.α i
  | i =>
    let env : ∀ j : Fin r, j < i → ℕ → sys.α j := fun j _ => sys.closed j
    semiringForm (sys.S i) (sys.a_fn i env) (sys.b_fn i env) (sys.init i)
termination_by i => i.val
decreasing_by assumption

/-- Local-in-horizon hypothesis: for iterations `k < N`, `a_fn i` and `b_fn i` read earlier
states `j < i` only at iterations `m ≤ N`. -/
def AcyclicSystem.HorizonLocal {r : ℕ} (sys : AcyclicSystem r) (N : ℕ) : Prop :=
  ∀ (i : Fin r) (env₁ env₂ : ∀ j : Fin r, j < i → ℕ → sys.α j),
    (∀ j (hj : j < i) m, m ≤ N → env₁ j hj m = env₂ j hj m) →
    ∀ k < N, sys.a_fn i env₁ k = sys.a_fn i env₂ k ∧ sys.b_fn i env₁ k = sys.b_fn i env₂ k

end AMDGPU.Symbolic.Recurrence
