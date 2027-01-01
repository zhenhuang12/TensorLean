import Spec
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Entry-by-entry vocabulary of the attention contracts: which key-value head a query head reads, and
the softmax and log-sum-exp of the scores a mask leaves.
-/

noncomputable section

namespace AMDGPU.Shared

/-- The key-value head that query head `h` reads, each head serving `G` query heads: `h // G`. -/
def kvHead {Hk G : ℕ} (h : Fin (Hk * G)) : Fin Hk :=
  ⟨h / G, Nat.div_lt_of_lt_mul (Nat.mul_comm Hk G ▸ h.isLt)⟩

open Classical in
/-- `exp` of the scores that `sees` keeps, `0` for the others. -/
def visibleMass {n : ℕ} (sees : Fin n → Prop) (score : Fin n → ℝ) (j : Fin n) : ℝ :=
  if sees j then Real.exp (score j) else 0

/-- Softmax over the scores that `sees` keeps. Without any, every weight is `0`. -/
def attentionWeight {n : ℕ} (sees : Fin n → Prop) (score : Fin n → ℝ) (j : Fin n) : ℝ :=
  visibleMass sees score j / ∑ k, visibleMass sees score k

open Classical in
/-- Log-sum-exp over the scores that `sees` keeps, `-∞` without any. -/
def attentionLogSum {n : ℕ} (sees : Fin n → Prop) (score : Fin n → ℝ) : WithBot ℝ :=
  if ∃ j, sees j then ((Real.log (∑ j, visibleMass sees score j) : ℝ) : WithBot ℝ) else ⊥

open Classical in
/-- The same log-sum-exp, with `+∞` for a row that sees nothing, as some kernels store it. -/
def attentionLogSumTop {n : ℕ} (sees : Fin n → Prop) (score : Fin n → ℝ) : WithTop ℝ :=
  if ∃ j, sees j then ((Real.log (∑ j, visibleMass sees score j) : ℝ) : WithTop ℝ) else ⊤

/-! The same over any field, with the exponential and logarithm of the specifications. Over `ℝ` they are the
definitions above. -/

section
variable {𝕜 : Type} [Field 𝕜] [Spec.Transcendental 𝕜] {n : ℕ} (sees : Fin n → Prop) (score : Fin n → 𝕜)

open Classical in
def massOver (j : Fin n) : 𝕜 := if sees j then Spec.exp (score j) else 0

def weightOver (j : Fin n) : 𝕜 := massOver sees score j / ∑ k, massOver sees score k

open Classical in
def logSumOver : WithBot 𝕜 :=
  if ∃ j, sees j then ((Spec.log (∑ j, massOver sees score j) : 𝕜) : WithBot 𝕜) else ⊥

end

end AMDGPU.Shared
