import AMDGPU.Shared.KernelAttentionSpec
import CUDA.flash_attention_2.src.csrc.flash_attn.src.flash
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
Expected values of the FlashAttention-2 scores, their derivative and their mask, entry by entry over
`ℝ`, written from the reference implementation (`attention_ref`) without importing proofs.
-/

noncomputable section

namespace AMDGPU.Shared.Flash2

open Spec CUDA.flash_attention_2.src.csrc.flash_attn.src

variable {Hk G D Lq Lk : ℕ}

/-- `q @ k.mT` with the key-value heads repeated. -/
def dotProduct (params : flash.Attn ℝ Hk G D Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin Lk) : ℝ :=
  ∑ d, params.q h i d * params.k (kvHead h) j d

/-- `cap * tanh(x / cap)`, and `x` itself for a cap of `0`. -/
def softcapped (cap x : ℝ) : ℝ :=
  if cap = 0 then x else cap * Real.tanh (x / cap)

/-- The ALiBi bias, `0` without slopes. -/
def alibiBias (params : flash.Attn ℝ Hk G D Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin Lk) : ℝ :=
  match params.alibi_slopes with
  | some slopes => slopes h * |(i : ℝ) + Lk - Lq - j|
  | none => 0

/-- One attention score. -/
def score (params : flash.Attn ℝ Hk G D Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin Lk) : ℝ :=
  softcapped params.softcap (params.scale_softmax * dotProduct params h i j) - alibiBias params h i j

/-- Query `i` may attend key `j`. The window is around the key aligned with the query when both
sequences end together. A negative width leaves that side open. -/
def Sees {𝕜 : Type} (params : flash.Attn 𝕜 Hk G D Lq Lk) (i : Fin Lq) (j : Fin Lk) : Prop :=
  (0 ≤ params.window_size_left → (i : ℤ) + Lk - Lq - params.window_size_left ≤ j) ∧
    (0 ≤ params.window_size_right → (j : ℤ) ≤ i + Lk - Lq + params.window_size_right)

def ScoresExpected : Prop :=
  ∀ (Hk G D Lq Lk : ℕ) (params : flash.Attn ℝ Hk G D Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq)
    (j : Fin Lk), flash.scores params h i j = score params h i j

/-- The scores over any field, where the exponential functions are only named. -/
def ScoresFormulaExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] (Hk G D Lq Lk : ℕ)
    (params : flash.Attn 𝕜 Hk G D Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin Lk),
    let product := params.scale_softmax * ∑ d, params.q h i d * params.k (kvHead h) j d
    flash.scores params h i j =
      (if params.softcap = 0 then product else params.softcap * tanh (product / params.softcap)) -
        match params.alibi_slopes with
        | some slopes => slopes h * ((|(i : ℤ) + Lk - Lq - j| : ℤ) : 𝕜)
        | none => 0

def DscoresFormulaExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] (Hk G D Lq Lk : ℕ)
    (params : flash.Attn 𝕜 Hk G D Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin Lk),
    let product := params.scale_softmax * ∑ d, params.q h i d * params.k (kvHead h) j d
    flash.dscores params h i j = params.scale_softmax *
      if params.softcap = 0 then 1 else 1 - tanh (product / params.softcap) ^ 2

/-- `dscores` is the derivative of the score in the entry of `q @ k.mT`. -/
def DscoresExpected : Prop :=
  ∀ (Hk G D Lq Lk : ℕ) (params : flash.Attn ℝ Hk G D Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq)
    (j : Fin Lk),
    HasDerivAt
      (fun product => softcapped params.softcap (params.scale_softmax * product) - alibiBias params h i j)
      (flash.dscores params h i j) (dotProduct params h i j)

def VisibleExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] (Hk G D Lq Lk : ℕ)
    (params : flash.Attn 𝕜 Hk G D Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin Lk),
    flash.visible params h i j = true ↔ Sees params i j

/-- Problem `b` of a batch has its own rows and slopes, and shares the scalar settings. -/
def BatchProblemExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] (B Hk G D : ℕ) (seqlen_q seqlen_k : Fin B → ℕ)
    (batch : flash.BatchAttn 𝕜 B Hk G D seqlen_q seqlen_k) (b : Fin B),
    let problem := batch.problem b
    (∀ h i d, problem.q h i d = batch.q b i h d) ∧
    (∀ g j d, problem.k g j d = batch.k b j g d) ∧
    (∀ g j d, problem.v g j d = batch.v b j g d) ∧
    problem.scale_softmax = batch.scale_softmax ∧
    problem.window_size_left = batch.window_size_left ∧
    problem.window_size_right = batch.window_size_right ∧
    problem.softcap = batch.softcap ∧
    (batch.alibi_slopes = none → problem.alibi_slopes = none) ∧
    ∀ slopes, batch.alibi_slopes = some slopes → problem.alibi_slopes = some (slopes b)

end AMDGPU.Shared.Flash2
