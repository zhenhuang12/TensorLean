import AMDGPU.Shared.KernelAttentionSpec
import CUDA.flash_attention_3.src.hopper.flash
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
Expected values of the FlashAttention-3 scores, masks, forward and backward, entry by entry over
`𝕜`, written from the PyTorch attention they implement without importing proofs.
-/

noncomputable section

namespace AMDGPU.Shared.Flash3

open Spec CUDA.flash_attention_3.src.hopper

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] {Hk G D Dv Lq Lk : ℕ}

/-! ### Scores and mask -/

/-- `q @ k.mT`, plus `qv @ v.mT` when `qv` is given, with the key-value heads repeated. -/
def dotProduct (params : flash.Attn 𝕜 Hk G D Dv Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin Lk) :
    𝕜 :=
  ∑ d, params.q h i d * params.k (kvHead h) j d +
    match params.qv with
    | some qv => ∑ e, qv h i e * params.v (kvHead h) j e
    | none => 0

/-- The score of a dot product. The kernels work in base 2, hence `log 2`. -/
def scoreOf (scaleLog2 softcapVal x : 𝕜) : 𝕜 :=
  log 2 * scaleLog2 * if softcapVal = 0 then x else tanh (softcapVal * x)

def score (params : flash.Attn 𝕜 Hk G D Dv Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin Lk) : 𝕜 :=
  scoreOf params.softmax_scale_log2 params.softcap_val (dotProduct params h i j)

/-- Query `i` may attend key `j`. The window is around the key aligned with the query when both
sequences end together, a negative width leaving that side open. With chunks, the key must be in the
chunk of the aligned key. -/
def Sees (params : flash.Attn 𝕜 Hk G D Dv Lq Lk) (i : Fin Lq) (j : Fin Lk) : Prop :=
  let aligned : ℤ := i + Lk - Lq
  (0 ≤ params.window_size_left → aligned - params.window_size_left ≤ j) ∧
    (0 ≤ params.window_size_right → (j : ℤ) ≤ aligned + params.window_size_right) ∧
    (0 < params.attention_chunk → (j : ℤ) / params.attention_chunk = aligned / params.attention_chunk)

def ScoresExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (Hk G D Dv Lq Lk : ℕ) (params : flash.Attn 𝕜 Hk G D Dv Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq)
    (j : Fin Lk), flash.scores params h i j = score params h i j

/-- `dscores` for any scale. It leaves `qv` out. -/
def DscoresValueExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] (Hk G D Dv Lq Lk : ℕ)
    (params : flash.Attn 𝕜 Hk G D Dv Lq Lk) (scale : 𝕜) (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin Lk),
    flash.dscores params scale h i j = scale * (if params.softcap_val = 0 then 1
      else 1 - tanh (params.softcap_val * ∑ d, params.q h i d * params.k (kvHead h) j d) ^ 2)

/-- With the constants the host computes, `scoreOf` is the scaled product, or the softcapped one. -/
def HostScaleExpected : Prop :=
  ∀ scale cap x : ℝ, scale ≠ 0 → cap ≠ 0 →
    scoreOf (scale / Real.log 2) 0 x = scale * x ∧
    scoreOf (cap / Real.log 2) (scale / cap) x = cap * Real.tanh (scale * x / cap)

/-- `dscores` is the derivative of the score in the dot product, for the scale the host passes. -/
def DscoresExpected : Prop :=
  ∀ (Hk G D Dv Lq Lk : ℕ) (params : flash.Attn ℝ Hk G D Dv Lq Lk) (scale : ℝ) (h : Fin (Hk * G))
    (i : Fin Lq) (j : Fin Lk), params.qv = none →
    scale = Real.log 2 * params.softmax_scale_log2 *
      (if params.softcap_val = 0 then 1 else params.softcap_val) →
    HasDerivAt (scoreOf params.softmax_scale_log2 params.softcap_val)
      (flash.dscores params scale h i j) (dotProduct params h i j)

def VisibleExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (Hk G D Dv Lq Lk : ℕ) (params : flash.Attn 𝕜 Hk G D Dv Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq)
    (j : Fin Lk), flash.visible params h i j = true ↔ Sees params i j

/-! ### Forward -/

section Forward

variable {Lc Ln Ro R2 Nsplit : ℕ}

/-- `x` rotated at `offset` positions after the first appended key, unchanged without rotary. -/
def rotated (rotary : Option (flash.Rotary 𝕜 Ro R2)) (offset : ℕ) (x : Tensor 𝕜 [D]) : Tensor 𝕜 [D] :=
  match rotary with
  | some table => table.rotate (table.pos + offset) x
  | none => x

/-- The problem attended after the new keys are appended: the cached keys unchanged, then the new
keys rotated. The query is rotated at its own position when the mask depends on positions, otherwise
at the position of the first new key. -/
def appended (params : flash.FwdIn 𝕜 Hk G D Dv Lq Lc Ln Ro R2 Nsplit) :
    flash.Attn 𝕜 Hk G D Dv Lq (Lc + Ln) :=
  { params.toAttn with
    q := fun h i => rotated params.rotary
      (if 0 ≤ params.window_size_left ∨ 0 ≤ params.window_size_right ∨ 0 < params.attention_chunk
        then i else 0) (params.q h i)
    k := fun g => Fin.addCases (params.k g) fun r => rotated params.rotary r (params.knew g r)
    v := fun g => Fin.addCases (params.v g) (params.vnew g) }

/-- Query `i` of head `h` sees key `j`, and the key belongs to split `s`. -/
def SeesInSplit (params : flash.FwdIn 𝕜 Hk G D Dv Lq Lc Ln Ro R2 Nsplit) (s : Fin Nsplit)
    (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin (Lc + Ln)) : Prop :=
  Sees (appended params) i j ∧ params.keySplit h i j = s

/-- Output, log-sum-exp, written rows and cache of the forward. -/
def ForwardExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (Hk G D Dv Lq Lc Ln Ro R2 Nsplit : ℕ) (params : flash.FwdIn 𝕜 Hk G D Dv Lq Lc Ln Ro R2 Nsplit),
    let attn := appended params
    let out := flash.forward params
    (∀ g j d, out.k g j d = attn.k g j d) ∧ (∀ g j e, out.v g j e = attn.v g j e) ∧
    ∀ (s : Fin Nsplit) (h : Fin (Hk * G)) (i : Fin Lq),
      (∀ e, out.oaccum s h i e =
        ∑ j, weightOver (SeesInSplit params s h i) (score attn h i) j * attn.v (kvHead h) j e) ∧
      out.softmax_lseaccum s h i = logSumOver (SeesInSplit params s h i) (score attn h i) ∧
      (out.written s h i = true ↔ Nsplit ≤ 1 ∨ ∃ j, SeesInSplit params s h i j)

variable {B : ℕ} {seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ}

/-- Problem `b` of a batch, its cached keys read from the state. -/
def forwardProblem
    (batch : flash.BatchFwdIn 𝕜 B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits)
    (state : flash.FwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k seqlen_knew numSplits) (b : Fin B) :
    flash.FwdIn 𝕜 Hk G D Dv (seqlen_q b) (seqlen_k b) (seqlen_knew b) Ro R2 (numSplits b) where
  q := fun h i d => batch.q b i h d
  k := fun g j d => state.k b ⟨j, Nat.lt_add_right _ j.isLt⟩ g d
  v := fun g j e => state.v b ⟨j, Nat.lt_add_right _ j.isLt⟩ g e
  qv := match batch.qv with
    | some qv => some fun h i e => qv b i h e
    | none => none
  softmax_scale_log2 := batch.softmax_scale_log2
  softcap_val := batch.softcap_val
  window_size_left := batch.window_size_left
  window_size_right := batch.window_size_right
  attention_chunk := batch.attention_chunk
  knew := fun g r d => batch.knew b r g d
  vnew := fun g r e => batch.vnew b r g e
  rotary := match batch.rotary with
    | some table => some
        { cos := table.cos, sin := table.sin, interleaved := table.interleaved, pos := table.pos b }
    | none => none
  keySplit := fun h i j => batch.keySplit b h i j

open Classical in
/-- The state after the forward of a batch. With more than one split, a row that sees no key of a
split keeps what `oaccum` held, while its log-sum-exp is always written. -/
def BatchForwardExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B Hk G D Dv Ro R2 : ℕ) (seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ)
    (batch : flash.BatchFwdIn 𝕜 B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits)
    (state : flash.FwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k seqlen_knew numSplits) (b : Fin B),
    let params := forwardProblem batch state b
    let attn := appended params
    let after := flash.batchForward batch state
    (∀ j g d, after.k b j g d = attn.k g j d) ∧ (∀ j g e, after.v b j g e = attn.v g j e) ∧
    ∀ (s : Fin (numSplits b)) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)),
      (∀ e, after.oaccum b s h i e =
        if numSplits b ≤ 1 ∨ ∃ j, SeesInSplit params s h i j then
          ∑ j, weightOver (SeesInSplit params s h i) (score attn h i) j * attn.v (kvHead h) j e
        else state.oaccum b s h i e) ∧
      after.softmax_lseaccum b s h i =
        logSumOver (SeesInSplit params s h i) (score attn h i)

/-! What the rounding errors of the output are relative to: the values weighted by their magnitudes. -/

def outputMagnitude (params : flash.FwdIn 𝕜 Hk G D Dv Lq Lc Ln Ro R2 Nsplit) (s : Fin Nsplit)
    (h : Fin (Hk * G)) (i : Fin Lq) (e : Fin Dv) : 𝕜 :=
  ∑ j, weightOver (SeesInSplit params s h i) (score (appended params) h i) j *
    |(appended params).v (kvHead h) j e|

def ForwardMagnitudeExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (Hk G D Dv Lq Lc Ln Ro R2 Nsplit : ℕ) (params : flash.FwdIn 𝕜 Hk G D Dv Lq Lc Ln Ro R2 Nsplit)
    (s : Fin Nsplit) (h : Fin (Hk * G)) (i : Fin Lq) (e : Fin Dv),
    flash.forwardScale params s h i e = outputMagnitude params s h i e

/-- Of the state only the outputs have a magnitude. The other fields are the state's own. -/
def BatchForwardMagnitudeExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B Hk G D Dv Ro R2 : ℕ) (seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ)
    (batch : flash.BatchFwdIn 𝕜 B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits)
    (state : flash.FwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k seqlen_knew numSplits),
    (∀ b s h i e, (state.scale batch).oaccum b s h i e =
      outputMagnitude (forwardProblem batch state b) s h i e) ∧
    (state.scale batch).k = state.k ∧ (state.scale batch).v = state.v ∧
    (state.scale batch).softmax_lseaccum = state.softmax_lseaccum

/-- The rotary table covers every position it is read at, and rotates something. -/
def ForwardValidExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (Hk G D Dv Lq Lc Ln Ro R2 Nsplit : ℕ) (params : flash.FwdIn 𝕜 Hk G D Dv Lq Lc Ln Ro R2 Nsplit),
    params.Valid ↔ ∀ table ∈ params.rotary,
      0 < Ln ∧ 2 * R2 ≤ D ∧ table.pos + Ln ≤ Ro ∧ table.pos + Lq ≤ Ro

/-- The rotary fields a layout reads are those of the table, all absent without it. -/
def RotaryFieldsExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B Hk G D Dv Ro R2 : ℕ) (seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ)
    (batch : flash.BatchFwdIn 𝕜 B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits),
    (batch.rotary = none → batch.rotary_cos = none ∧ batch.rotary_sin = none ∧
      batch.rotary_interleaved = none ∧ batch.rotary_pos = none) ∧
    ∀ table, batch.rotary = some table → batch.rotary_cos = some table.cos ∧
      batch.rotary_sin = some table.sin ∧ batch.rotary_interleaved = some table.interleaved ∧
      batch.rotary_pos = some table.pos

end Forward

/-! ### Backward -/

section Backward

open Classical in
/-- The attention probability, recovered from the score and the row's base-2 log-sum-exp. -/
def probability (params : flash.BwdIn 𝕜 Hk G D Dv Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq)
    (j : Fin Lk) : 𝕜 :=
  if Sees params.toAttn i j then
    exp (score params.toAttn h i j - params.softmax_lse_log2 h i * log 2)
  else 0

/-- The loss gradient in one entry of `q @ k.mT`: softmax's gradient, then the score's slope. -/
def productGradient (params : flash.BwdIn 𝕜 Hk G D Dv Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq)
    (j : Fin Lk) : 𝕜 :=
  probability params h i j *
    (∑ e, params.dout h i e * params.v (kvHead h) j e - params.dsoftmax_sum h i) *
    (params.softmax_scale * (if params.softcap_val = 0 then 1
      else 1 - tanh (params.softcap_val * ∑ d, params.q h i d * params.k (kvHead h) j d) ^ 2))

/-- `dq` leaves out the scale. `dk` and `dv` sum over the query heads of a key-value head. -/
def GradsExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (Hk G D Dv Lq Lk : ℕ) (params : flash.BwdIn 𝕜 Hk G D Dv Lq Lk),
    let out := flash.grads params
    (∀ h i d, out.dq h i d =
      (∑ j, productGradient params h i j * params.k (kvHead h) j d) / params.softmax_scale) ∧
    (∀ g j d, out.dk g j d =
      ∑ h with kvHead h = g, ∑ i, productGradient params h i j * params.q h i d) ∧
    ∀ g j e, out.dv g j e = ∑ h with kvHead h = g, ∑ i, probability params h i j * params.dout h i e

/-! What the rounding errors are relative to: the same sums with every term by its magnitude. -/

def productMagnitude (params : flash.BwdIn 𝕜 Hk G D Dv Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq)
    (j : Fin Lk) : 𝕜 :=
  probability params h i j *
    (∑ e, |params.dout h i e| * |params.v (kvHead h) j e| + |params.dsoftmax_sum h i|) *
    |params.softmax_scale * (if params.softcap_val = 0 then 1
      else 1 - tanh (params.softcap_val * ∑ d, params.q h i d * params.k (kvHead h) j d) ^ 2)|

def dqMagnitude (params : flash.BwdIn 𝕜 Hk G D Dv Lq Lk) (h : Fin (Hk * G)) (i : Fin Lq) (d : Fin D) :
    𝕜 :=
  (∑ j, productMagnitude params h i j * |params.k (kvHead h) j d|) / |params.softmax_scale|

def dkMagnitude (params : flash.BwdIn 𝕜 Hk G D Dv Lq Lk) (g : Fin Hk) (j : Fin Lk) (d : Fin D) : 𝕜 :=
  ∑ h with kvHead h = g, ∑ i, productMagnitude params h i j * |params.q h i d|

def dvMagnitude (params : flash.BwdIn 𝕜 Hk G D Dv Lq Lk) (g : Fin Hk) (j : Fin Lk) (e : Fin Dv) : 𝕜 :=
  ∑ h with kvHead h = g, ∑ i, probability params h i j * |params.dout h i e|

def GradsMagnitudeExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (Hk G D Dv Lq Lk : ℕ) (params : flash.BwdIn 𝕜 Hk G D Dv Lq Lk),
    let out := flash.gradsScale params
    (∀ h i d, out.dq h i d = dqMagnitude params h i d) ∧
    (∀ g j d, out.dk g j d = dkMagnitude params g j d) ∧
    ∀ g j e, out.dv g j e = dvMagnitude params g j e

variable {B : ℕ} {seqlen_q seqlen_k : Fin B → ℕ}

/-- Problem `b` of a batch. The backward has no `qv` and no chunks. -/
def backwardProblem (batch : flash.BatchBwdIn 𝕜 B Hk G D Dv seqlen_q seqlen_k) (b : Fin B) :
    flash.BwdIn 𝕜 Hk G D Dv (seqlen_q b) (seqlen_k b) where
  q := fun h i d => batch.q b i h d
  k := fun g j d => batch.k b j g d
  v := fun g j e => batch.v b j g e
  qv := none
  softmax_scale := batch.softmax_scale
  softmax_scale_log2 := batch.softmax_scale_log2
  softcap_val := batch.softcap_val
  window_size_left := batch.window_size_left
  window_size_right := batch.window_size_right
  attention_chunk := 0
  dout := fun h i e => batch.dout b i h e
  softmax_lse_log2 := fun h i => batch.softmax_lse_log2 b h i
  dsoftmax_sum := fun h i => batch.dsoftmax_sum b h i

/-- The state after the backward: the three accumulators are added to, `dk` and `dv` overwritten, and
an absent tensor stays absent. -/
def BackwardExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B Hk G D Dv : ℕ) (seqlen_q seqlen_k : Fin B → ℕ)
    (state : flash.BwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k)
    (batch : flash.BatchBwdIn 𝕜 B Hk G D Dv seqlen_q seqlen_k),
    let after := (flash.backward B Hk G D Dv seqlen_q seqlen_k).f_machine state batch
    let dk := fun b (h : Fin (Hk * G)) j d =>
      ∑ i, productGradient (backwardProblem batch b) h i j * batch.q b i h d
    let dv := fun b (h : Fin (Hk * G)) j e =>
      ∑ i, probability (backwardProblem batch b) h i j * batch.dout b i h e
    (∀ b h i d, after.dq_accum b h i d = state.dq_accum b h i d +
      (∑ j, productGradient (backwardProblem batch b) h i j * batch.k b j (kvHead h) d) /
        batch.softmax_scale) ∧
    (state.dk_accum = none → after.dk_accum = none) ∧
    (state.dv_accum = none → after.dv_accum = none) ∧
    (state.dk = none → after.dk = none) ∧ (state.dv = none → after.dv = none) ∧
    (∀ old, state.dk_accum = some old → ∃ new, after.dk_accum = some new ∧
      ∀ b g j d, new b g j d = old b g j d + ∑ h with kvHead h = g, dk b h j d) ∧
    (∀ old, state.dv_accum = some old → ∃ new, after.dv_accum = some new ∧
      ∀ b g j e, new b g j e = old b g j e + ∑ h with kvHead h = g, dv b h j e) ∧
    (∀ old, state.dk = some old → ∃ new, after.dk = some new ∧
      ∀ b j g d, new b j g d = ∑ h with kvHead h = g, dk b h j d) ∧
    ∀ old, state.dv = some old → ∃ new, after.dv = some new ∧
      ∀ b j g e, new b j g e = ∑ h with kvHead h = g, dv b h j e

/-- An accumulator's magnitude includes what it held. -/
def BackwardMagnitudeExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B Hk G D Dv : ℕ) (seqlen_q seqlen_k : Fin B → ℕ)
    (state : flash.BwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k)
    (batch : flash.BatchBwdIn 𝕜 B Hk G D Dv seqlen_q seqlen_k) (b : Fin B),
    let magnitude := state.scale batch
    let params := backwardProblem batch b
    (∀ h i d, magnitude.dq_accum b h i d = |state.dq_accum b h i d| + dqMagnitude params h i d) ∧
    (∀ g j d, (magnitude.dk_accum.map fun held => held b g j d) =
      state.dk_accum.map fun held => |held b g j d| + dkMagnitude params g j d) ∧
    (∀ g j e, (magnitude.dv_accum.map fun held => held b g j e) =
      state.dv_accum.map fun held => |held b g j e| + dvMagnitude params g j e) ∧
    (∀ j g d, (magnitude.dk.map fun held => held b j g d) =
      state.dk.map fun _ => dkMagnitude params g j d) ∧
    ∀ j g e, (magnitude.dv.map fun held => held b j g e) =
      state.dv.map fun _ => dvMagnitude params g j e

/-- The accumulators are there exactly for grouped-query attention, `dk` and `dv` exactly without. -/
def BackwardValidExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B Hk G D Dv : ℕ) (seqlen_q seqlen_k : Fin B → ℕ)
    (state : flash.BwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k)
    (batch : flash.BatchBwdIn 𝕜 B Hk G D Dv seqlen_q seqlen_k),
    (flash.backward B Hk G D Dv seqlen_q seqlen_k).Pre state batch ↔
      batch.softmax_scale ≠ 0 ∧ state.dk_accum.isSome = decide (1 < G) ∧
        state.dv_accum.isSome = decide (1 < G) ∧ state.dk.isSome = decide (G ≤ 1) ∧
        state.dv.isSome = decide (G ≤ 1)

end Backward

end AMDGPU.Shared.Flash3
