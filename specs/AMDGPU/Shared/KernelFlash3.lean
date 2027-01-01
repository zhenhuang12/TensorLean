import AMDGPU.Shared.KernelFlash3Spec
import AMDGPU.Shared.KernelAttention

noncomputable section

namespace AMDGPU.Shared.Flash3

open Spec CUDA.flash_attention_3.src.hopper

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

/-! ### Scores and mask -/

theorem scores_expected : ScoresExpected := by
  intro 𝕜 _ _ _ Hk G D Dv Lq Lk params h i j
  obtain ⟨q, k, v, qv, scale, cap, left, right, chunk⟩ := params
  by_cases uncapped : cap = 0 <;> cases qv <;>
    simp [flash.scores, score, scoreOf, dotProduct, uncapped] <;> rfl

theorem scoreOf_real (scaleLog2 cap x : ℝ) : scoreOf scaleLog2 cap x =
    Real.log 2 * scaleLog2 * if cap = 0 then x else Real.tanh (cap * x) := rfl

theorem host_scale_expected : HostScaleExpected := by
  intro scale cap x scale_ne cap_ne
  have log_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  constructor
  · simp only [scoreOf_real, ite_true]
    field_simp
  · rw [scoreOf_real, ite_eq_right (div_ne_zero scale_ne cap_ne), mul_div_cancel₀ _ log_ne, div_mul_eq_mul_div]

theorem dscores_value_expected : DscoresValueExpected := by
  intro 𝕜 _ _ _ Hk G D Dv Lq Lk params scale h i j
  by_cases uncapped : params.softcap_val = 0
  · simp [flash.dscores, uncapped]
  · simp only [flash.dscores, uncapped, ite_false]
    rfl

theorem dscores_expected : DscoresExpected := by
  intro Hk G D Dv Lq Lk params scale h i j no_qv host
  have product : dotProduct params h i j = ∑ d, params.q h i d * params.k (kvHead h) j d := by
    simp [dotProduct, no_qv]
  have value : flash.dscores params scale h i j = scale * (if params.softcap_val = 0 then 1
      else 1 - Real.tanh (params.softcap_val * ∑ d, params.q h i d * params.k (kvHead h) j d) ^ 2) :=
    dscores_value_expected _ _ _ _ _ _ params scale h i j
  rw [value, ← product, host]
  by_cases uncapped : params.softcap_val = 0
  · have same : scoreOf params.softmax_scale_log2 0 =
        fun x => Real.log 2 * params.softmax_scale_log2 * x := by
      funext x
      simp [scoreOf_real]
    simpa [same, uncapped] using (hasDerivAt_id (dotProduct params h i j)).const_mul
      (Real.log 2 * params.softmax_scale_log2)
  · have inner := (hasDerivAt_id (dotProduct params h i j)).const_mul params.softcap_val
    have outer := ((hasDerivAt_tanh _).comp _ inner).const_mul
      (Real.log 2 * params.softmax_scale_log2)
    simp only [uncapped, ite_false]
    have same : scoreOf params.softmax_scale_log2 params.softcap_val =
        fun x => Real.log 2 * params.softmax_scale_log2 * Real.tanh (params.softcap_val * x) := by
      funext x
      simp [scoreOf_real, uncapped]
    rw [same]
    refine outer.congr_deriv ?_
    simp only [id]
    ring

theorem visible_expected : VisibleExpected := by
  intro 𝕜 _ _ _ Hk G D Dv Lq Lk params h i j
  have chunk : ((params.attention_chunk : ℤ) = 0 ∨
      ((i : ℤ) + Lk - Lq) / params.attention_chunk * params.attention_chunk ≤ j ∧
      (j : ℤ) < ((i : ℤ) + Lk - Lq) / params.attention_chunk * params.attention_chunk +
        params.attention_chunk) ↔
      (0 < params.attention_chunk →
        (j : ℤ) / params.attention_chunk = ((i : ℤ) + Lk - Lq) / params.attention_chunk) := by
    rcases Nat.eq_zero_or_pos params.attention_chunk with none | positive
    · simp [none]
    · have positive' : (0 : ℤ) < params.attention_chunk := by exact_mod_cast positive
      rw [Int.ediv_eq_iff_of_pos positive']
      simp [positive, positive.ne']
  simp only [flash.visible, Sees, decide_eq_true_eq, ← chunk]
  refine and_congr ?_ (and_congr ?_ Iff.rfl) <;> omega

/-! ### Forward -/

section Forward

variable {Hk G D Dv Lq Lc Ln Ro R2 Nsplit : ℕ}

/-- The splits' outputs and log-sum-exps of a problem whose keys are already appended. -/
def splitAttention {Lk : ℕ} (attn : flash.Attn 𝕜 Hk G D Dv Lq Lk)
    (keySplit : Tensor ℕ [Hk * G, Lq, Lk]) : flash.FwdOut 𝕜 Hk G D Dv Lq Lk Nsplit :=
  let inSplit (s : Fin Nsplit) : Tensor Bool [Hk * G, Lq, Lk] := fun h i j => keySplit h i j = (s : ℕ)
  let S (s : Fin Nsplit) : Tensor (WithBot 𝕜) [Hk * G, Lq, Lk] :=
    Tensor.masked_fill (flash.scores attn) (~(flash.visible attn ⊓ inSplit s)) (⊥ : WithBot 𝕜)
  { oaccum := fun s => Tensor.matmul (Tensor.softmax (S s)) (Tensor.repeat_interleave attn.v G)
    written := fun s h i => Nsplit ≤ 1 ∨ ∃ j, S s h i j ≠ ⊥
    softmax_lseaccum := fun s => Tensor.logsumexp (S s)
    k := attn.k
    v := attn.v }

theorem forward_eq (params : flash.FwdIn 𝕜 Hk G D Dv Lq Lc Ln Ro R2 Nsplit) :
    flash.forward params = splitAttention (appended params) params.keySplit := by
  obtain ⟨⟨q, k, v, qv, scale, cap, left, right, chunk⟩, knew, vnew, rotary, keySplit⟩ := params
  cases rotary with
  | none =>
    change splitAttention ⟨fun h i => if decide (0 ≤ left ∨ 0 ≤ right ∨ 0 < chunk) then q h i else q h i,
      fun g => Fin.append (k g) (knew g), fun g => Fin.append (v g) (vnew g), qv, scale, cap, left, right,
      chunk⟩ keySplit = _
    simp only [ite_self]
    rfl
  | some table =>
    change splitAttention ⟨fun h i => if decide (0 ≤ left ∨ 0 ≤ right ∨ 0 < chunk) then
        table.rotate (table.pos + i) (q h i) else table.rotate table.pos (q h i),
      fun g => Fin.append (k g) (fun r => table.rotate (table.pos + r) (knew g r)),
      fun g => Fin.append (v g) (vnew g), qv, scale, cap, left, right, chunk⟩ keySplit = _
    have queries : (fun (h : Fin (Hk * G)) (i : Fin Lq) => if decide (0 ≤ left ∨ 0 ≤ right ∨ 0 < chunk) then
        table.rotate (table.pos + i) (q h i) else table.rotate table.pos (q h i)) =
        fun (h : Fin (Hk * G)) (i : Fin Lq) => rotated (some table) (if 0 ≤ left ∨ 0 ≤ right ∨ 0 < chunk then (i : ℕ) else 0) (q h i) := by
      funext h i
      by_cases moving : 0 ≤ left ∨ 0 ≤ right ∨ 0 < chunk <;> simp [moving, rotated]
    rw [queries]
    rfl

theorem split_row (attn : flash.Attn 𝕜 Hk G D Dv Lq (Lc + Ln))
    (keySplit : Tensor ℕ [Hk * G, Lq, Lc + Ln]) (s : Fin Nsplit) (h : Fin (Hk * G)) (i : Fin Lq) :
    MaskedRowOver ((Tensor.masked_fill (flash.scores attn)
        (~(flash.visible attn ⊓ fun h i j => decide (keySplit h i j = (s : ℕ)))) (⊥ : WithBot 𝕜) :
          Tensor (WithBot 𝕜) [Hk * G, Lq, Lc + Ln]) h) i
      (fun j => Sees attn i j ∧ keySplit h i j = s) (score attn h i) := by
  intro j
  change (_ → (if !(flash.visible attn h i j && decide (keySplit h i j = (s : ℕ))) then
      (⊥ : WithBot 𝕜) else ((flash.scores attn h i j : 𝕜) : WithBot 𝕜)) = _) ∧
    (_ → (if !(flash.visible attn h i j && decide (keySplit h i j = (s : ℕ))) then
      (⊥ : WithBot 𝕜) else ((flash.scores attn h i j : 𝕜) : WithBot 𝕜)) = _)
  beta_reduce
  rw [← visible_expected _ _ _ _ _ _ attn h i j, scores_expected]
  constructor
  · rintro ⟨sees, inside⟩
    simp [sees, inside]
  · intro hidden
    by_cases sees : flash.visible attn h i j = true
    · simp [sees, show ¬ keySplit h i j = (s : ℕ) from fun inside => hidden ⟨sees, inside⟩]
    · simp [sees]

end Forward

theorem forward_expected : ForwardExpected := by
  intro 𝕜 _ _ _ Hk G D Dv Lq Lc Ln Ro R2 Nsplit params
  simp only [forward_eq]
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun s h i => ⟨fun e => ?_, ?_, ?_⟩⟩
  · exact Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => congrArg (· * (appended params).v (kvHead h) j e)
      ((split_row (appended params) params.keySplit s h i).softmax_eq j)
  · exact (split_row (appended params) params.keySplit s h i).logsumexp_eq
  · exact decide_eq_true_iff.trans
      (or_congr Iff.rfl (split_row (appended params) params.keySplit s h i).nonempty_iff)

/-- The splits' outputs of `forwardScale`, for a problem whose keys are already appended. -/
def splitMagnitude {Hk G D Dv Lq Lk Nsplit : ℕ} (attn : flash.Attn 𝕜 Hk G D Dv Lq Lk)
    (keySplit : Tensor ℕ [Hk * G, Lq, Lk]) : Tensor 𝕜 [Nsplit, Hk * G, Lq, Dv] := fun s =>
  let inSplit : Tensor Bool [Hk * G, Lq, Lk] := fun h i j => keySplit h i j = (s : ℕ)
  let S : Tensor (WithBot 𝕜) [Hk * G, Lq, Lk] :=
    Tensor.masked_fill (flash.scores attn) (~(flash.visible attn ⊓ inSplit)) (⊥ : WithBot 𝕜)
  Tensor.matmul (Tensor.softmax S) (abs (Tensor.repeat_interleave attn.v G))

theorem forwardScale_eq {Hk G D Dv Lq Lc Ln Ro R2 Nsplit : ℕ}
    (params : flash.FwdIn 𝕜 Hk G D Dv Lq Lc Ln Ro R2 Nsplit) :
    flash.forwardScale params = splitMagnitude (appended params) params.keySplit := by
  obtain ⟨⟨q, k, v, qv, scale, cap, left, right, chunk⟩, knew, vnew, rotary, keySplit⟩ := params
  cases rotary with
  | none =>
    change splitMagnitude ⟨fun h i => if decide (0 ≤ left ∨ 0 ≤ right ∨ 0 < chunk) then q h i else q h i,
      fun g => Fin.append (k g) (knew g), fun g => Fin.append (v g) (vnew g), qv, scale, cap, left, right,
      chunk⟩ keySplit = _
    simp only [ite_self]
    rfl
  | some table =>
    change splitMagnitude ⟨fun h i => if decide (0 ≤ left ∨ 0 ≤ right ∨ 0 < chunk) then
        table.rotate (table.pos + i) (q h i) else table.rotate table.pos (q h i),
      fun g => Fin.append (k g) (fun r => table.rotate (table.pos + r) (knew g r)),
      fun g => Fin.append (v g) (vnew g), qv, scale, cap, left, right, chunk⟩ keySplit = _
    have queries : (fun (h : Fin (Hk * G)) (i : Fin Lq) => if decide (0 ≤ left ∨ 0 ≤ right ∨ 0 < chunk) then
        table.rotate (table.pos + i) (q h i) else table.rotate table.pos (q h i)) =
        fun (h : Fin (Hk * G)) (i : Fin Lq) => rotated (some table) (if 0 ≤ left ∨ 0 ≤ right ∨ 0 < chunk then (i : ℕ) else 0) (q h i) := by
      funext h i
      by_cases moving : 0 ≤ left ∨ 0 ≤ right ∨ 0 < chunk <;> simp [moving, rotated]
    rw [queries]
    rfl

theorem forward_magnitude_expected : ForwardMagnitudeExpected := by
  intro 𝕜 _ _ _ Hk G D Dv Lq Lc Ln Ro R2 Nsplit params s h i e
  rw [forwardScale_eq]
  exact Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ =>
    congrArg (· * |(appended params).v (kvHead h) j e|)
      ((split_row (appended params) params.keySplit s h i).softmax_eq j)

omit [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] in
theorem forwardProblem_eq {B Hk G D Dv Ro R2 : ℕ} {seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ}
    (batch : flash.BatchFwdIn 𝕜 B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits)
    (state : flash.FwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k seqlen_knew numSplits) (b : Fin B) :
    batch.problem state b = forwardProblem batch state b := by
  obtain ⟨q, qv, scale, cap, left, right, chunk, knew, vnew, rotary, keySplit⟩ := batch
  cases qv <;> cases rotary <;> rfl

theorem batch_forward_expected : BatchForwardExpected := by
  intro 𝕜 _ _ _ B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits batch state b
  have same := congrArg flash.forward (forwardProblem_eq batch state b)
  obtain ⟨keys, values, splits⟩ := forward_expected _ _ _ _ _ _ _ _ _ _ (forwardProblem batch state b)
  refine ⟨fun j g d => (congrArg (·.k g j d) same).trans (keys g j d),
    fun j g e => (congrArg (·.v g j e) same).trans (values g j e), fun s h i => ⟨fun e => ?_, ?_⟩⟩
  · obtain ⟨output, -, written⟩ := splits s h i
    change (if (flash.forward (batch.problem state b)).written s h i = true then
      (flash.forward (batch.problem state b)).oaccum s h i e else state.oaccum b s h i e) = _
    rw [same, output e]
    by_cases writes : (flash.forward (forwardProblem batch state b)).written s h i = true
    · rw [ite_eq_left writes, ite_eq_left (written.mp writes)]
    · rw [ite_eq_right writes, ite_eq_right (mt written.mpr writes)]
  · exact (congrArg (·.softmax_lseaccum s h i) same).trans (splits s h i).2.1

theorem batch_forward_magnitude_expected : BatchForwardMagnitudeExpected := by
  intro 𝕜 _ _ _ B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits batch state
  refine ⟨fun b s h i e => ?_, rfl, rfl, rfl⟩
  rw [← forwardProblem_eq]
  exact forward_magnitude_expected _ _ _ _ _ _ _ _ _ _ (batch.problem state b) s h i e

theorem forward_valid_expected : ForwardValidExpected := by
  intro 𝕜 _ _ _ Hk G D Dv Lq Lc Ln Ro R2 Nsplit params
  simp only [flash.FwdIn.Valid, Option.mem_def]
  refine forall_congr' fun table => imp_congr_right fun _ => ?_
  omega

theorem rotary_fields_expected : RotaryFieldsExpected := by
  intro 𝕜 _ _ _ B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits batch
  constructor
  · intro absent
    simp [flash.BatchFwdIn.rotary_cos, flash.BatchFwdIn.rotary_sin,
      flash.BatchFwdIn.rotary_interleaved, flash.BatchFwdIn.rotary_pos, absent]
  · intro table present
    simp [flash.BatchFwdIn.rotary_cos, flash.BatchFwdIn.rotary_sin,
      flash.BatchFwdIn.rotary_interleaved, flash.BatchFwdIn.rotary_pos, present]

/-! ### Backward -/

section Backward

variable {Hk G D Dv Lq Lk : ℕ} (params : flash.BwdIn 𝕜 Hk G D Dv Lq Lk)

/-- `P` and `dS` of `grads`. -/
def gradsP : Tensor 𝕜 [Hk * G, Lq, Lk] :=
  Tensor.masked_fill (exp (flash.scores params.toAttn -
    Tensor.bcast (params.softmax_lse_log2 * (log 2 : 𝕜)))) (~flash.visible params.toAttn) 0

def gradsDS : Tensor 𝕜 [Hk * G, Lq, Lk] :=
  gradsP params * (params.dout @ (Tensor.repeat_interleave params.v G)ᵀ -
    Tensor.bcast params.dsoftmax_sum) * flash.dscores params.toAttn params.softmax_scale

theorem gradsP_eq (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin Lk) :
    gradsP params h i j = probability params h i j := by
  have value : gradsP params h i j = if !flash.visible params.toAttn h i j then 0 else
      exp (flash.scores params.toAttn h i j - params.softmax_lse_log2 h i * log 2) := rfl
  rw [value, scores_expected, probability]
  by_cases sees : Sees params.toAttn i j
  · simp [(visible_expected _ _ _ _ _ _ _ h i j).mpr sees, sees]
  · have hidden : flash.visible params.toAttn h i j = false :=
      Bool.eq_false_iff.mpr fun visible => sees ((visible_expected _ _ _ _ _ _ _ h i j).mp visible)
    simp [hidden, sees]

theorem gradsDS_eq (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin Lk) :
    gradsDS params h i j = productGradient params h i j := by
  have value : gradsDS params h i j = gradsP params h i j *
      (∑ e, params.dout h i e * params.v (kvHead h) j e - params.dsoftmax_sum h i) *
      flash.dscores params.toAttn params.softmax_scale h i j := rfl
  rw [value, gradsP_eq, dscores_value_expected _ _ _ _ _ _, productGradient]

/-- `dS` of `gradsScale`. -/
def gradsMagnitude : Tensor 𝕜 [Hk * G, Lq, Lk] :=
  gradsP params * (|params.dout| @ |Tensor.repeat_interleave params.v G|ᵀ +
    Tensor.bcast |params.dsoftmax_sum|) * |flash.dscores params.toAttn params.softmax_scale|

theorem gradsMagnitude_eq (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin Lk) :
    gradsMagnitude params h i j = productMagnitude params h i j := by
  have value : gradsMagnitude params h i j = gradsP params h i j *
      (∑ e, |params.dout h i e| * |params.v (kvHead h) j e| + |params.dsoftmax_sum h i|) *
      |flash.dscores params.toAttn params.softmax_scale h i j| := rfl
  rw [value, gradsP_eq, dscores_value_expected _ _ _ _ _ _, productMagnitude]

end Backward

theorem grads_magnitude_expected : GradsMagnitudeExpected := by
  intro 𝕜 _ _ _ Hk G D Dv Lq Lk params
  refine ⟨fun h i d => ?_, fun g j d => ?_, fun g j e => ?_⟩
  · have value : (flash.gradsScale params).dq h i d =
        (∑ j, gradsMagnitude params h i j * |params.k (kvHead h) j d|) / |params.softmax_scale| := rfl
    simp only [value, gradsMagnitude_eq, dqMagnitude]
  · have value : (flash.gradsScale params).dk g j d =
        (∑ r : Fin G, fun j d => ∑ i, gradsMagnitude params (Tensor.flatIdx g r) i j *
          |params.q (Tensor.flatIdx g r) i d| : Tensor 𝕜 [Lk, D]) j d := rfl
    rw [value, Finset.sum_apply, Finset.sum_apply]
    simp only [gradsMagnitude_eq]
    exact sum_heads g fun h => ∑ i, productMagnitude params h i j * |params.q h i d|
  · have value : (flash.gradsScale params).dv g j e =
        (∑ r : Fin G, fun j e => ∑ i, gradsP params (Tensor.flatIdx g r) i j *
          |params.dout (Tensor.flatIdx g r) i e| : Tensor 𝕜 [Lk, Dv]) j e := rfl
    rw [value, Finset.sum_apply, Finset.sum_apply]
    simp only [gradsP_eq]
    exact sum_heads g fun h => ∑ i, probability params h i j * |params.dout h i e|

theorem grads_expected : GradsExpected := by
  intro 𝕜 _ _ _ Hk G D Dv Lq Lk params
  refine ⟨fun h i d => ?_, fun g j d => ?_, fun g j e => ?_⟩
  · have value : (flash.grads params).dq h i d =
        (∑ j, gradsDS params h i j * params.k (kvHead h) j d) / params.softmax_scale := rfl
    simp only [value, gradsDS_eq]
  · have value : (flash.grads params).dk g j d =
        (∑ r : Fin G, fun j d => ∑ i, gradsDS params (Tensor.flatIdx g r) i j *
          params.q (Tensor.flatIdx g r) i d : Tensor 𝕜 [Lk, D]) j d := rfl
    rw [value, Finset.sum_apply, Finset.sum_apply]
    simp only [gradsDS_eq]
    exact sum_heads g fun h => ∑ i, productGradient params h i j * params.q h i d
  · have value : (flash.grads params).dv g j e =
        (∑ r : Fin G, fun j e => ∑ i, gradsP params (Tensor.flatIdx g r) i j *
          params.dout (Tensor.flatIdx g r) i e : Tensor 𝕜 [Lk, Dv]) j e := rfl
    rw [value, Finset.sum_apply, Finset.sum_apply]
    simp only [gradsP_eq]
    exact sum_heads g fun h => ∑ i, probability params h i j * params.dout h i e

theorem backward_expected : BackwardExpected := by
  intro 𝕜 _ _ _ B Hk G D Dv seqlen_q seqlen_k state batch
  have grads (b : Fin B) := grads_expected _ _ _ _ _ _ (backwardProblem batch b)
  have dq_eq (b h i d) := (grads b).1 h i d
  have dk_eq (b g j d) := (grads b).2.1 g j d
  have dv_eq (b g j e) := (grads b).2.2 g j e
  refine ⟨fun b h i d => congrArg (state.dq_accum b h i d + ·) (dq_eq b h i d), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro absent; simp [flash.backward, absent]
  · intro absent; simp [flash.backward, absent]
  · intro absent; simp [flash.backward, absent]
  · intro absent; simp [flash.backward, absent]
  · intro old present
    refine ⟨_, by simp only [flash.backward, present, Option.map_some]; rfl, fun b g j d => ?_⟩
    exact congrArg (old b g j d + ·) (dk_eq b g j d)
  · intro old present
    refine ⟨_, by simp only [flash.backward, present, Option.map_some]; rfl, fun b g j e => ?_⟩
    exact congrArg (old b g j e + ·) (dv_eq b g j e)
  · intro old present
    exact ⟨_, by simp only [flash.backward, present, Option.map_some]; rfl,
      fun b j g d => dk_eq b g j d⟩
  · intro old present
    exact ⟨_, by simp only [flash.backward, present, Option.map_some]; rfl,
      fun b j g e => dv_eq b g j e⟩

theorem backward_magnitude_expected : BackwardMagnitudeExpected := by
  intro 𝕜 _ _ _ B Hk G D Dv seqlen_q seqlen_k state batch b
  obtain ⟨dq, dk, dv⟩ := grads_magnitude_expected _ _ _ _ _ _ (backwardProblem batch b)
  obtain ⟨dq_accum, dk_accum, dv_accum, dk_out, dv_out⟩ := state
  refine ⟨fun h i d => congrArg (|dq_accum b h i d| + ·) (dq h i d), fun g j d => ?_, fun g j e => ?_,
    fun j g d => ?_, fun j g e => ?_⟩
  · cases dk_accum with
    | none => rfl
    | some held => exact congrArg (fun x => some (|held b g j d| + x)) (dk g j d)
  · cases dv_accum with
    | none => rfl
    | some held => exact congrArg (fun x => some (|held b g j e| + x)) (dv g j e)
  · cases dk_out with
    | none => rfl
    | some held => exact congrArg some (dk g j d)
  · cases dv_out with
    | none => rfl
    | some held => exact congrArg some (dv g j e)

theorem backward_valid_expected : BackwardValidExpected := by
  intro 𝕜 _ _ _ B Hk G D Dv seqlen_q seqlen_k state batch
  change flash.BwdState.Valid state batch ↔ _
  have iff_decide (given : Bool) (p : Prop) [Decidable p] : given = decide p ↔ (given = true ↔ p) := by
    cases given <;> by_cases holds : p <;> simp [holds]
  rw [flash.BwdState.Valid, iff_decide, iff_decide, iff_decide, iff_decide, not_lt]

end AMDGPU.Shared.Flash3
