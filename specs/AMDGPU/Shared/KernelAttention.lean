import AMDGPU.Shared.KernelAttentionSpec
import AMDGPU.Lowering.Shared.Ops
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section

namespace AMDGPU.Shared

open Spec

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have quotient := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have value : (1 - Real.tanh x ^ 2) =
      (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos x).ne']
  rw [value]
  exact quotient.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => Real.tanh_eq_sinh_div_cosh y)

section MaskedRow

variable {b n : ℕ} (x : Tensor (WithBot ℝ) [b, n]) (i : Fin b) (sees : Fin n → Prop)
  (score : Fin n → ℝ)

/-- A row of `x` holds `score` where `sees` holds and `-∞` elsewhere. -/
def MaskedRow : Prop :=
  ∀ j, (sees j → x i j = (score j : WithBot ℝ)) ∧ (¬ sees j → x i j = ⊥)

variable {x i sees score}

theorem MaskedRow.mass (row : MaskedRow x i sees score) (j : Fin n) :
    (if x i j = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (x i j))) = visibleMass sees score j := by
  unfold visibleMass
  by_cases seen : sees j
  · simp [(row j).1 seen, seen]
  · simp [(row j).2 seen, seen]

theorem MaskedRow.softmax_eq (row : MaskedRow x i sees score) (j : Fin n) :
    Tensor.softmax x i j = attentionWeight sees score j := by
  rw [(softmax_masked_expected b n x i j).1, attentionWeight]
  simp only [row.mass]

theorem MaskedRow.logsumexp_eq (row : MaskedRow x i sees score) :
    (Tensor.logsumexp x : Tensor (WithBot ℝ) [b]) i = attentionLogSum sees score := by
  obtain ⟨-, bottom, value⟩ := logsumexp_expected b n (fun _ _ => 0) x i
  unfold attentionLogSum
  by_cases some_seen : ∃ j, sees j
  · obtain ⟨j, seen⟩ := some_seen
    rw [ite_eq_left ⟨j, seen⟩, value ⟨j, by simp [(row j).1 seen]⟩]
    simp only [row.mass]
  · rw [ite_eq_right some_seen]
    exact bottom fun j => (row j).2 fun seen => some_seen ⟨j, seen⟩

theorem MaskedRow.logsumexp_top (row : MaskedRow x i sees score) {keys : Finset (Fin n)}
    (same : keys.Nonempty ↔ ∃ j, sees j) :
    (if keys.Nonempty then
      ((WithBot.unbotD 0 ((Tensor.logsumexp x : Tensor (WithBot ℝ) [b]) i) : ℝ) : WithTop ℝ)
    else ⊤) = attentionLogSumTop sees score := by
  rw [row.logsumexp_eq, attentionLogSum, attentionLogSumTop]
  by_cases some_seen : ∃ j, sees j
  · rw [ite_eq_left (same.mpr some_seen), ite_eq_left some_seen, ite_eq_left some_seen, WithBot.unbotD_coe]
  · rw [ite_eq_right (mt same.mp some_seen), ite_eq_right some_seen]

theorem MaskedRow.nonempty_iff (row : MaskedRow x i sees score) :
    (∃ j, x i j ≠ ⊥) ↔ ∃ j, sees j := by
  refine exists_congr fun j => ?_
  by_cases seen : sees j
  · simp [(row j).1 seen, seen]
  · simp [(row j).2 seen, seen]

end MaskedRow

section MaskedRowOver

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] {b n : ℕ} (x : Tensor (WithBot 𝕜) [b, n])
  (i : Fin b) (sees : Fin n → Prop) (score : Fin n → 𝕜)

/-- `MaskedRow` over any field. -/
def MaskedRowOver : Prop :=
  ∀ j, (sees j → x i j = (score j : WithBot 𝕜)) ∧ (¬ sees j → x i j = ⊥)

variable {x i sees score}

theorem MaskedRowOver.mass (row : MaskedRowOver x i sees score) (j : Fin n) :
    (if x i j = ⊥ then 0 else exp (WithBot.unbotD 0 (x i j))) = massOver sees score j := by
  unfold massOver
  by_cases seen : sees j
  · simp [(row j).1 seen, seen]
  · simp [(row j).2 seen, seen]

theorem MaskedRowOver.softmax_eq (row : MaskedRowOver x i sees score) (j : Fin n) :
    Tensor.softmax x i j = weightOver sees score j := by
  have value : Tensor.softmax x i j = (if x i j = ⊥ then 0 else exp (WithBot.unbotD 0 (x i j))) /
      ∑ k, if x i k = ⊥ then 0 else exp (WithBot.unbotD 0 (x i k)) := by
    simp only [Tensor.softmax, Tensor.sum, Tensor.memo, Tensor.memoBox, Tensor.Rows.mapRows, Tensor.Rows.mapRowsWith,
      Tensor.Rows.reduceRows, Tensor.Logit.toBot, id]
    congr!
  rw [value, weightOver]
  simp only [row.mass]

omit [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] in
theorem MaskedRowOver.nonempty_iff (row : MaskedRowOver x i sees score) :
    (∃ j, x i j ≠ ⊥) ↔ ∃ j, sees j := by
  refine exists_congr fun j => ?_
  by_cases seen : sees j
  · simp [(row j).1 seen, seen]
  · simp [(row j).2 seen, seen]

theorem MaskedRowOver.logsumexp_eq (row : MaskedRowOver x i sees score) :
    (Tensor.logsumexp x : Tensor (WithBot 𝕜) [b]) i = logSumOver sees score := by
  unfold logSumOver
  change (if _ then _ else ⊥) = _
  by_cases some_seen : ∃ j, sees j
  · obtain ⟨j, present⟩ := row.nonempty_iff.mpr some_seen
    rw [ite_eq_left ⟨j, by simpa [GetElem.getElem] using present⟩, ite_eq_left some_seen]
    congr 2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← row.mass k]
    by_cases bottom : x i k = ⊥
    · simp [GetElem.getElem, bottom]
    · simp only [GetElem.getElem, ne_eq, bottom, not_false_eq_true, ite_true, ite_false]
  · rw [ite_eq_right some_seen]
    apply ite_eq_right
    have hidden (j) : x i j = ⊥ := (row j).2 fun seen => some_seen ⟨j, seen⟩
    simp [GetElem.getElem, hidden]

end MaskedRowOver

/-- A row of log-sum-exps masks its entries at `-∞`. -/
theorem maskedRow_of_logSums {b n : ℕ} (x : Tensor (WithBot ℝ) [b, n]) (i : Fin b) :
    MaskedRow x i (fun j => x i j ≠ ⊥) (fun j => WithBot.unbotD 0 (x i j)) := by
  intro j
  refine ⟨fun present => ?_, fun absent => not_not.mp absent⟩
  obtain ⟨value, finite⟩ := WithBot.ne_bot_iff_exists.mp present
  simp [← finite]

/-- The query heads that read one key-value head, in either numbering. -/
theorem sum_heads {𝕜 : Type} [AddCommMonoid 𝕜] {Hk G : ℕ} (g : Fin Hk) (f : Fin (Hk * G) → 𝕜) :
    ∑ r : Fin G, f (Tensor.flatIdx g r) = ∑ h with kvHead h = g, f h := by
  have flat (r : Fin G) : (Tensor.flatIdx g r).val = g * G + r := rfl
  refine Finset.sum_bij (fun r _ => Tensor.flatIdx g r) (fun r _ => ?_) (fun r _ r' _ same => ?_)
    (fun h member => ?_) fun _ _ => rfl
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
    change (g * G + r : ℕ) / G = g
    rw [Nat.mul_comm, Nat.mul_add_div r.pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  · have values := congrArg Fin.val same
    rw [flat, flat] at values
    exact Fin.ext (Nat.add_left_cancel values)
  · have reads : (h : ℕ) / G = g := congrArg Fin.val (Finset.mem_filter.mp member).2
    have positive : 0 < G := Nat.pos_of_ne_zero fun zero => by
      subst zero
      exact absurd h.isLt (by simp)
    refine ⟨⟨h % G, Nat.mod_lt _ positive⟩, Finset.mem_univ _, Fin.ext ?_⟩
    rw [flat, ← reads, Nat.mul_comm]
    exact Nat.div_add_mod _ _

/-- An optional tensor's entries are the entries of the tensor, where it is given. -/
theorem optional_entries {m n : ℕ} (tensor : Option (Tensor ℝ [m, n])) (i : Fin m) (j : Fin n) :
    tensor.entries i j = tensor.map fun given => given i j := by
  cases tensor <;> rfl

theorem optional_entries₃ {α : Type} {l m n : ℕ} (tensor : Option (Tensor α [l, m, n])) (i : Fin l)
    (j : Fin m) (k : Fin n) : tensor.entries i j k = tensor.map fun given => given i j k := by
  cases tensor <;> rfl

/-- One field of an optional record, entry by entry. -/
theorem field_entries {α : Type} {m n : ℕ} (given : Option α) (field : α → Tensor ℝ [m, n])
    (i : Fin m) (j : Fin n) :
    (given.map field).entries i j = given.map fun record => field record i j := by
  cases given <;> rfl

theorem field_entries₁ {α : Type} {n : ℕ} (given : Option α) (field : α → Tensor ℕ [n]) (i : Fin n) :
    (given.map field).entries i = given.map fun record => field record i := by
  cases given <;> rfl

end AMDGPU.Shared
