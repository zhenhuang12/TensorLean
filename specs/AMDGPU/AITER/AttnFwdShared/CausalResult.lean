import AMDGPU.AITER.AttnFwdShared.Causal
import AMDGPU.AITER.AttnFwdShared.Assembly

/-!
Kernel objects with a causal mask where every query sees a key. The contract holds if the stored numbers are those of
the specification over the keys that each query sees.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwdShared

open Symbolic Lowering AMDGPU.AITER.AttnFwd Run Spec Spec.Numerics AMDGPU.Shared AMDGPU.Shared.Flash2

set_option maxRecDepth 100000

theorem causalKeys_inside {queries keys row key : ℕ} (seen : causalKeys queries keys row key = true) : key < keys := by
  unfold causalKeys at seen
  exact Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp seen).1

/-- Each query sees a key if the last tile of keys is not shorter than that of the queries. -/
theorem causalKeys_some {queries keys : ℕ} (few : queries ≤ keys) (some_ : 0 < keys) (row : Fin queries) :
    ∃ key : Fin keys, causalKeys queries keys row key = true :=
  ⟨⟨0, some_⟩, by
    unfold causalKeys
    exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr some_, Nat.ble_eq.mpr (by simp only; omega)⟩⟩

section

variable {share : Sharing} {queries keys B : ℕ} {divide : Bool} {L : Dispatch} {before : Memory}
  {sees : ℕ → ℕ → Bool} {input : Input share queries keys B}
  (launch : Launched L before queries keys B (Causal.opened input))
  (mask : ∀ (b : Fin B) (i : Fin queries) (j : Fin keys), Sees (input.problem b) i j ↔ sees i j = true)

include launch mask

theorem masked_mass (b : Fin B) (i : Fin queries) (j : Fin keys) (h : Fin 2) :
    visibleMass (Sees (input.problem b) i) (score (input.problem b) (share.query h) i) j = rowMass sees input b i h j := by
  have same : score (input.problem b) (share.query h) i j = rowScore input b i h j := score_eq launch b i j h
  by_cases seen : sees i j = true
  · rw [visibleMass, rowMass, same, ite_eq_left ((mask b i j).mpr seen), ite_eq_left seen]
  · rw [visibleMass, rowMass, ite_eq_right fun visible => seen ((mask b i j).mp visible), ite_eq_right seen]

theorem masked_weight (b : Fin B) (i : Fin queries) (j : Fin keys) (h : Fin 2) :
    attentionWeight (Sees (input.problem b) i) (score (input.problem b) (share.query h) i) j =
      rowMass sees input b i h j / rowSum sees input b i h := by
  rw [attentionWeight, masked_mass launch mask]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => masked_mass launch mask b i k h)

theorem masked_output (b : Fin B) (i : Fin queries) (h : Fin 2) (d : Fin 128) :
    ((Causal.spec (𝕜 := ℝ) B share.keyHeads share.group 128 queries keys).f_math () input).o b i (share.query h) d =
      rowOutput sees input b i h d := by
  refine ((forward_expected B share.keyHeads share.group 128 (fun _ => queries) (fun _ => keys) input b i (share.query h)).1 d).trans ?_
  rw [rowOutput]
  exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (masked_weight launch mask b i j h)

theorem masked_logSum (b : Fin B) (i : Fin queries) (h : Fin 2) (some_ : ∃ key : Fin keys, sees i key = true) :
    ((Causal.spec (𝕜 := ℝ) B share.keyHeads share.group 128 queries keys).f_math () input).softmax_lse b (share.query h) i =
      ((Real.log (rowSum sees input b i h) : ℝ) : WithTop ℝ) := by
  refine (forward_expected B share.keyHeads share.group 128 (fun _ => queries) (fun _ => keys) input b i (share.query h)).2.trans ?_
  obtain ⟨key, seen⟩ := some_
  rw [attentionLogSumTop, ite_eq_left ⟨key, (mask b i key).mpr seen⟩]
  exact congrArg (fun x : ℝ => ((Real.log x : ℝ) : WithTop ℝ))
    (Finset.sum_congr rfl fun k _ => masked_mass launch mask b i k h)

theorem masked_magnitude (b : Fin B) (i : Fin queries) (h : Fin 2) (d : Fin 128) :
    input.scale b i (share.query h) d = rowMagnitude sees input b i h d := by
  refine (outputMagnitude_eq _ _ (Sees (input.problem b) i) (share.query h) i d
    (visible_expected _ _ _ _ _ (input.problem b) (share.query h) i)).trans ?_
  rw [outputMagnitude, rowMagnitude]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [masked_weight launch mask]
  rfl

theorem masked_exits {after : Memory} (some_ : ∀ row : Fin queries, ∃ key : Fin keys, sees row key = true)
    (o : ∀ x : Place 2 queries B, Near .bf16 2 after (oCell L x) (rowOutput sees input x.1 x.2.1 x.2.2.1 x.2.2.2)
      (5 / 100 * |rowMagnitude sees input x.1 x.2.1 x.2.2.1 x.2.2.2| + 1 / 100000))
    (l : ∀ x : Row queries B, Near .fp32 4 after (lCell L x) (Real.log (rowSum sees input x.1 x.2.2 x.2.1))
      (2 / 100 + 13 / 10000000 * |Real.log (rowSum sees input x.1 x.2.2 x.2.1)|)) :
    ExitHolds ℝ (Causal.spec (𝕜 := ℝ) B share.keyHeads share.group 128 queries keys)
      (.ofVars (Causal.vars (dense share queries keys divide))) L () input after := by
  have same (e : Layout.Expr) (spared : Causal.spares e = true) :
      eval (𝕜 := ℝ) (.ofVars (Causal.vars (dense share queries keys divide))) L after e =
        eval (𝕜 := ℝ) (bindingOf (dense share queries keys divide)) L after e := Causal.eval_same (Causal.agree _) e spared
  intro view member
  rcases List.mem_cons.mp (List.mem_filter.mp member).1 with rfl | second
  · refine scaled_holds (tol := 5 / 100) (floor := 1 / 100000) ?_
    rintro ⟨b, i, h', d, ⟨⟩⟩
    obtain ⟨h, rfl⟩ : ∃ h, h' = share.query h := ⟨Fin.cast share.heads h', rfl⟩
    obtain ⟨x, stored, close⟩ := read_near floatWidth_bf16 (o (b, i, h, d))
    refine ⟨x, _, _, ?_, srcValue_real _, srcValue_real _, ?_⟩
    · exact (congrArg (deref after) ((same _ rfl).trans (eval_place (build := dense share queries keys divide) (memory := after)
        (tensor := "Out") (z := "stride_oz") (h := "stride_oh") (m := "stride_om") (d := "stride_on") rfl rfl rfl rfl rfl _ _ _ _))).trans stored
    · have value := masked_output launch mask b i h d
      have size := masked_magnitude launch mask b i h d
      refine (Eq.le ?_).trans (close.trans (Eq.le ?_))
      · exact congrArg (fun y => |x - y|) value
      · rw [← size]
        push_cast
        rfl
  · obtain rfl := List.mem_singleton.mp second
    refine allclose_holds (atol := 2 / 100) (rtol := 13 / 10000000) ?_
    rintro ⟨b, h', i, ⟨⟩⟩
    obtain ⟨h, rfl⟩ : ∃ h, h' = share.query h := ⟨Fin.cast share.heads h', rfl⟩
    obtain ⟨x, stored, close⟩ := read_near floatWidth_fp32 (l (b, h, i))
    refine ⟨x, Real.log (rowSum sees input b i h), ?_, ?_, ?_⟩
    · exact (congrArg (deref after) ((same _ rfl).trans (eval_lse (build := dense share queries keys divide) (memory := after) _ _ _))).trans stored
    · exact (srcValue_upperExtendedReal _).trans
        (congrArg (fun y : WithTop ℝ => some (SrcValue.real (WithBot.some y))) (masked_logSum launch mask b i h (some_ i)))
    · refine close.trans (Eq.le ?_)
      push_cast
      rfl

end

section

variable {object : Object} (facts : object.Facts) (lds : object.LdsHolds)

include facts lds

/-- A causal object meets its contract if each query sees a key and the stored numbers are right. What `sees` says of the
rows behind the last query is free. -/
theorem Object.causal_verified {sees : ℕ → ℕ → Bool} (privateBytes : ℕ) (someQueries : 0 < object.queries)
    (fewQueries : object.queries ≤ object.keys) (fewKeys : object.keys ≤ 1024)
    (same : ∀ row < object.queries, ∀ key < object.keys, sees row key = causalKeys object.queries object.keys row key)
    (rows : object.RowsHold sees) :
    (object.causalSpec privateBytes).Verified ℝ object.target (Decode.program object.entries) 0 where
  supported := Causal.supported_expected _ privateBytes
  satisfiable := ⟨_, _, causal_admitted privateBytes someQueries (fewQueries.trans fewKeys) (someQueries.trans_le fewQueries) fewKeys⟩
  correct firmware L before pre _ start starts := by
    have densePre := (Causal.dense_expected _ _ L before).1.mp pre
    have some_ (row : Fin object.queries) : ∃ key : Fin object.keys, sees row key = true := by
      obtain ⟨key, seen⟩ := causalKeys_some fewQueries (someQueries.trans_le fewQueries) row
      exact ⟨key, (same row row.isLt key key.isLt).trans seen⟩
    obtain ⟨after, bound, correct, frame, launch, ready, rfl⟩ := object.runs facts lds densePre start
      ((Build.private_expected Build.square privateBytes L before).2.2.2 _ _ _ _ starts)
    obtain ⟨length, outside, unspaced⟩ := facts.spaced
    refine Machine.meets_mono_expected _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => id) (fun _ _ _ => False.elim) (fun _ => id)
      (Machine.meets_correct_expected _ _ _ _ _ _ _ _ outside unspaced
        ⟨_, bound, (Causal.dense_expected _ privateBytes L before).2.1 ▸ correct, ?_,
          ((Causal.dense_expected _ _ L before).2.2 _).mpr frame⟩)
    intro sizes state input holds
    have dense := Causal.holds_dense _ holds
    have mask := (Causal.mask_expected _ _ L before sizes state input holds).2.2
    obtain ⟨B, Hk, G, D, Lq, Lk⟩ := sizes
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := sizes_of dense
    have here := launched dense
    have place := placement densePre dense
    obtain ⟨outputs, sums⟩ := cells_of_rows facts here place ready (rows here place ready) some_
    refine masked_exits here (fun b i j => (mask b i j).trans ?_) some_ outputs sums
    rw [same i i.isLt j j.isLt, causalKeys, Bool.and_eq_true_iff, Nat.ble_eq]
    have inside : (j : ℕ).blt object.keys = true := Nat.ble_eq.mpr j.isLt
    simp only [inside, true_and]
    omega

end

end AMDGPU.AITER.AttnFwdShared
