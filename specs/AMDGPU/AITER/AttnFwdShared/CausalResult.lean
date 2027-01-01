import AMDGPU.AITER.AttnFwdShared.Causal
import AMDGPU.AITER.AttnFwdShared.Assembly
import AMDGPU.AITER.AttnFwdRows

/-!
Kernel objects with a causal mask. The contract holds if every query sees a key and the stored numbers are those of the
specification over the keys that each query sees. If some queries see no key, the contract without their log-sum-exp
holds.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwdShared

open Symbolic Lowering AMDGPU.AITER.AttnFwd Run Spec Spec.Numerics AMDGPU.Shared AMDGPU.Shared.Flash2

set_option maxRecDepth 100000

theorem causalKeys_inside {queries keys row key : ℕ} (seen : causalKeys queries keys row key = true) : key < keys := by
  unfold causalKeys at seen
  exact Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp seen).1

/-- Entries are within their tolerance, or both are `+∞`. -/
theorem allclose_or_top {ι : Type} [Fintype ι] {stored exact scale : ι → Option (SrcValue ℝ)}
    {format : ι → Option FloatFormat} {atol rtol : ℚ} (nonneg : (0 : ℝ) ≤ atol)
    (each : ∀ i, (∃ x y : ℝ, stored i = some (.real (.ofReal x)) ∧ exact i = some (.real (.ofReal y)) ∧
        |x - y| ≤ atol + rtol * |y|) ∨
      stored i = some (.real (WithBot.some ⊤)) ∧ exact i = some (.real (WithBot.some ⊤))) :
    ToleranceHolds (some (.allclose atol rtol)) stored exact scale format := by
  constructor <;> intro i <;> rcases each i with ⟨x, y, h1, h2, close⟩ | ⟨h1, h2⟩
  · simp [h1, h2, SrcValue.toReal?, ExtReal.toReal?, ExtReal.ofReal]
  · simp [h1, h2, SrcValue.toReal?, ExtReal.toReal?, SrcValue.Same]
  · simpa [h1, h2, SrcValue.toReal?, ExtReal.toReal?, ExtReal.ofReal] using close
  · simpa [h1, h2, SrcValue.toReal?, ExtReal.toReal?] using nonneg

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

theorem masked_top (b : Fin B) (i : Fin queries) (h : Fin 2) (none : ¬∃ key : Fin keys, sees i key = true) :
    ((Causal.spec (𝕜 := ℝ) B share.keyHeads share.group 128 queries keys).f_math () input).softmax_lse b (share.query h) i = ⊤ :=
  causal_top input b (share.query h) i fun j visible => none ⟨j, (mask b i j).mp visible⟩

theorem masked_exits {after : Memory}
    (o : ∀ x : Place 2 queries B, Near .bf16 2 after (oCell L x) (rowOutput sees input x.1 x.2.1 x.2.2.1 x.2.2.2)
      (5 / 100 * |rowMagnitude sees input x.1 x.2.1 x.2.2.1 x.2.2.2| + 1 / 100000))
    (l : ∀ x : Row queries B, (∃ key : Fin keys, sees x.2.2 key = true) →
      Near .fp32 4 after (lCell L x) (Real.log (rowSum sees input x.1 x.2.2 x.2.1))
        (2 / 100 + 13 / 10000000 * |Real.log (rowSum sees input x.1 x.2.2 x.2.1)|))
    (top : ∀ x : Row queries B, (¬∃ key : Fin keys, sees x.2.2 key = true) →
      deref after (some (SrcValue.pointer (𝕜 := ℝ) (lCell L x) (.float .fp32))) = some (.real (WithBot.some ⊤))) :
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
    refine allclose_or_top (atol := 2 / 100) (rtol := 13 / 10000000) (by norm_num) ?_
    rintro ⟨b, h', i, ⟨⟩⟩
    obtain ⟨h, rfl⟩ : ∃ h, h' = share.query h := ⟨Fin.cast share.heads h', rfl⟩
    have place := congrArg (deref after) ((same _ rfl).trans (eval_lse (build := dense share queries keys divide) (memory := after) b.val h.val i.val))
    by_cases some_ : ∃ key : Fin keys, sees i key = true
    swap
    · exact .inr ⟨place.trans (top (b, h, i) some_), (srcValue_upperExtendedReal _).trans
        (congrArg (fun y : WithTop ℝ => some (SrcValue.real (WithBot.some y))) (masked_top launch mask b i h some_))⟩
    obtain ⟨x, stored, close⟩ := read_near floatWidth_fp32 (l (b, h, i) some_)
    refine .inl ⟨x, Real.log (rowSum sees input b i h), ?_, ?_, ?_⟩
    · exact place.trans stored
    · exact (srcValue_upperExtendedReal _).trans
        (congrArg (fun y : WithTop ℝ => some (SrcValue.real (WithBot.some y))) (masked_logSum launch mask b i h some_))
    · refine close.trans (Eq.le ?_)
      push_cast
      rfl

end

/-! ### The accepted memory

The results outside the log-sum-exp of some rows are right if memory is right with `+∞` in these rows. -/

section

variable {queries B : ℕ} {L : Dispatch}

/-- The byte is in the log-sum-exp of a row where `free` holds. -/
def FreeByte (L : Dispatch) (free : Row queries B → Prop) (byte : ℕ) (x : Row queries B) : Prop :=
  free x ∧ lCell L x ≤ byte ∧ (byte : ℤ) < lCell L x + 4

open Classical in
/-- Memory with `+∞` as the log-sum-exp of the rows where `free` holds. -/
def topped (L : Dispatch) (free : Row queries B → Prop) (memory : Memory) : Memory := fun byte =>
  if h : ∃ x, FreeByte L free byte x then wordByte 0x7f800000 ((byte : ℤ) - lCell L h.choose).toNat else memory byte

variable {free : Row queries B → Prop} {memory : Memory}

theorem topped_near {format : FloatFormat} {count : ℕ} {address : ℤ} {y bound : ℝ}
    (near : Near format count memory address y bound)
    (apart : ∀ x, free x → address + count ≤ lCell L x ∨ lCell L x + 4 ≤ address) :
    Near format count (topped L free memory) address y bound := by
  obtain ⟨positive, x, value, close⟩ := near
  refine ⟨positive, x, ?_, close⟩
  refine (congrArg _ (Contract.loadNat_congr (two := memory) fun k small => dite_eq_right ?_)).trans value
  rintro ⟨x, here, low, high⟩
  have := apart x here
  omega

theorem topped_read (rows : ∀ x y : Row queries B, x ≠ y → Apart (lCell L x) .w32 (lCell L y) .w32) {x : Row queries B}
    (here : free x) (positive : 0 ≤ lCell L x) :
    deref (topped L free memory) (some (SrcValue.pointer (𝕜 := ℝ) (lCell L x) (.float .fp32))) =
      some (.real (WithBot.some ⊤)) := by
  have word : (topped L free memory).read (lCell L x).toNat = 0x7f800000 := by
    refine Symbolic.Contracts.read_of_bytes fun k small => ?_
    have inside : FreeByte L free ((lCell L x).toNat + k) x := ⟨here, by omega, by omega⟩
    refine (dite_eq_left ⟨x, inside⟩).trans ?_
    have chosen := Exists.choose_spec (⟨x, inside⟩ : ∃ y, FreeByte L free ((lCell L x).toNat + k) y)
    have same : Exists.choose (⟨x, inside⟩ : ∃ y, FreeByte L free ((lCell L x).toNat + k) y) = x := by
      by_contra other
      have := rows _ _ other
      obtain ⟨-, low, high⟩ := chosen
      simp only [Apart, Width.bytes] at this
      omega
    rw [same]
    congr 1
    omega
  refine (read_float_eq floatWidth_fp32 _ _ _).mpr ⟨positive, WithBot.some ⊤, ?_, rfl⟩
  change floatValue .fp32 (loadNat _ _ 4) = _
  rw [Contract.loadNat_word, word]
  decide +kernel

end

theorem lCell_nonneg {share : Sharing} {queries keys B : ℕ} {L : Dispatch} {before : Memory} {input : Input share queries keys B}
    (launch : Launched L before queries keys B input) (x : Row queries B) : 0 ≤ lCell L x := by
  have first := launch.nonneg 128 (by decide)
  have second := launch.nonneg 132 (by decide)
  unfold lCell lseCell
  positivity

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
    obtain ⟨outputs, sums⟩ := cells_of_rows facts here place ready (rows here place ready)
    refine masked_exits here (fun b i j => (mask b i j).trans ?_) outputs sums fun x none => absurd (some_ x.2.2) none
    rw [same i i.isLt j j.isLt, causalKeys, Bool.and_eq_true_iff, Nat.ble_eq]
    have inside : (j : ℕ).blt object.keys = true := Nat.ble_eq.mpr j.isLt
    simp only [inside, true_and]
    omega

/-- A causal object meets its contract without the log-sum-exp of the queries that see no key if the stored numbers are
right. Every launch is in the statement, and `O` and the log-sum-exp of the other queries are right in each. -/
theorem Object.causal_verified_outside {sees : ℕ → ℕ → Bool} (privateBytes : ℕ) (someQueries : 0 < object.queries)
    (fewQueries : object.queries ≤ 1024) (someKeys : 0 < object.keys) (fewKeys : object.keys ≤ 1024)
    (same : ∀ row < object.queries, ∀ key < object.keys, sees row key = causalKeys object.queries object.keys row key)
    (rows : object.RowsHold sees) :
    VerifiedOutside (object.causalSpec privateBytes) ℝ
      (Causal.UnservedByte (dense object.share object.queries object.keys object.divide) privateBytes) object.target
      (Decode.program object.entries) 0 where
  supported := Causal.supported_expected _ privateBytes
  satisfiable := ⟨_, _, causal_admitted privateBytes someQueries fewQueries someKeys fewKeys⟩
  correct firmware L before pre _ start starts := by
    have densePre := (Causal.dense_expected _ _ L before).1.mp pre
    obtain ⟨after, bound, correct, frame, launch, ready, rfl⟩ := object.runs facts lds densePre start
      ((Build.private_expected Build.square privateBytes L before).2.2.2 _ _ _ _ starts)
    obtain ⟨length, outside, unspaced⟩ := facts.spaced
    refine Machine.meets_mono_expected _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => id) (fun _ _ _ => False.elim) (fun _ => id)
      (Machine.meets_correct_expected _ _ _ _ _ _ _ _ outside unspaced
        ⟨_, bound, (Causal.dense_expected _ privateBytes L before).2.1 ▸ correct, ?_,
          ((Causal.dense_expected _ _ L before).2.2 _).mpr frame⟩)
    set after := landed (object.stores launch).global launch.global
    let free (x : Row object.queries L.groups.z) : Prop := ¬∃ key : Fin object.keys, sees x.2.2 key = true
    by_cases held : ∃ sizes state input, (object.causalSpec privateBytes).Holds ℝ L before sizes state input
    swap
    · exact ⟨after, fun _ _ => rfl, fun sizes state input holds => absurd ⟨sizes, state, input, holds⟩ held⟩
    have visible {B : ℕ} {input : Input object.share object.queries object.keys B}
        (holds : (object.causalSpec privateBytes).Holds ℝ L before
          ⟨B, object.share.keyHeads, object.share.group, 128, object.queries, object.keys⟩ () input) (b : Fin B)
        (i : Fin object.queries) (j : Fin object.keys) : Sees (input.problem b) i j ↔ sees i j = true := by
      refine ((Causal.mask_expected _ _ L before _ _ _ holds).2.2 b i j).trans ?_
      rw [same i i.isLt j j.isLt, causalKeys, Bool.and_eq_true_iff, Nat.ble_eq]
      have inside : (j : ℕ).blt object.keys = true := Nat.ble_eq.mpr j.isLt
      simp only [inside, true_and]
      omega
    refine ⟨topped L free after, fun byte stated => dite_eq_right ?_, fun sizes state input holds => ?_⟩
    · rintro ⟨⟨b, h, i⟩, none, low, high⟩
      obtain ⟨sizes, state, input, holds⟩ := held
      have dense := Causal.holds_dense _ holds
      obtain ⟨B, Hk, G, D, Lq, Lk⟩ := sizes
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := sizes_of dense
      have here := launched dense
      obtain rfl := here.gridZ
      have positive := lCell_nonneg here (b, h, i)
      refine stated ⟨_, state, input, holds, b, object.share.query h, i, fun ⟨j, sees_⟩ => none ⟨j, (visible holds b i j).mp sees_⟩,
        (lCell L (b, h, i)).toNat, ?_, by omega, by omega⟩
      rw [Int.toNat_of_nonneg positive]
      exact (Causal.eval_same (Causal.agree _) _ rfl).trans
        (eval_lse (build := AttnFwdShared.dense object.share object.queries object.keys object.divide) (memory := before) b.val h.val i.val)
    · have dense := Causal.holds_dense _ holds
      obtain ⟨B, Hk, G, D, Lq, Lk⟩ := sizes
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := sizes_of dense
      have here := launched dense
      have place := placement densePre dense
      obtain ⟨outputs, sums⟩ := cells_of_rows facts here place ready (rows here place ready)
      obtain rfl := here.gridZ
      refine masked_exits here (visible holds) (fun x => topped_near (outputs x) fun y _ => place.outputRow x y)
        (fun x some_ => topped_near (sums x some_) fun y none => place.rows x y ?_)
        fun x none => topped_read place.rows none (lCell_nonneg here x)
      rintro rfl
      exact none some_

end

end AMDGPU.AITER.AttnFwdShared
