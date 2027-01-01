import AMDGPU.Shared.KernelFlash2FwdSpec
import AMDGPU.Shared.KernelFlash2Bwd
import AMDGPU.Lowering.Shared.Indexing

noncomputable section

namespace AMDGPU.Shared.Flash2

open Spec CUDA.flash_attention_2.src.csrc.flash_attn.src
open flash_fwd_launch_template

/-! ### Attention of one problem -/

theorem masked_row {Hk G D Lq Lk : ℕ} (params : flash.Attn ℝ Hk G D Lq Lk)
    (sees : Tensor Bool [Hk * G, Lq, Lk]) (seen : Fin Lk → Prop) (h : Fin (Hk * G)) (i : Fin Lq)
    (same : ∀ j, sees h i j = true ↔ seen j) :
    MaskedRow ((Tensor.masked_fill (flash.scores params) (~sees) (⊥ : WithBot ℝ) :
      Tensor (WithBot ℝ) [Hk * G, Lq, Lk]) h) i seen (score params h i) := by
  intro j
  change (_ → (if !(sees h i j) then (⊥ : WithBot ℝ) else
      ((flash.scores params h i j : ℝ) : WithBot ℝ)) = _) ∧
    (_ → (if !(sees h i j) then (⊥ : WithBot ℝ) else
      ((flash.scores params h i j : ℝ) : WithBot ℝ)) = _)
  rw [← same j, scores_expected]
  constructor <;> intro shown <;> simp [shown]

theorem nonempty_keys {n : ℕ} (sees : Fin n → Bool) (seen : Fin n → Prop)
    (same : ∀ j, sees j = true ↔ seen j) :
    (Finset.univ.filter fun j => sees j = true).Nonempty ↔ ∃ j, seen j := by
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and, same]

theorem forward_expected : ForwardExpected := by
  intro B Hk G D seqlen_q seqlen_k input b i h
  have same (j) := visible_expected _ _ _ _ _ (input.problem b) h i j
  have row := masked_row (input.problem b) (flash.visible (input.problem b)) _ h i same
  exact ⟨fun d => Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ =>
      congrArg (· * input.v b j (kvHead h) d) (row.softmax_eq j),
    row.logsumexp_top (nonempty_keys _ _ same)⟩

theorem outputMagnitude_eq {Hk G D Lq Lk : ℕ} (params : flash.Attn ℝ Hk G D Lq Lk)
    (sees : Tensor Bool [Hk * G, Lq, Lk]) (seen : Fin Lk → Prop) (h : Fin (Hk * G)) (i : Fin Lq)
    (d : Fin D) (same : ∀ j, sees h i j = true ↔ seen j) :
    attentionScale params sees h i d = outputMagnitude params seen h i d :=
  Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => congrArg (· * |params.v (kvHead h) j d|)
    ((masked_row params sees seen h i same).softmax_eq j)

/-- Reads the conditions of a forward launch on top of the shared ones, and compares them in order. -/
macro "forward_conditions" : tactic =>
  `(tactic| (
    simp only [HeadRounded, HeadHeld, QueryRows, KeyRows, RowsWithinTotal, LengthsRounded, WithinLongest,
      WindowMatchesBuild, EvenHead, EvenBlocks, leftPadding, cachedLength, splitCount, pageOf,
      SplitOptions, CacheOptions, CacheRows, PagedCache, CacheArrays]
    read_conditions
    try compare_conditions))

theorem forward_launch_expected : ForwardLaunchExpected := by
  intro B Hk G D seqlen_q seqlen_k
  refine ⟨_, rfl, rfl, fun env input => ⟨by passes_at 36, by passes_at 37, by passes_at 39, ?_⟩⟩
  expand_launch
  forward_conditions

theorem forward_pre_expected : ForwardPreExpected := by
  intro B Hk G D seqlen_q seqlen_k input
  dsimp only [flash_fwd_kernel_spec, SettingsInRange]
  simp only [and_assoc]
  compare_ranges

theorem forward_layout_expected : ForwardLayoutExpected := by
  intro B Hk G D seqlen_q seqlen_k
  refine ⟨_, rfl, rfl, ?_⟩
  intro env input
  refine ⟨fun b => by derives_at 3; rfl, fun b => by derives_at 4; rfl, by passes_at 5, by passes_at 7,
    by passes_at 6,
    by derives_at 9; rfl, by derives_at 10; rfl, by passes_at 13, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b h
    refine reads_of 54 rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl rfl ?_ rfl rfl ?_)
    · exact optional_entries _ b h
    · evaluate_layout
  · intro b i h d
    reads_at 0; rfl
  · intro b j g d
    reads_at 1; rfl
  · intro b j g d
    reads_at 2; rfl
  · intro b i h d
    writes_at 0 scaled by outputMagnitude_eq _ _ _ h i d
      (visible_expected _ _ _ _ _ (input.problem b) h i); rfl
  · intro b i h
    writes_at 1; rfl

/-! ### Cache append -/

/-- Writing consecutive rows from `start` changes exactly those rows. -/
theorem index_put_rows {α : Type} {shape : List ℕ} {Cap Ln : ℕ} (rows : Tensor α (Cap :: shape))
    (new : Tensor α (Ln :: shape)) (start : ℕ) (target : Fin Ln → ℤ)
    (consecutive : ∀ r, target r = start + (r : ℕ)) (row : Fin Cap) :
    let after := Tensor.index_put rows (fun r : Fin Ln => Tensor.asIndex? Cap (target r)) new
    (∀ r : Fin Ln, (row : ℕ) = start + r → after row = new r) ∧
      ((row : ℕ) < start ∨ start + Ln ≤ row → after row = rows row) := by
  intro after
  have hit (r : Fin Ln) : Tensor.asIndex? Cap (target r) = some row ↔ (row : ℕ) = start + r := by
    rw [as_index_expected, consecutive]
    omega
  have value : after row = match (List.finRange Ln).find? fun r =>
      decide (Tensor.asIndex? Cap (target r) = some row) with
    | some r => new r
    | none => rows row := rfl
  rw [value]
  constructor
  · intro r same
    cases found : (List.finRange Ln).find? fun r =>
        decide (Tensor.asIndex? Cap (target r) = some row) with
    | none =>
      have missed := List.find?_eq_none.mp found r (List.mem_finRange r)
      exact absurd (decide_eq_true ((hit r).mpr same)) missed
    | some other =>
      have same' := (hit other).mp (of_decide_eq_true (List.find?_some
        (p := fun r => decide (Tensor.asIndex? Cap (target r) = some row)) found))
      exact congrArg new (Fin.ext (by omega))
  · intro outside
    have missed : ((List.finRange Ln).find? fun r =>
        decide (Tensor.asIndex? Cap (target r) = some row)) = none := by
      refine List.find?_eq_none.mpr fun r _ => ?_
      rw [decide_eq_true_eq, hit]
      omega
    rw [missed]

theorem cache_append_expected : CacheAppendExpected := by
  intro B Hk G D seqlen_q Ln Cap Ro R2 Nsplit appends cache input b row g d after start
  have consecutive (r : Fin Ln) : ((input.leftpad_k b : ℤ) + input.cache_seqlens b + (r : ℕ)) =
      (start : ℤ) + (r : ℕ) := by
    simp only [start, appendStart]
    push_cast
    ring
  have keys := index_put_rows (cache.k b)
    (fun r g => rotatedAt input.rotary (input.leftpad_k b + (input.cache_seqlens b + r))
      (input.knew b r g)) start _ consecutive row
  have values := index_put_rows (cache.v b) (input.vnew b) start _ consecutive row
  have keys_eq : after.k b = Tensor.index_put (cache.k b)
      (fun r : Fin Ln => Tensor.asIndex? Cap
        ((input.leftpad_k b : ℤ) + input.cache_seqlens b + (r : ℕ)))
      (fun r g => rotatedAt input.rotary (input.leftpad_k b + (input.cache_seqlens b + r))
        (input.knew b r g)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rotary, _⟩ := input
    cases rotary <;> rfl
  refine ⟨fun r same => ⟨?_, congrFun (congrFun (values.1 r same) g) d⟩, fun outside =>
    ⟨?_, congrFun (congrFun (values.2 outside) g) d⟩⟩
  · rw [keys_eq, keys.1 r same, ← Nat.add_assoc]
    rfl
  · rw [keys_eq, keys.2 outside]

theorem cache_keep_expected : CacheKeepExpected := by
  intro B Hk G D seqlen_q Cap Ro R2 Nsplit appends cache input
  have same (b : Fin B) (row : Fin Cap) (g : Fin Hk) (d : Fin D) :=
    (cache_append_expected B Hk G D seqlen_q 0 Cap Ro R2 Nsplit appends cache input b row g d).2
      (by omega)
  rcases cache with ⟨k, v⟩
  simp only [flash_fwd_splitkv_kernel_spec, KVCache.mk.injEq] at same ⊢
  constructor <;> funext b row g d
  · exact (same b row g d).1
  · exact (same b row g d).2

/-! ### Attention over the splits -/

section Splits

variable {B Hk G D Ln Cap Ro R2 : ℕ} {seqlen_q : Fin B → ℕ} (cache : KVCache ℝ B Hk D Cap)
  (input : flash_fwd_splitkv_kernel_In ℝ B Hk G D Ln Cap Ro R2 seqlen_q) (b : Fin B)

/-- The problem as the specification puts it together. -/
def builtProblem : flash.Attn ℝ Hk G D (seqlen_q b) (input.cache_seqlens b + Ln) :=
  let row (rows : Tensor ℝ [B, Cap, Hk, D]) : Tensor ℝ [Hk, input.cache_seqlens b, D] := fun g j d =>
    Tensor.getAtOr rows [b, input.leftpad_k b + j, g, d] 0
  { q := fun h i => rotatedAt input.rotary (input.leftpad_k b +
      if decide (0 ≤ input.window_size_left ∨ 0 ≤ input.window_size_right) then
        input.cache_seqlens b + i else input.cache_seqlens b) fun d => input.q b i h d
    k := fun g => Fin.append (row cache.k g) fun r =>
      rotatedAt input.rotary (input.leftpad_k b + (input.cache_seqlens b + r)) (input.knew b r g)
    v := fun g => Fin.append (row cache.v g) fun r => input.vnew b r g
    scale_softmax := input.scale_softmax
    window_size_left := input.window_size_left
    window_size_right := input.window_size_right
    softcap := input.softcap
    alibi_slopes := input.alibi_slopes.map fun slopes => slopes b }

theorem getAtOr_row (rows : Tensor ℝ [B, Cap, Hk, D]) (g : Fin Hk) (row : ℕ) (d : Fin D) :
    Tensor.getAtOr rows [b, row, g, d] 0 = cachedRow rows b g row d := by
  simp [Tensor.getAtOr, cachedRow]

theorem builtProblem_eq : builtProblem cache input b = cacheProblem cache input b := by
  have same : ∀ q q' k k' v v' scale left right cap slopes, q = q' → k = k' → v = v' →
      (⟨q, k, v, scale, left, right, cap, slopes⟩ :
        flash.Attn ℝ Hk G D (seqlen_q b) (input.cache_seqlens b + Ln)) =
        ⟨q', k', v', scale, left, right, cap, slopes⟩ := by
    rintro _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl
    rfl
  refine same _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · funext h i
    by_cases moving : 0 ≤ input.window_size_left ∨ 0 ≤ input.window_size_right <;>
      simp [moving, appendStart, Nat.add_assoc]
  · funext g
    refine congrArg₂ Fin.append (funext fun j => funext fun d => getAtOr_row b _ g _ d)
      (funext fun r => ?_)
    rw [appendStart, Nat.add_assoc]
  · funext g
    exact congrArg₂ Fin.append (funext fun j => funext fun d => getAtOr_row b _ g _ d) rfl

/-- The keys of split `s` that each query sees. -/
def splitMask (s : ℕ) (problem : flash.Attn ℝ Hk G D (seqlen_q b) (input.cache_seqlens b + Ln)) :
    Tensor Bool [Hk * G, seqlen_q b, input.cache_seqlens b + Ln] :=
  flash.visible problem ⊓ fun _ _ j =>
    decide (s * input.splitLen ≤ j ∧ (j : ℕ) < (s + 1) * input.splitLen)

theorem splitMask_iff (s : ℕ) (h : Fin (Hk * G)) (i : Fin (seqlen_q b))
    (j : Fin (input.cache_seqlens b + Ln)) :
    splitMask input b s (cacheProblem cache input b) h i j = true ↔ SeesInSplit cache input s b i j := by
  change (flash.visible _ h i j && decide _) = true ↔ _
  rw [Bool.and_eq_true, visible_expected, decide_eq_true_eq]
  rfl

end Splits

theorem split_output_eq {B Hk G D Ln Cap Ro R2 Nsplit : ℕ} {seqlen_q : Fin B → ℕ} (appends : Bool)
    (cache : KVCache ℝ B Hk D Cap)
    (input : flash_fwd_splitkv_kernel_In ℝ B Hk G D Ln Cap Ro R2 seqlen_q) (b : Fin B) :
    let output := (flash_fwd_splitkv_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q Ln Cap Ro R2 Nsplit
      appends).f_math cache input
    let problem := builtProblem cache input b
    let split (s : ℕ) := attention problem (splitMask input b s problem)
    (∀ s : Fin Nsplit, output.oaccum s b = (split s).o ∧
      output.softmax_lseaccum s b = (split s).softmax_lse) ∧
    (0 < Nsplit → ∀ h i, output.softmax_lse b h i =
      if (Finset.univ.filter fun j => splitMask input b 0 problem h i j = true).Nonempty then
        ((WithBot.unbotD 0 ((split 0).softmax_lse h i) : ℝ) : WithTop ℝ) else ⊤) := by
  obtain ⟨q, lengths, padding, table, scale, left, right, cap, slopes, knew, vnew, rotary, n⟩ := input
  cases rotary <;>
    exact ⟨fun s => ⟨rfl, rfl⟩, fun positive h i => dite_eq_left positive⟩

theorem split_forward_expected : SplitForwardExpected := by
  intro B Hk G D seqlen_q Ln Cap Ro R2 Nsplit appends cache input b h i output problem
  have built := builtProblem_eq cache input b
  have row (s : ℕ) := masked_row problem (splitMask input b s problem) _ h i
    (splitMask_iff cache input b s h i)
  obtain ⟨splits, final⟩ := split_output_eq (Nsplit := Nsplit) appends cache input b
  rw [built] at splits final
  refine ⟨fun s => ⟨fun d => ?_, ?_⟩, fun positive => ?_⟩
  · refine (congrFun (congrFun (congrFun (splits s).1 h) i) d).trans ?_
    exact Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ =>
      congrArg (· * problem.v (kvHead h) j d) ((row s).softmax_eq j)
  · exact (congrFun (congrFun (splits s).2 h) i).trans (row s).logsumexp_eq
  · exact (final positive h i).trans
      ((row 0).logsumexp_top (nonempty_keys _ _ (splitMask_iff cache input b 0 h i)))

theorem split_magnitude_eq {B Hk G D Ln Cap Ro R2 Nsplit : ℕ} {seqlen_q : Fin B → ℕ}
    (cache : KVCache ℝ B Hk D Cap)
    (input : flash_fwd_splitkv_kernel_In ℝ B Hk G D Ln Cap Ro R2 seqlen_q) (s : Fin Nsplit)
    (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (d : Fin D) :
    flash_fwd_splitkv_kernel_scale cache input s b h i d =
      outputMagnitude (cacheProblem cache input b) (SeesInSplit cache input s b i) h i d := by
  have value : flash_fwd_splitkv_kernel_scale cache input s b = attentionScale
      (builtProblem cache input b) (splitMask input b s (builtProblem cache input b)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rotary, _⟩ := input
    cases rotary <;> rfl
  rw [value, builtProblem_eq]
  exact outputMagnitude_eq _ _ _ h i d (splitMask_iff cache input b s h i)

/-- The offset of a cache row: the layout tests two conditions in one. -/
macro "cache_offset" : tactic =>
  `(tactic| exact (ite_congr rfl (fun _ => rfl) fun _ =>
      congrArg (· + _ + _ + _) (ite_iff_congr (flag_iff _) _ _)).trans rfl)

/-- What a build of the split kernel reads and writes, given what it does with its log-sum-exps and
with the cache. -/
macro "split_layout " several:ident splits:ident : tactic =>
  `(tactic| (
    refine ⟨_, by unfold flash_fwd_splitkv_kernel_spec; rw [$several:ident],
      by simp only [splitForwardOutputs, $splits:ident, ite_true, ite_false]; rfl, ?_⟩
    intro env cache input
    refine ⟨fun b => by derives_at 1 <;> rfl, fun b => by derives_at 2 <;> rfl,
      fun b => by derives_at 3 <;> rfl, by derives_at 35 <;> rfl,
      by derives_at 36 <;> rfl, by passes_at 5, by passes_at 8, by passes_at 6, by passes_at 7,
      by passes_at 39, by passes_at 14, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b h
      refine reads_of 9 rfl
        (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl rfl ?_ rfl rfl ?_)
      · exact optional_entries _ b h
      · evaluate_layout <;> rfl
    · intro p c
      refine reads_of 12 rfl
        (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl rfl ?_ rfl rfl ?_)
      · exact field_entries _ _ p c
      · evaluate_layout <;> rfl
    · intro p c
      refine reads_of 13 rfl
        (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl rfl ?_ rfl rfl ?_)
      · exact field_entries _ _ p c
      · evaluate_layout <;> rfl
    · intro b i h d
      reads_at 0 <;> rfl
    · intro b g d r
      reads_at 10 <;> rfl
    · intro b g d r
      reads_at 11 <;> rfl
    · intro b g d row
      reads_at 15 <;> cache_offset
    · intro b g d row
      reads_at 16 <;> cache_offset
    · intro s b i h d
      writes_at 0 scaled by split_magnitude_eq cache input s b h i d <;> rfl))

theorem split_forward_layout_expected : SplitForwardLayoutExpected := by
  intro B Hk G D seqlen_q Ln Cap Ro R2 Nsplit appends
  by_cases several : 1 < Nsplit
  · have choice := decide_eq_true several
    cases appends
    · split_layout choice several
      · intro s b i h _; writes_at 1
      · intro _ _ _ one; omega
      · intro _ _ _ _ appended; cases appended
    · split_layout choice several
      · intro s b i h _; writes_at 1
      · intro _ _ _ one; omega
      · intro b g d row _
        constructor
        · writes_at 2; cache_offset
        · writes_at 3; cache_offset
  · have choice := decide_eq_false several
    cases appends
    · split_layout choice several
      · intro _ _ _ _ more; omega
      · intro b i h _; writes_at 1; rfl
      · intro _ _ _ _ appended; cases appended
    · split_layout choice several
      · intro _ _ _ _ more; omega
      · intro b i h _; writes_at 1; rfl
      · intro b g d row _
        constructor
        · writes_at 2; cache_offset
        · writes_at 3; cache_offset

theorem split_forward_launch_expected : SplitForwardLaunchExpected := by
  intro B Hk G D seqlen_q Ln Cap Ro R2 Nsplit appends
  cases several : decide (1 < Nsplit) <;> cases appends <;>
  · refine ⟨_, by unfold flash_fwd_splitkv_kernel_spec; rw [several], rfl,
      fun env cache input => ⟨by passes_at 25, by passes_at 72, by passes_at 73, by passes_at 75, ?_⟩⟩
    expand_launch
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at several
    simp only [several, iff_true, iff_false]
    forward_conditions
    rename_i b page
    by_cases valid : 0 ≤ input.block_table b page <;> simp [valid]

theorem split_forward_pre_expected : SplitForwardPreExpected := by
  intro B Hk G D seqlen_q Ln Cap Ro R2 Nsplit appends cache input
  dsimp only [flash_fwd_splitkv_kernel_spec, SettingsInRange]
  simp only [and_assoc, Nat.zero_le, true_and]
  compare_ranges

/-! ### Combine -/

theorem combine_launch_expected : CombineLaunchExpected := by
  intro Nsplit B H D Lq
  refine ⟨_, rfl, rfl, fun env input => ?_⟩
  expand_launch
  forward_conditions

theorem combine_pre_expected : CombinePreExpected := by
  intro Nsplit B H D Lq input
  dsimp only [flash_fwd_splitkv_combine_kernel_spec]
  compare_ranges

theorem combine_expected : CombineExpected := by
  intro Nsplit B H D Lq input b h i
  have row := maskedRow_of_logSums (b := Lq) (n := Nsplit)
    (fun i s => input.softmax_lseaccum s b h i) i
  exact ⟨fun d => Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ =>
    congrArg (· * input.oaccum s b h i d) (row.softmax_eq s), row.logsumexp_eq⟩

theorem combine_layout_expected : CombineLayoutExpected := by
  intro Nsplit B H D Lq
  refine ⟨_, rfl, rfl, ?_⟩
  intro env input
  refine ⟨by passes_at 6, ?_, ?_, ?_, ?_⟩
  · intro s b h i d
    reads_at 0
  · intro s b h i
    reads_at 1
  · intro b h i d
    writes_at 0 scaled by Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ =>
      congrArg (· * |input.oaccum s b h i d|) ((maskedRow_of_logSums (b := Lq) (n := Nsplit)
        (fun i s => input.softmax_lseaccum s b h i) i).softmax_eq s)
  · intro b h i
    writes_at 1; rfl

end AMDGPU.Shared.Flash2
