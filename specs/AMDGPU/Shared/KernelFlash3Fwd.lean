import AMDGPU.Shared.KernelFlash3FwdSpec
import AMDGPU.Shared.KernelFlash3Bwd

noncomputable section

namespace AMDGPU.Shared.Flash3

open Spec CUDA.flash_attention_3.src.hopper
open flash_fwd_kernel_sm90 flash_fwd_combine_kernel

/-! ### Combine -/

theorem combine_expected : CombineExpected := by
  intro B H Dv seqlen_q numSplits state input b h i after present logSum several
  have row := maskedRow_of_logSums (b := seqlen_q b) (n := numSplits b)
    (fun i s => input.softmax_lseaccum b s h i) i
  constructor
  · intro e
    by_cases some_present : ∃ s, input.softmax_lseaccum b s h i ≠ ⊥
    · refine (ite_eq_left several).trans ((ite_eq_left ?_).trans ?_)
      · obtain ⟨s, finite⟩ := some_present
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, finite⟩⟩
      · exact Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ =>
          congrArg (· * input.oaccum b s h i e) (row.softmax_eq s)
    · refine (ite_eq_left several).trans ((ite_eq_right ?_).trans ?_)
      · rintro ⟨s, member⟩
        exact some_present ⟨s, (Finset.mem_filter.mp member).2⟩
      · refine (Finset.sum_eq_zero fun s _ => ?_).symm
        have absent : ¬ present s := fun finite => some_present ⟨s, finite⟩
        simp [attentionWeight, visibleMass, absent]
  · exact (ite_eq_left several).trans row.logsumexp_eq

theorem combine_keep_expected : CombineKeepExpected := by
  intro B H Dv seqlen_q numSplits state input b h i after one
  exact ⟨fun e => ite_eq_right (not_lt.mpr one), ite_eq_right (not_lt.mpr one)⟩

theorem combine_magnitude_expected : CombineMagnitudeExpected := by
  intro B H Dv seqlen_q numSplits input b i h e
  have row := maskedRow_of_logSums (b := seqlen_q b) (n := numSplits b)
    (fun i s => input.softmax_lseaccum b s h i) i
  by_cases several : 1 < numSplits b
  · refine (ite_eq_left several).trans (Eq.trans ?_ (ite_eq_left several).symm)
    by_cases some_present : ∃ s, input.softmax_lseaccum b s h i ≠ ⊥
    · refine (ite_eq_left ?_).trans ?_
      · obtain ⟨s, finite⟩ := some_present
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, finite⟩⟩
      · exact Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ =>
          congrArg (· * |input.oaccum b s h i e|) (row.softmax_eq s)
    · refine (ite_eq_right ?_).trans ?_
      · rintro ⟨s, member⟩
        exact some_present ⟨s, (Finset.mem_filter.mp member).2⟩
      · refine (Finset.sum_eq_zero fun s _ => ?_).symm
        have absent : input.softmax_lseaccum b s h i = ⊥ :=
          by_contra fun finite => some_present ⟨s, finite⟩
        simp [attentionWeight, visibleMass, absent]
  · exact (ite_eq_right several).trans (ite_eq_right several).symm

theorem combine_pre_expected : CombinePreExpected := by
  intro B H Dv seqlen_q numSplits state input
  dsimp only [FlashAttnFwdCombine_spec]
  compare_ranges

/-- Unfolds the shared conditions of the forward launches. -/
macro "forward_launch_conditions" : tactic =>
  `(tactic| (
    simp only [batchIndex, CopiesAligned, CombineSchedule, usedLength, problemLengthOf, splitCount,
      loop, size, problemCount, cacheRows, headRatio, keyTile, tiledHeads, queryTiles, CacheShapes,
      PageTablePlaced, SomeKeys, LoopMap, OutputMap, PlainWhenUnpacked, WindowOfBuild, buildHead,
      LongestFirst, ForwardSchedule, ScheduleDivisors, positionProblem, positionTiles]
    read_conditions
    try compare_conditions))

theorem combine_launch_expected : CombineLaunchExpected := by
  intro B H Dv seqlen_q numSplits
  refine ⟨_, rfl, rfl, fun env state input => ?_⟩
  expand_launch
  forward_launch_conditions
  exact imp_iff_not_or.symm

theorem combine_layout_expected : CombineLayoutExpected := by
  intro B H Dv seqlen_q numSplits
  refine ⟨_, rfl, rfl, ?_⟩
  intro env state input
  refine ⟨fun b => by derives_at 3; rfl, fun b => by derives_at 2; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b s h i e
    reads_at 0; rfl
  · intro b s h i
    reads_at 1; simp only [combineStart, batchIndex, mul_one]; rfl
  · intro b h i e
    reads_at 31; rfl
  · intro b h i
    reads_at 32; simp only [combineStart, batchIndex, mul_one]; rfl
  · intro b h i e
    writes_at 0 scaled by combine_magnitude_expected _ _ _ _ _ input b i h e; rfl
  · intro b h i
    writes_at 1; simp only [combineStart, batchIndex, mul_one]; rfl

/-! ### Forward -/

theorem forward_state_expected : ForwardStateExpected := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

section KeySplit

open Layout.Expr (ite lt)

variable (env : SourceEnv)

theorem value_min (a b : Layout.Expr) :
    exprValue env (ite (lt a b) a b) = min (exprValue env a) (exprValue env b) := by
  simp only [exprValue]
  split <;> split at * <;> omega

theorem value_max (a b : Layout.Expr) :
    exprValue env (ite (lt a b) b a) = max (exprValue env a) (exprValue env b) := by
  simp only [exprValue]
  split <;> split at * <;> omega

/-- The source's floor division by a positive number, spelled with truncating division. -/
theorem value_divFloor (a c : Layout.Expr) (positive : 0 < exprValue env c) :
    exprValue env (ite (lt a 0) ((a - c + 1) / c) (a / c)) = exprValue env a / exprValue env c := by
  change (if (if exprValue env a < 0 then (1 : ℤ) else 0) ≠ 0 then
    (exprValue env a - exprValue env c + 1).tdiv (exprValue env c)
    else (exprValue env a).tdiv (exprValue env c)) = _
  generalize exprValue env a = x at *
  generalize exprValue env c = y at *
  by_cases negative : x < 0
  · simp only [negative, ite_true, ne_eq, one_ne_zero, not_false_eq_true]
    have flipped : x - y + 1 = -(y - 1 - x) := by ring
    rw [flipped, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    symm
    rw [Int.ediv_eq_iff_of_pos positive]
    have low := Int.mul_ediv_self_le (x := y - 1 - x) (k := y) positive.ne'
    have high := Int.lt_mul_ediv_self_add (x := y - 1 - x) (k := y) positive
    constructor <;> nlinarith
  · simp only [negative, ite_false, ne_eq, not_true_eq_false]
    exact Int.tdiv_eq_ediv_of_nonneg (by omega)

theorem keySplit_value {causal isLocal packed blockM blockN perKey left right chunk rows keys splits
    h i j : Layout.Expr} {blocks : SplitBlocks} {rowsN keysN splitsN hN iN jN : ℕ}
    (causal_eq : exprValue env causal ≠ 0 ↔ blocks.causal = true)
    (local_eq : exprValue env isLocal ≠ 0 ↔ blocks.isLocal = true)
    (packed_eq : exprValue env packed ≠ 0 ↔ blocks.packed = true)
    (blockM_eq : exprValue env blockM = blocks.blockM) (blockN_eq : exprValue env blockN = blocks.blockN)
    (perKey_eq : exprValue env perKey = blocks.queriesPerKey) (left_eq : exprValue env left = blocks.left)
    (right_eq : exprValue env right = blocks.right) (chunk_eq : exprValue env chunk = blocks.chunk)
    (rows_eq : exprValue env rows = rowsN) (keys_eq : exprValue env keys = keysN)
    (splits_eq : exprValue env splits = splitsN) (h_eq : exprValue env h = hN)
    (i_eq : exprValue env i = iN) (j_eq : exprValue env j = jN) :
    exprValue env (keySplitOf causal isLocal packed blockM blockN perKey left right chunk rows keys
      splits h i j) = blocks.split rowsN keysN hN iN splitsN jN := by
  unfold keySplitOf
  extract_lets minE maxE divFloor m_block m_idx_max m_idx_min n_end n_right n_right' n_block_max n_start
    n_left n_block_min per n_block
  have m_block_eq : exprValue env m_block = blocks.queryBlock hN iN := by
    change (if exprValue env packed ≠ 0 then exprValue env i * exprValue env perKey +
      (exprValue env h).tmod (exprValue env perKey) else exprValue env i).tdiv (exprValue env blockM) = _
    simp only [packed_eq, i_eq, h_eq, perKey_eq, blockM_eq, SplitBlocks.queryBlock]
    split <;> push_cast [← Int.ofNat_tdiv, ← Int.ofNat_tmod] <;> norm_cast
  have m_idx_max_eq : exprValue env m_idx_max = blocks.endRow hN iN := by
    change (if exprValue env packed ≠ 0 then ((exprValue env m_block + 1) * exprValue env blockM -
      1).tdiv (exprValue env perKey) + 1 else (exprValue env m_block + 1) * exprValue env blockM) = _
    simp only [packed_eq, m_block_eq, perKey_eq, blockM_eq, SplitBlocks.endRow]
  have m_idx_min_eq : exprValue env m_idx_min = blocks.firstRow hN iN := by
    change (if exprValue env packed ≠ 0 then (exprValue env m_block * exprValue env blockM).tdiv
      (exprValue env perKey) else exprValue env m_block * exprValue env blockM) = _
    simp only [packed_eq, m_block_eq, perKey_eq, blockM_eq, SplitBlocks.firstRow]
    split <;> push_cast [← Int.ofNat_tdiv] <;> norm_cast
  have n_end_eq : exprValue env n_end = blocks.endRow hN iN + keysN - rowsN := by
    change exprValue env m_idx_max + exprValue env keys - exprValue env rows = _
    rw [m_idx_max_eq, keys_eq, rows_eq]
  have n_start_eq : exprValue env n_start = blocks.firstRow hN iN + keysN - rowsN := by
    change exprValue env m_idx_min + exprValue env keys - exprValue env rows = _
    rw [m_idx_min_eq, keys_eq, rows_eq]
  have flag (p : Prop) [Decidable p] : (if p then (1 : ℤ) else 0) ≠ 0 ↔ p := by
    split <;> simp [*]
  have chunk_iff : exprValue env (lt 0 chunk) ≠ 0 ↔ 0 < blocks.chunk := by
    change (if (0 : ℤ) < exprValue env chunk then (1 : ℤ) else 0) ≠ 0 ↔ _
    rw [flag, chunk_eq, Int.natCast_pos]
  have n_right_eq : exprValue env n_right' = blocks.endKey rowsN keysN hN iN := by
    have open_eq : exprValue env n_right = if blocks.isLocal = true then
        blocks.endRow hN iN + keysN - rowsN + blocks.right else blocks.endRow hN iN + keysN - rowsN := by
      change (if exprValue env isLocal ≠ 0 then exprValue env n_end + exprValue env right
        else exprValue env n_end) = _
      simp only [local_eq, n_end_eq, right_eq]
    change (if (if exprValue env isLocal ≠ 0 ∧ exprValue env (lt 0 chunk) ≠ 0 then (1 : ℤ) else 0) ≠ 0
      then exprValue env (minE n_right (divFloor (n_end - 1) chunk * chunk + chunk))
      else exprValue env n_right) = _
    simp only [flag, local_eq, chunk_iff, SplitBlocks.endKey]
    by_cases is_local : blocks.isLocal = true
    · by_cases chunked : 0 < blocks.chunk
      · have chunk_end : exprValue env (divFloor (n_end - 1) chunk * chunk + chunk) =
            (blocks.endRow hN iN + keysN - rowsN - 1) / blocks.chunk * blocks.chunk + blocks.chunk := by
          change exprValue env (divFloor (n_end - 1) chunk) * exprValue env chunk + exprValue env chunk = _
          rw [value_divFloor env _ _ (by rw [chunk_eq]; exact_mod_cast chunked), chunk_eq]
          change (exprValue env n_end - 1) / _ * _ + _ = _
          rw [n_end_eq]
        simp only [is_local, chunked, and_self, ite_true]
        rw [value_min, chunk_end, open_eq, ite_eq_left is_local]
      · simp only [is_local, chunked, and_false, ite_true, ite_false, open_eq]
    · simp only [is_local, false_and, ite_false, open_eq, Bool.false_eq_true]
  have n_left_eq : exprValue env n_left = blocks.firstKey rowsN keysN hN iN := by
    change (if exprValue env (lt 0 chunk) ≠ 0 then
      exprValue env (maxE (n_start - left) (divFloor n_start chunk * chunk))
      else exprValue env n_start - exprValue env left) = _
    simp only [chunk_iff, SplitBlocks.firstKey]
    by_cases chunked : 0 < blocks.chunk
    · have chunk_start : exprValue env (divFloor n_start chunk * chunk) =
          (blocks.firstRow hN iN + keysN - rowsN : ℤ) / blocks.chunk * blocks.chunk := by
        change exprValue env (divFloor n_start chunk) * exprValue env chunk = _
        rw [value_divFloor env _ _ (by rw [chunk_eq]; exact_mod_cast chunked), chunk_eq, n_start_eq]
      simp only [chunked, ite_true]
      rw [value_max, chunk_start]
      change max (exprValue env n_start - exprValue env left) _ = _
      rw [n_start_eq, left_eq]
    · simp only [chunked, ite_false, n_start_eq, left_eq]
  have n_block_max_eq : exprValue env n_block_max = blocks.endBlock rowsN keysN hN iN := by
    have all_eq : exprValue env ((keys + blockN - 1) / blockN) =
        (keysN + blocks.blockN - 1 : ℤ).tdiv blocks.blockN := by
      change (exprValue env keys + exprValue env blockN - 1).tdiv (exprValue env blockN) = _
      rw [keys_eq, blockN_eq]
    have seen_eq : exprValue env ((n_right' + blockN - 1) / blockN) =
        (blocks.endKey rowsN keysN hN iN + blocks.blockN - 1).tdiv blocks.blockN := by
      change (exprValue env n_right' + exprValue env blockN - 1).tdiv (exprValue env blockN) = _
      rw [n_right_eq, blockN_eq]
    change (if (if exprValue env causal ≠ 0 ∨ exprValue env isLocal ≠ 0 then (1 : ℤ) else 0) ≠ 0
      then exprValue env (minE ((keys + blockN - 1) / blockN) ((n_right' + blockN - 1) / blockN))
      else exprValue env ((keys + blockN - 1) / blockN)) = _
    simp only [flag, causal_eq, local_eq, SplitBlocks.endBlock]
    rw [value_min, all_eq, seen_eq]
  have n_block_min_eq : exprValue env n_block_min = blocks.firstBlock rowsN keysN hN iN := by
    change (if exprValue env isLocal ≠ 0 then exprValue env (maxE 0 (n_left / blockN)) else 0) = _
    simp only [local_eq, SplitBlocks.firstBlock]
    rw [value_max]
    change (if _ then max (0 : ℤ) ((exprValue env n_left).tdiv (exprValue env blockN)) else 0) = _
    rw [n_left_eq, blockN_eq]
  have n_block_eq : exprValue env n_block = (jN / blocks.blockN : ℕ) := by
    change (exprValue env j).tdiv (exprValue env blockN) = _
    rw [j_eq, blockN_eq, Int.ofNat_tdiv]
  have per_eq : exprValue env per = if blocks.endBlock rowsN keysN hN iN ≤
      blocks.firstBlock rowsN keysN hN iN then 0 else (blocks.endBlock rowsN keysN hN iN -
        blocks.firstBlock rowsN keysN hN iN + splitsN - 1).tdiv splitsN := by
    change (if (if exprValue env n_block_max ≤ exprValue env n_block_min then (1 : ℤ) else 0) ≠ 0
      then (0 : ℤ) else (exprValue env n_block_max - exprValue env n_block_min + exprValue env splits -
        1).tdiv (exprValue env splits)) = _
    simp only [flag, n_block_max_eq, n_block_min_eq, splits_eq]
  change (if (if (if (0 : ℤ) < exprValue env per then (1 : ℤ) else 0) ≠ 0 ∧
      (if (if exprValue env n_block_min ≤ exprValue env n_block then (1 : ℤ) else 0) ≠ 0 ∧
        (if exprValue env n_block < exprValue env n_block_max then (1 : ℤ) else 0) ≠ 0
        then (1 : ℤ) else 0) ≠ 0 then (1 : ℤ) else 0) ≠ 0
    then (exprValue env n_block - exprValue env n_block_min).tdiv (exprValue env per) else (0 : ℤ)) = _
  simp only [flag, n_block_eq, n_block_min_eq, n_block_max_eq, per_eq, SplitBlocks.split]
  by_cases visits : blocks.firstBlock rowsN keysN hN iN < blocks.endBlock rowsN keysN hN iN
  · simp only [visits, not_le.mpr visits, ite_false, true_and]
  · simp only [visits, not_lt.mp visits, ite_true, false_and, ite_false, lt_irrefl]

end KeySplit

/-- Replaces the source's test for splits stored apart by `StoresPartial`, and decides it. -/
macro "partial_or_whole " env:ident b:ident : tactic =>
  `(tactic| (
    refine (ite_iff_congr (q := StoresPartial $env $b) ((flag_iff _).trans
      (and_congr Iff.rfl ((flag_iff _).trans (or_congr (flag_iff _) (flag_iff _))))) _ _).trans ?_
    by_cases apart : StoresPartial $env $b
    · rw [ite_eq_left apart, ite_eq_left apart]
      try rfl
    · rw [ite_eq_right apart, ite_eq_right apart]
      try rfl))

theorem forward_pre_expected : ForwardPreExpected := by
  intro B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits state input
  dsimp only [FlashAttnFwdSm90_spec]
  simp only [Nat.zero_le, true_and]
  compare_ranges

theorem forward_launch_expected : ForwardLaunchExpected := by
  intro B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits
  refine ⟨_, rfl, rfl, fun env blockM blockN queriesPerKey chunk rowsM rowsN heads chunks state input => ?_⟩
  expand_launch
  iterate 9 refine and_congr (by forward_launch_conditions) ?_
  refine and_congr ?_ (by forward_launch_conditions)
  refine forall_congr' fun b => forall_congr' fun h => forall_congr' fun i => forall_congr' fun j =>
    Iff.of_eq (congrArg (· = (input.keySplit b h i j : ℤ)) ?_)
  change (if env.value "Split" ≠ 0 then _ else (0 : ℤ)) = _
  split
  · exact keySplit_value env (by simp [splitBlocks, exprValue]) (by simp [splitBlocks, exprValue])
      (by simp [splitBlocks, exprValue]) rowsM rowsN heads rfl rfl chunks rfl (Nat.cast_add _ _).symm rfl
      rfl rfl rfl
  · rfl

theorem forward_layout_expected : ForwardLayoutExpected := by
  intro B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits
  refine ⟨_, rfl, rfl, ?_⟩
  intro env blockM blockN queriesPerKey chunk rowsM rowsN heads chunks state input
  refine ⟨fun b => by derives_at 2; rfl, fun b => by derives_at 3; rfl, fun b => by derives_at 4; rfl,
    fun b => by derives_at 5; rfl,
    by passes_at 6, by passes_at 7, by passes_at 9, by passes_at 10, by passes_at 11, by passes_at 12,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b h i d
    derives_at 0; rfl
  · intro b h i e
    refine reads_of 1 rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl rfl ?_ rfl rfl ?_)
    · exact rows_first_entries _ b i h e
    · evaluate_layout; rfl
  · intro b g r d
    reads_at 13; rfl
  · intro b g r e
    reads_at 14; rfl
  · intro p c
    refine reads_of 15 rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl rfl ?_ rfl rfl ?_)
    · exact field_entries _ _ p c
    · evaluate_layout; rfl
  · intro p c
    refine reads_of 16 rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl rfl ?_ rfl rfl ?_)
    · exact field_entries _ _ p c
    · evaluate_layout; rfl
  · passes_at 17
  · intro b
    refine derives_of 18 rfl rfl (by read_entry) (by read_entry) rfl ?_ ?_
    · exact field_entries₁ _ _ b
    · evaluate_layout; rfl
  · intro b g j d
    derives_at 19; rfl
  · intro b g j e
    derives_at 20; rfl
  · intro b g j d
    stores_at 1; rfl
  · intro b g j e
    stores_at 2; rfl
  · intro b s h i e
    refine reads_of 21 rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl rfl rfl rfl ?_ ?_) <;>
      evaluate_layout <;> partial_or_whole env b
  · intro b s h i
    refine reads_of 22 rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl rfl rfl rfl ?_ ?_) <;>
      evaluate_layout <;> partial_or_whole env b
  · intro b s h i e
    refine writes_of 3 rfl (places_scaled_of rfl rfl (by read_entry) (by read_entry) (by read_entry) (by read_entry)
      rfl rfl rfl ((batch_forward_magnitude_expected _ _ _ _ _ _ _ _ _ _ _ input state).1 b s h i e) ?_ ?_) <;>
      evaluate_layout <;> partial_or_whole env b
  · intro b s h i
    refine writes_of 4 rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl rfl rfl rfl ?_ ?_) <;>
      evaluate_layout <;> partial_or_whole env b
  · exact ⟨_, List.mem_of_getElem? (i := 0) rfl, rfl, rfl, rfl⟩
  · intro b h i j
    refine derives_of 23 rfl rfl (by read_entry) (by read_entry) rfl rfl ?_
    change (if env.value "Split" ≠ 0 then _ else (0 : ℤ)) = _
    split
    · exact keySplit_value env (by simp [splitBlocks, exprValue]) (by simp [splitBlocks, exprValue])
        (by simp [splitBlocks, exprValue]) rowsM rowsN heads rfl rfl chunks rfl (Nat.cast_add _ _).symm rfl
        rfl rfl rfl
    · rfl

end AMDGPU.Shared.Flash3
