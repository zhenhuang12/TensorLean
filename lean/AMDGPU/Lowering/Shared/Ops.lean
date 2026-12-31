import AMDGPU.Lowering.Shared.OpsSpec
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort

namespace AMDGPU.Shared

open Spec Spec.Tensor

theorem analytic_expected : AnalyticExpected := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem analytic_entrywise_expected : AnalyticEntrywiseExpected :=
  fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem scalar_arithmetic_expected : ScalarArithmeticExpected :=
  fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem scalar_function_expected : ScalarFunctionExpected := by
  intro n x c i
  refine ⟨rfl, rfl, ?_⟩
  change (0.5 : ℝ) = 1 / 2
  norm_num

theorem scalar_side_expected : ScalarSideExpected := fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

theorem activations_expected : ActivationsExpected := by
  intro x
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · change x * (1 / (1 + Real.exp (-x))) = _
    ring
  · change x / 2 * (1 + Real.tanh (Real.sqrt (2 / Real.pi) * (x + 0.044715 * x ^ 3))) = _
    norm_num

theorem cases_expected : CasesExpected := by
  intro x lo hi beta threshold
  refine ⟨rfl, rfl, rfl, rfl, fun pos => ite_eq_left pos, fun neg => ?_, ?_, fun above => ite_eq_left above,
    fun below => ite_eq_right (not_lt.mpr below)⟩
  · exact (ite_eq_right neg.not_gt).trans (ite_eq_left neg)
  · exact (ite_eq_right (lt_irrefl _)).trans (ite_eq_right (lt_irrefl _))

theorem cases_entrywise_expected : CasesEntrywiseExpected :=
  fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sums_expected : SumsExpected := by
  intro b n x m i
  refine ⟨rfl, rfl, ?_⟩
  rw [Finset.card_filter]
  rfl

theorem amax_expected : AmaxExpected := by
  intro b n x i nonneg
  have value : amax x i = Finset.univ.fold max 0 (x i) := rfl
  rw [value]
  refine ⟨fun j => (Finset.le_fold_max _).mpr (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩), ?_, ?_⟩
  · intro pos
    rcases (Finset.le_fold_max _).mp (le_refl (Finset.univ.fold max 0 (x i))) with zero | ⟨j, -, top⟩
    · exact ⟨⟨0, pos⟩, le_antisymm (zero.trans (nonneg _))
        ((Finset.le_fold_max _).mpr (Or.inr ⟨_, Finset.mem_univ _, le_rfl⟩))⟩
    · exact ⟨j, le_antisymm top
        ((Finset.le_fold_max _).mpr (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩))⟩
  · rintro rfl
    rfl

theorem amax_masked_expected : AmaxMaskedExpected := by
  intro b n x i
  have value : amax x i = Finset.univ.fold max ⊥ (x i) := rfl
  rw [value]
  have bound : ∀ j, x i j ≤ Finset.univ.fold max ⊥ (x i) := fun j =>
    (Finset.le_fold_max _).mpr (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩)
  refine ⟨bound, fun bottom j => le_bot_iff.mp (bottom ▸ bound j), fun all => ?_⟩
  exact le_bot_iff.mp ((Finset.fold_max_le _).mpr ⟨le_rfl, fun j _ => (all j).le⟩)

theorem bcast_expected : BcastExpected := fun _ _ _ _ _ => rfl

theorem softmax_masked_expected : SoftmaxMaskedExpected := by
  intro b n x i j
  have value : softmax x i j =
      (if x i j = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (x i j))) /
        ∑ k, if x i k = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (x i k)) := by
    simp only [softmax, Tensor.sum, memo, memoBox, Rows.mapRows, Rows.mapRowsWith,
      Rows.reduceRows, Logit.toBot, id]
    congr!
  refine ⟨value, fun masked => ?_⟩
  rw [value, ite_eq_left masked, zero_div]

theorem softmax_expected : SoftmaxExpected := by
  intro b n x i j
  simp only [softmax, Tensor.sum, memo, memoBox, Rows.mapRows, Rows.mapRowsWith,
    Rows.reduceRows, Logit.toBot, GetElem.getElem, WithBot.coe_ne_bot, ite_false, WithBot.unbotD_coe]
  rfl

theorem logsumexp_expected : LogsumexpExpected := by
  intro b n x y i
  refine ⟨rfl, fun all => ?_, fun ⟨j, present⟩ => ?_⟩
  · change (if _ then _ else ⊥) = ⊥
    apply ite_eq_right
    simp [GetElem.getElem, all]
  · change (if _ then _ else ⊥) = _
    rw [ite_eq_left ⟨j, by simpa [GetElem.getElem] using present⟩]
    congr 2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases bottom : y i k = ⊥
    · simp [GetElem.getElem, bottom]
    · simp only [GetElem.getElem, ne_eq, bottom, not_false_eq_true, ite_true, ite_false]
      rfl

theorem argmax_expected : ArgmaxExpected := by
  intro n _ x
  constructor
  · have := Finset.min'_mem ({i | ∀ j, x[j] ≤ x[i]} : Finset (Fin n))
    intro j
    exact (Finset.mem_filter.mp (this _)).2 j
  · intro i top
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, top⟩)

theorem sort_expected : SortExpected := by
  intro n x
  let sorted := (List.ofFn x).mergeSort fun a b => decide (b ≤ a)
  have order : sorted.Pairwise fun a b => b ≤ a := by
    have := List.pairwise_mergeSort (le := fun a b : ℚ => decide (b ≤ a))
      (by intro a b c; simpa using fun h k => le_trans k h)
      (by intro a b; simpa using le_total b a) (List.ofFn x)
    simpa using this
  have size : sorted.length = n := by simp [sorted]
  refine ⟨fun i j le => ?_, ?_⟩
  · rcases le.lt_or_eq with less | rfl
    · exact List.pairwise_iff_getElem.mp order i j (by simp [size]) (by simp [size]) less
    · exact le_rfl
  · have same : List.ofFn (Tensor.sort x) = sorted := by
      apply List.ext_getElem (by simp [size])
      intro k _ _
      simp [Tensor.sort, sorted]
    rw [same]
    exact List.mergeSort_perm _ _

theorem argsort_expected : ArgsortExpected := by
  intro n x
  let before : Fin n → Fin n → Bool := fun a b => decide (x b ≤ x a)
  let sorted := (List.finRange n).mergeSort before
  have trans : ∀ a b c, before a b → before b c → before a c := by
    intro a b c
    simpa [before] using fun h k => le_trans k h
  have total : ∀ a b, before a b || before b a := by
    intro a b
    simpa [before] using le_total (x b) (x a)
  have order : sorted.Pairwise fun a b => before a b := List.pairwise_mergeSort trans total _
  have perm : sorted.Perm (List.finRange n) := List.mergeSort_perm _ _
  have distinct : sorted.Nodup := perm.nodup_iff.mpr (List.nodup_finRange n)
  have size : sorted.length = n := by simp [sorted]
  have value : ∀ i : Fin n, argsort x i = sorted[i.val]'(by simp [size]) := fun _ => rfl
  have injective : Function.Injective (argsort x) := by
    intro i j same
    rw [value, value] at same
    exact Fin.ext ((distinct.getElem_inj_iff).mp same)
  refine ⟨Finite.injective_iff_bijective.mp injective, fun i j less => ?_⟩
  have le : x (argsort x j) ≤ x (argsort x i) := by
    have := List.pairwise_iff_getElem.mp order i j (by simp [size]) (by simp [size]) less
    simpa [before, value] using this
  rcases le.lt_or_eq with lower | tie
  · exact Or.inl lower
  refine Or.inr ⟨tie, ?_⟩
  by_contra wrong
  have reversed : argsort x j < argsort x i :=
    lt_of_le_of_ne (not_lt.mp wrong) fun same => less.ne' (injective same)
  have pair : [argsort x j, argsort x i].Sublist sorted := by
    apply List.pair_sublist_mergeSort trans total
    · simp [before, tie]
    · apply List.sublist_of_subperm_of_pairwise (r := (· < ·))
      · exact List.subperm_of_subset (by simp [reversed.ne]) fun k _ => List.mem_finRange k
      · simp [reversed]
      · exact List.pairwise_lt_finRange n
  have positions : sorted.Pairwise fun a b => sorted.idxOf a < sorted.idxOf b := by
    refine List.pairwise_iff_getElem.mpr fun k l hk hl less => ?_
    rwa [distinct.idxOf_getElem k hk, distinct.idxOf_getElem l hl]
  have swapped := List.pairwise_pair.mp (positions.sublist pair)
  rw [value, value, distinct.idxOf_getElem, distinct.idxOf_getElem] at swapped
  exact absurd less (not_lt.mpr swapped.le)

theorem cumsum_expected : CumsumExpected := by
  intro n x i
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl

theorem affine_scan_expected : AffineScanExpected := by
  refine ⟨fun _ _ => rfl, fun n a b => ?_⟩
  unfold affineScan
  rw [Fin.foldl_succ_last]
  rfl

theorem nonzero_expected : NonzeroExpected := by
  intro n m
  exact ⟨(List.pairwise_lt_finRange n).filter _, fun i => by simp [nonzero]⟩

theorem masked_select_expected : MaskedSelectExpected := by
  intro n x m fill j
  constructor
  · intro inside
    simp [masked_select, List.getD_eq_getElem?_getD, inside]
  · intro outside
    simp [masked_select, List.getD_eq_getElem?_getD, outside]

end AMDGPU.Shared
