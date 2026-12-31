import AMDGPU.Lowering.Shared.IndexingSpec
import Mathlib.Tactic.Ring

namespace AMDGPU.Shared

open Spec Spec.Tensor

theorem flat_index_expected : FlatIndexExpected := by
  intro a b
  refine ⟨fun i j => ⟨rfl, Fin.ext ?_⟩, fun k => ⟨rfl, divIdx k, ⟨k % b, ?_⟩, Fin.ext ?_⟩⟩
  · change (i.val * b + j) / b = i
    rw [mul_comm, Nat.mul_add_div (by have := j.isLt; omega), Nat.div_eq_of_lt j.isLt, add_zero]
  · apply Nat.mod_lt
    rcases Nat.eq_zero_or_pos b with rfl | pos
    · exact absurd k.isLt (by simp)
    · exact pos
  · exact Nat.div_add_mod' k b

theorem cdiv_expected : CdivExpected := by
  intro a b k pos
  unfold cdiv
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
  omega

theorem masked_fill_expected : MaskedFillExpected := fun _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

theorem repeat_expected : RepeatExpected := by
  intro a b x y i j
  exact ⟨congrArg x ((flat_index_expected a b).1 i j).2, rfl, rfl⟩

theorem cat_split_expected : CatSplitExpected := by
  intro m n x y z
  refine ⟨Fin.append_left x y, Fin.append_right x y, ?_, ?_⟩
  · exact Prod.ext (funext (Fin.append_left x y)) (funext (Fin.append_right x y))
  · exact Fin.append_castAdd_natAdd

theorem flatten_flatIdx (a b : ℕ) (x : Tensor ℚ [a, b]) (i : Fin a) (j : Fin b) :
    flatten x (flatIdx i j) = x i j := by
  have same : flatIdx i j = finProdFinEquiv (i, j) := by
    apply Fin.ext
    simp [flatIdx, finProdFinEquiv, add_comm, mul_comm]
  simp [flatten, same]

theorem view_expected : ViewExpected := by
  intro a b x y
  refine ⟨flatten_flatIdx a b x, fun _ _ => rfl, ?_, ?_⟩
  · funext i j
    exact flatten_flatIdx a b x i j
  · funext k
    obtain ⟨i, j, rfl⟩ := ((flat_index_expected a b).2 k).2
    exact flatten_flatIdx a b (unflatten y) i j

theorem gather_expected : GatherExpected := fun _ _ _ _ _ => rfl

theorem index_add_expected : IndexAddExpected := by
  intro n m x idx skip v k
  constructor
  · rw [Finset.sum_filter]
    simp [index_add, Slot.slot, GetElem.getElem]
  · rw [Finset.sum_filter]
    simp [index_add, Slot.slot, GetElem.getElem]

theorem one_hot_expected : OneHotExpected := by
  intro n m idx skip i k
  simp [one_hot, Slot.slot, GetElem.getElem]

theorem index_put_expected : IndexPutExpected := by
  intro n m x idx v
  refine ⟨Iff.rfl, fun distinct i k target => ?_, fun k absent => ?_⟩
  · unfold index_put
    split
    · rename_i found search
      have hit := List.find?_some search
      rw [distinct found i k (by simpa using hit) target]
      rfl
    · rename_i search
      have miss := List.find?_eq_none.mp search i (List.mem_finRange i)
      exact absurd target (by simpa [Slot.slot, GetElem.getElem] using miss)
  · unfold index_put
    split
    · rename_i found search
      have hit := List.find?_some search
      exact absurd (by simpa [Slot.slot, GetElem.getElem] using hit) (absent found)
    · rfl

theorem getOr_fin {n : ℕ} (x : Tensor ℚ [n]) (i : Fin n) (fill : ℚ) : getOr x i fill = x i := by
  simp [getOr, GetElem.getElem]

theorem computed_read_expected : ComputedReadExpected := by
  intro m n x y fill
  refine ⟨fun i => getOr_fin x i fill, fun i out => ?_, fun i j => ?_, fun i j out => ?_, fun i => ?_⟩
  · simp [getOr, Nat.not_lt.mpr out]
  · simp [getAtOr]
  · unfold getAtOr
    split
    · unfold getAtOr
      split
      · omega
      · rfl
    · rfl
  · unfold getAtOr
    split <;> rfl

theorem as_index_expected : AsIndexExpected := by
  intro n i k
  have bound := k.isLt
  unfold asIndex?
  split
  · rw [Option.some_inj, Fin.ext_iff]
    simp only
    omega
  · simp only [reduceCtorEq, false_iff]
    omega

theorem row_segment {B T : ℕ} (v : Varlen B T) (b : Fin B) (i : Fin (v.len b)) :
    v.cu b.castSucc ≤ (v.row b i).val ∧ (v.row b i).val < v.cu b.succ := by
  have bound : i.val < v.cu b.succ - v.cu b.castSucc := i.isLt
  have value : (v.row b i).val = v.cu b.castSucc + i := rfl
  simp only [Tensor] at bound value ⊢
  omega

theorem segment_unique {B T : ℕ} (v : Varlen B T) (a b : Fin B) (t : ℕ)
    (ha : v.cu a.castSucc ≤ t ∧ t < v.cu a.succ) (hb : v.cu b.castSucc ≤ t ∧ t < v.cu b.succ) :
    a = b := by
  rcases lt_trichotomy a b with less | same | more
  · have := v.mono (show a.succ ≤ b.castSucc from less)
    simp only [Tensor] at this ha hb
    omega
  · exact same
  · have := v.mono (show b.succ ≤ a.castSucc from more)
    simp only [Tensor] at this ha hb
    omega

theorem locate_some {B T : ℕ} (v : Varlen B T) (t : Fin T) (b : Fin B) (i : Fin (v.len b))
    (found : v.locate t = some ⟨b, i⟩) : v.row b i = t := by
  obtain ⟨c, -, hit⟩ := List.exists_of_findSome?_eq_some found
  split at hit
  · rename_i inside
    obtain ⟨rfl, rfl⟩ := Sigma.mk.inj (Option.some.inj hit)
    apply Fin.ext
    change v.cu c.castSucc + (t.val - v.cu c.castSucc) = t
    simp only [Tensor] at inside ⊢
    omega
  · cases hit

theorem locate_none {B T : ℕ} (v : Varlen B T) (t : Fin T) (missing : v.locate t = none)
    (b : Fin B) (i : Fin (v.len b)) : v.row b i ≠ t := by
  rintro rfl
  have := List.findSome?_eq_none_iff.mp missing b (List.mem_finRange b)
  rw [dite_eq_left (row_segment v b i)] at this
  cases this

theorem varlen_expected : VarlenExpected := by
  intro B T v
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun b i => ?_, fun t => ?_⟩
  · cases found : v.locate (v.row b i) with
    | none => exact absurd rfl (locate_none v _ found b i)
    | some place =>
      obtain ⟨c, k⟩ := place
      have back := locate_some v _ c k found
      have inside := row_segment v c k
      rw [back] at inside
      obtain rfl := segment_unique v c b _ inside (row_segment v b i)
      have position := congrArg Fin.val back
      change v.cu c.castSucc + k.val = v.cu c.castSucc + i.val at position
      rw [Fin.ext (Nat.add_left_cancel position)]
  · constructor
    · exact fun missing b i => locate_none v t missing b i
    · intro outside
      cases found : v.locate t with
      | none => rfl
      | some place => exact absurd (locate_some v t place.1 place.2 found) (outside _ _)

theorem var_expected : VarExpected := fun _ _ _ _ => rfl

theorem norm_expected : NormExpected := fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

theorem rotate_expected : RotateExpected := fun _ _ _ => ⟨rfl, rfl⟩

theorem getOr_lt {n : ℕ} (x : Tensor ℝ [n]) (i : ℕ) (fill : ℝ) (h : i < n) :
    getOr x i fill = x ⟨i, h⟩ := by
  simp [getOr, h, GetElem.getElem]

theorem rotary_expected : RotaryExpected := by
  intro d n c s v i
  have bound := i.isLt
  refine ⟨fun first second => ⟨?_, ?_⟩, fun first second => ⟨?_, ?_⟩, fun mode j past => ?_⟩
  · simp [rotary, GetElem.getElem, show ¬ 2 * n ≤ i.val by omega, getOr_lt, second]
  · simp [rotary, GetElem.getElem, show ¬ 2 * n ≤ i.val + n by omega, getOr_lt, first]
  · simp [rotary, GetElem.getElem, show ¬ n ≤ i.val by omega, getOr_lt, second]
  · simp [rotary, GetElem.getElem, show ¬ 2 * n ≤ 2 * i.val + 1 by omega,
      show (2 * i.val + 1) / 2 = i.val by omega, getOr_lt, first]
  · simp [rotary, GetElem.getElem, past]

theorem rotary_table_expected : RotaryTableExpected := by
  intro P n d t p v
  simp [RotaryTable.rotate, getAtOr]

end AMDGPU.Shared
