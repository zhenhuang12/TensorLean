import AMDGPU.Symbolic.Meaning.Trees
import AMDGPU.Symbolic.MetaTheory.Numbers
import AMDGPU.Symbolic.MetaTheory.TermEval

/-! A tree of maxima gives the largest leaf. A tree of sums errs by one rounding for each level. -/

namespace AMDGPU.Symbolic

open Reconstruct.Numerics

variable {G : Graph} {target : AMDGPU.Target} {env : Env} {lane : Fin 64} {number : Id → ℚ}

theorem Graph.max_sound (wf : G.Wf) : ∀ (depth : Nat) (id : Id),
    (∀ leaf ∈ G.maxLeaves target depth id, F32.number? (G.value env leaf lane) = some (number leaf)) →
    ∃ leaf ∈ G.maxLeaves target depth id, F32.number? (G.value env id lane) = some (number leaf) ∧
      ∀ other ∈ G.maxLeaves target depth id, number other ≤ number leaf
  | 0, id, leaves => ⟨id, by simp [maxLeaves], leaves id (by simp [maxLeaves]), by simp [maxLeaves]⟩
  | depth + 1, id, leaves => by
    have single : ∀ list : List Id, list = [id] →
        (∀ leaf ∈ list, F32.number? (G.value env leaf lane) = some (number leaf)) →
        ∃ leaf ∈ list, F32.number? (G.value env id lane) = some (number leaf) ∧
          ∀ other ∈ list, number other ≤ number leaf := by
      rintro _ rfl each
      exact ⟨id, by simp, each id (by simp), by simp⟩
    have ih := Graph.max_sound wf depth
    unfold maxLeaves at leaves ⊢
    split at leaves
    · rename_i target' a b c found
      by_cases same : target' = target
      · subst same
        simp only [decide_true, Bool.cond_true, List.mem_append] at leaves ⊢
        obtain ⟨la, ma, na, topA⟩ := ih a fun leaf member => leaves leaf (.inl member)
        obtain ⟨lb, mb, nb, topB⟩ := ih b fun leaf member => leaves leaf (.inr (.inl member))
        obtain ⟨lc, mc, nc, topC⟩ := ih c fun leaf member => leaves leaf (.inr (.inr member))
        have value : F32.number? (G.value env id lane) = some (max (max (number la) (number lb)) (number lc)) := by
          rw [value_of_get env wf found]
          exact max3_number na nb nc
        have all (leaf : Id) (equal : max (max (number la) (number lb)) (number lc) = number leaf) (other : Id)
            (member : other ∈ G.maxLeaves target' depth a ∨ other ∈ G.maxLeaves target' depth b ∨
              other ∈ G.maxLeaves target' depth c) : number other ≤ number leaf := by
          rw [← equal]
          rcases member with m | m | m
          · exact (topA other m).trans ((le_max_left _ _).trans (le_max_left _ _))
          · exact (topB other m).trans ((le_max_right _ _).trans (le_max_left _ _))
          · exact (topC other m).trans (le_max_right _ _)
        rcases max_choice (max (number la) (number lb)) (number lc) with first | first
        · rcases max_choice (number la) (number lb) with second | second
          · exact ⟨la, .inl ma, by rw [value, first, second], all la (first.trans second)⟩
          · exact ⟨lb, .inr (.inl mb), by rw [value, first, second], all lb (first.trans second)⟩
        · exact ⟨lc, .inr (.inr mc), by rw [value, first], all lc first⟩
      · simp only [same, decide_false, Bool.cond_false] at leaves ⊢
        exact single _ rfl leaves
    · rename_i target' a b found
      by_cases same : target' = target
      · subst same
        simp only [decide_true, Bool.cond_true, List.mem_append] at leaves ⊢
        obtain ⟨la, ma, na, topA⟩ := ih a fun leaf member => leaves leaf (.inl member)
        obtain ⟨lb, mb, nb, topB⟩ := ih b fun leaf member => leaves leaf (.inr member)
        have value : F32.number? (G.value env id lane) = some (max (number la) (number lb)) := by
          rw [value_of_get env wf found]
          exact max_number na nb
        have all (leaf : Id) (equal : max (number la) (number lb) = number leaf) (other : Id)
            (member : other ∈ G.maxLeaves target' depth a ∨ other ∈ G.maxLeaves target' depth b) :
            number other ≤ number leaf := by
          rw [← equal]
          rcases member with m | m
          · exact (topA other m).trans (le_max_left _ _)
          · exact (topB other m).trans (le_max_right _ _)
        rcases max_choice (number la) (number lb) with first | first
        · exact ⟨la, .inl ma, by rw [value, first], all la first⟩
        · exact ⟨lb, .inr mb, by rw [value, first], all lb first⟩
      · simp only [same, decide_false, Bool.cond_false] at leaves ⊢
        exact single _ rfl leaves
    · exact single _ rfl leaves

theorem noOverflow_of_real {x : ℚ} (small : |x| ≤ 2 ^ (127 : ℕ)) : F32.NoOverflow x :=
  noOverflow_of_le (by exact_mod_cast small)

/-- One addition of values that already err. -/
theorem add_grown {a b : Word} {x y exactA exactB sizeA sizeB growth : ℚ} (ha : F32.number? a = some x)
    (hb : F32.number? b = some y) (_ : 1 ≤ growth) (errA : |x - exactA| ≤ (growth - 1) * sizeA)
    (errB : |y - exactB| ≤ (growth - 1) * sizeB) (boundA : |exactA| ≤ sizeA) (boundB : |exactB| ≤ sizeB)
    (small : growth * (sizeA + sizeB) ≤ 2 ^ (127 : ℕ)) :
    ∃ r, F32.number? (F32.add target a b) = some r ∧
      |r - (exactA + exactB)| ≤ (growth * (1 + unit32) - 1) * (sizeA + sizeB) := by
  have sizeX : |x| ≤ growth * sizeA := by
    have := abs_sub_abs_le_abs_sub x exactA
    linarith
  have sizeY : |y| ≤ growth * sizeB := by
    have := abs_sub_abs_le_abs_sub y exactB
    linarith
  have total : |x + y| ≤ growth * (sizeA + sizeB) := (abs_add_le x y).trans (by linarith)
  obtain ⟨r, number, close⟩ := (operation_error_expected target a b 0 x y 0 ha hb
    (by simp [F32.number?, F32.decode, F32.signed])).1 (noOverflow_of_real (total.trans small))
  refine ⟨r, number, ?_⟩
  have unit : 0 ≤ unit32 := by norm_num [unit32]
  have scaled := mul_le_mul_of_nonneg_left total unit
  have split := abs_sub_le r (x + y) (exactA + exactB)
  have parts : |x + y - (exactA + exactB)| ≤ (growth - 1) * sizeA + (growth - 1) * sizeB := by
    rw [show x + y - (exactA + exactB) = (x - exactA) + (y - exactB) by ring]
    exact (abs_add_le _ _).trans (add_le_add errA errB)
  linarith

theorem Graph.sum_sound (wf : G.Wf) : ∀ (depth : Nat) (id : Id),
    (∀ leaf ∈ G.sumLeaves target depth id, F32.number? (G.value env leaf lane) = some (number leaf)) →
    (1 + unit32) ^ depth * ((G.sumLeaves target depth id).map fun leaf => |number leaf|).sum ≤ 2 ^ (127 : ℕ) →
    ∃ r, F32.number? (G.value env id lane) = some r ∧
      |r - ((G.sumLeaves target depth id).map number).sum| ≤
        ((1 + unit32) ^ depth - 1) * ((G.sumLeaves target depth id).map fun leaf => |number leaf|).sum
  | 0, id, leaves, _ => ⟨number id, leaves id (by simp [sumLeaves]), by simp [sumLeaves]⟩
  | depth + 1, id, leaves, small => by
    have unit : 0 ≤ unit32 := by norm_num [unit32]
    have sizes (list : List Id) : 0 ≤ (list.map fun leaf => |number leaf|).sum :=
      List.sum_nonneg fun _ member => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
        exact abs_nonneg _
    have bound (list : List Id) : |(list.map number).sum| ≤ (list.map fun leaf => |number leaf|).sum := by
      induction list with
      | nil => simp
      | cons first rest ih => simpa using (abs_add_le _ _).trans (add_le_add_right ih _)
    have single : ∀ list : List Id, list = [id] →
        (∀ leaf ∈ list, F32.number? (G.value env leaf lane) = some (number leaf)) →
        ∃ r, F32.number? (G.value env id lane) = some r ∧ |r - (list.map number).sum| ≤
          ((1 + unit32) ^ (depth + 1) - 1) * (list.map fun leaf => |number leaf|).sum := by
      rintro _ rfl each
      refine ⟨number id, each id (by simp), ?_⟩
      have : 1 ≤ (1 + unit32) ^ (depth + 1) := one_le_pow₀ (by linarith)
      simpa using mul_nonneg (by linarith) (abs_nonneg (number id))
    have ih := Graph.sum_sound wf depth
    unfold sumLeaves at leaves small ⊢
    split at leaves
    · rename_i target' a b found
      by_cases same : target' = target
      · subst same
        rw [found] at small
        simp only [decide_true, Bool.cond_true, List.mem_append, List.map_append, List.sum_append] at leaves small ⊢
        have grown : 1 ≤ (1 + unit32) ^ depth := one_le_pow₀ (by linarith)
        have less : (1 + unit32) ^ depth ≤ (1 + unit32) ^ (depth + 1) := pow_le_pow_right₀ (by linarith) (by omega)
        have sa := sizes (G.sumLeaves target' depth a)
        have sb := sizes (G.sumLeaves target' depth b)
        have both := mul_le_mul_of_nonneg_right less (add_nonneg sa sb)
        have partA := mul_nonneg (zero_le_one.trans grown) sa
        have partB := mul_nonneg (zero_le_one.trans grown) sb
        obtain ⟨x, nx, ex⟩ := ih a (fun leaf member => leaves leaf (.inl member)) (by linarith)
        obtain ⟨y, ny, ey⟩ := ih b (fun leaf member => leaves leaf (.inr member)) (by linarith)
        obtain ⟨r, nr, er⟩ := add_grown (target := target') nx ny grown ex ey (bound _) (bound _) (by linarith)
        refine ⟨r, ?_, by rw [pow_succ]; exact er⟩
        rw [value_of_get env wf found]
        exact nr
      · simp only [same, decide_false, Bool.cond_false] at leaves ⊢
        exact single _ rfl leaves
    · exact single _ rfl leaves

end AMDGPU.Symbolic
