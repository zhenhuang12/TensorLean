import AMDGPU.Lowering.Instr.ClusterSync
import AMDGPU.Lowering.Instr.CountBarrier
import AMDGPU.Lowering.Instr.CountRunSpec

/-! The word of a barrier with a thread count has the arrivals of the run. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem underWay_perm {place period : Nat} {w w' : Wave} (perm : w.outstanding.Perm w'.outstanding) :
    underWay place period w = underWay place period w' := (perm.filter _).length_eq

open Classical in
theorem underWay_cons {place period : Nat} {w w' : Wave} {op : Pending} (perm : w.outstanding.Perm (op :: w'.outstanding)) :
    underWay place period w = underWay place period w' + if IsArrival place period op then 1 else 0 := by
  rw [underWay, (perm.filter _).length_eq, List.filter_cons]
  by_cases same : IsArrival place period op <;> simp [same, underWay]

theorem count_total_expected : CountTotalExpected Group waves := by
  intro program run g place period more fits C n
  have step : ∀ n, (arrivedIn run g place period (n + 1) = arrivedIn run g place period n ∧
        ((run (n + 1)).lds g).read place = ((run n).lds g).read place) ∨
      (arrivedIn run g place period (n + 1) = arrivedIn run g place period n + 1 ∧
        ∀ total, (((run n).lds g).read place).toNat = total % period →
          (((run (n + 1)).lds g).read place).toNat = (total + 1) % period) := by
    intro n
    -- No wave has fewer arrivals under way.
    have still (none : ∀ i, underWay place period ((run n).wave g i) ≤ underWay place period ((run (n + 1)).wave g i)) :
        arrivedIn run g place period (n + 1) = arrivedIn run g place period n :=
      Finset.sum_congr rfl fun i _ => by rw [arrivedBy, Nat.sub_eq_zero_of_le (none i), Nat.add_zero]
    rcases move_of (C.steps n) with ⟨same, -, lds⟩ | ⟨h, j, op, rest, -, added, -, -, others, -, lds⟩ |
      ⟨h, j, op, rest, result, allowed, after, taken, -⟩
    · exact .inl ⟨still fun i => (underWay_perm (.of_eq (same g i).2.symm)).le, by rw [lds]⟩
    · refine .inl ⟨still fun i => ?_, by rw [lds]⟩
      by_cases here : (g, i) = (h, j)
      · cases here
        rw [underWay_cons added]
        omega
      · rw [others _ _ here]
    · have outside : ∀ i, (g, i) ≠ (h, j) → (run (n + 1)).wave g i = (run n).wave g i := fun i other => by
        rw [after]
        exact Machine.complete_other _ _ _ _ other
      by_cases here : h = g
      swap
      · refine .inl ⟨still fun i => by rw [outside i fun same => here (congrArg Prod.fst same).symm], ?_⟩
        rw [after, complete_lds, Function.update_of_ne (Ne.symm here)]
      subst here
      have queues := complete_queues (run n) h j op rest result
      rw [← after] at queues
      have less := (underWay_cons (place := place) (period := period) taken).trans
        (congrArg (· + _) (underWay_perm (w := rest) (w' := (run (n + 1)).wave h j) (.of_eq queues.2.symm)))
      by_cases arrives : IsArrival place period op
      · rw [ite_eq_left arrives] at less
        refine .inr ⟨?_, ?_⟩
        · have all : arrivedBy run h place period (n + 1) =
              Function.update (arrivedBy run h place period n) j (arrivedBy run h place period n j + 1) := funext fun i => by
            by_cases same : i = j
            · subst same
              rw [Function.update_self, arrivedBy, less]
              omega
            · rw [Function.update_of_ne same, arrivedBy, outside i fun equal => same (congrArg Prod.snd equal), Nat.sub_self, Nat.add_zero]
          rw [arrivedIn, all, Finset.sum_update_of_mem (Finset.mem_univ j), arrivedIn, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            Finset.sdiff_singleton_eq_erase]
          omega
        · obtain ⟨r, old, limit, addr, next, lane, one, bound, at_, effect⟩ := arrives
          obtain ⟨op', effect', lands⟩ := round_arrive_expected (Group := Group) (waves := waves) r old limit addr place period next lane
            (by omega) fits one bound at_
          cases effect.symm.trans effect'
          intro total same
          rw [after]
          exact ((lands (run n) h j rest result allowed).1 total same).1
      · rw [ite_eq_right arrives, Nat.add_zero] at less
        refine .inl ⟨still fun i => ?_, ?_⟩
        · by_cases same : i = j
          · rw [same]
            exact less.le
          · rw [outside i fun equal => same (congrArg Prod.snd equal)]
        · have calm := (C.own n j op (taken.mem_iff.mpr List.mem_cons_self)).resolve_left arrives
          have byte : ∀ k < 4, (run (n + 1)).lds h (place + k) = (run n).lds h (place + k) := fun k small => by
            rw [after]
            exact (calm (place + k) (by omega) (by omega)).2 (run n) h j rest result allowed fun other => nomatch other
          rw [Memory.read, Memory.read, byte 3 (by omega), byte 2 (by omega), byte 1 (by omega)]
          exact congrArg _ (byte 0 (by omega))
  refine ⟨?_, (step n).imp And.left And.left⟩
  induction n with
  | zero =>
    have none : arrivedIn run g place period 0 = 0 := Finset.sum_eq_zero fun _ _ => rfl
    rw [C.start.1, none, Nat.zero_mod]
  | succ n before =>
    rcases step n with ⟨same, word⟩ | ⟨next, word⟩
    · rw [same, word, before]
    · rw [next, word _ before]

theorem count_row_expected : CountRowExpected Group waves := by
  intro program run g i c sync m expected place from' pc stop lane r arrivals behind C placed apart more positive fits running at_ safe one
    blank limit addr holds
  have period : 1 < 2 ^ m * expected := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) more
    have := Nat.mul_le_mul this positive
    omega
  exact count_barrier_expected program g i run arrivals c sync m expected place from' pc stop lane placed apart more positive fits C.steps
    running at_ safe one blank limit addr holds fun k _ => count_total_expected program run g place _ period fits C k

end AMDGPU.Lowering.Rows
