import AMDGPU.Symbolic.Run

/-!
A long symbolic run in parts. The kernel checks each part as one evaluation, which needs less memory than the whole
run.
-/

namespace AMDGPU.Symbolic

/-- The point, the remaining decisions and the events after `steps` instructions. It is an error if the program ends
before. -/
def advance (code : Code) (steps : Nat) (decisions : List Bool) (p : SymPoint) :
    Except Failure (SymPoint × List Bool × List Event) :=
  match steps with
  | 0 => .ok (p, decisions, [])
  | steps + 1 =>
    match step code [] decisions p with
    | .error failure => .error failure
    -- The record is taken apart for the same reason as in `run`.
    | .ok (⟨⟨graph, sgpr, vgpr, scc, shared⟩, pc, interval, vm, lgkm, olderVm, olderLgkm, stores,
        finished⟩, decisions, events) =>
      let p : SymPoint := ⟨⟨graph, sgpr, vgpr, scc, shared⟩, pc, interval, vm, lgkm, olderVm,
        olderLgkm, stores, finished⟩
      bif p.finished then .error (.outOfSteps p.pc)
      else match advance code steps decisions p with
        | .error failure => .error failure
        | .ok (last, left, rest) => .ok (last, left, events ++ rest)

theorem run_of_advance {code : Code} {n : Nat} {left : List Bool} {middle last : SymPoint} {rest : List Event}
    (second : run code [] n left middle = .ok (last, rest)) :
    ∀ {m : Nat} {decisions : List Bool} {p : SymPoint} {events : List Event},
      advance code m decisions p = .ok (middle, left, events) →
        run code [] (m + n) decisions p = .ok (last, events ++ rest) := by
  intro m
  induction m with
  | zero =>
    intro decisions p events first
    simp only [advance, Except.ok.injEq, Prod.mk.injEq] at first
    obtain ⟨rfl, rfl, rfl⟩ := first
    rw [Nat.zero_add, second, List.nil_append]
  | succ m ih =>
    intro decisions p events first
    rw [Nat.succ_add, run]
    unfold advance at first
    cases one : step code [] decisions p with
    | error failure => simp [one] at first
    | ok result =>
      obtain ⟨⟨⟨graph, sgpr, vgpr, scc, shared⟩, pc, interval, vm, lgkm, olderVm, olderLgkm, stores, finished⟩, after,
        issued⟩ := result
      cases finished with
      | true => simp [one] at first
      | false =>
        simp only [one, Bool.cond_false, List.any_nil, Bool.or_false] at first ⊢
        split at first
        · simp at first
        · rename_i point remaining later more
          simp only [Except.ok.injEq, Prod.mk.injEq] at first
          obtain ⟨rfl, rfl, rfl⟩ := first
          rw [ih more]
          simp only [List.append_assoc]

end AMDGPU.Symbolic
