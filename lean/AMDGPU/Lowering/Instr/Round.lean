import AMDGPU.Lowering.Instr.RoundSpec
import AMDGPU.Lowering.Instr.Poll
import AMDGPU.Lowering.Instr.Phase

/-! Proofs for barriers with a number and a thread count. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem round_state (need : Nat) (some_ : 0 < need) (arrivals : Nat) :
    let now := (Round.arrive need)^[arrivals] ⟨0, 0⟩
    now.number * need + now.arrived = arrivals ∧ now.arrived ≤ need ∧ (arrivals ≠ 0 → 0 < now.arrived) := by
  induction arrivals with
  | zero => exact ⟨by simp, Nat.zero_le _, fun h => absurd rfl h⟩
  | succ arrivals step =>
    obtain ⟨total, most, -⟩ := step
    rw [Function.iterate_succ_apply']
    generalize (Round.arrive need)^[arrivals] ⟨0, 0⟩ = now at total most ⊢
    simp only [Round.arrive]
    split_ifs with full
    · refine ⟨?_, by simp only; omega, fun _ => Nat.one_pos⟩
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    · exact ⟨by simp only; omega, by simp only; omega, fun _ => Nat.succ_pos _⟩

theorem round_expected : RoundExpected := by
  intro need arrivals some_ now
  obtain ⟨total, most, -⟩ := round_state need some_ arrivals
  refine ⟨total, most, fun old _ => ?_, fun old warps brings inside => ?_⟩
  · obtain ⟨total', most', positive⟩ := round_state need some_ (old + 1)
    have positive := positive (Nat.succ_ne_zero _)
    generalize (Round.arrive need)^[old + 1] ⟨0, 0⟩ = then_ at *
    symm
    rw [Nat.div_eq_iff some_]
    constructor <;> omega
  · -- the last warp is in the latest round
    have finished : ∀ number, now.done need number ↔ (number + 1) * need ≤ arrivals := fun number => by
      change now.number * need + now.arrived = arrivals at total
      change now.arrived ≤ need at most
      rw [← total, Round.done]
      constructor
      · rintro (less | ⟨rfl, full⟩)
        · have := Nat.mul_le_mul_right need (Nat.succ_le_of_lt less)
          exact this.trans (Nat.le_add_right _ _)
        · rw [Nat.add_mul, Nat.one_mul]
          omega
      · intro reached
        by_contra open_
        rw [not_or, not_and, not_lt, not_le] at open_
        rcases Nat.lt_or_ge now.number number with later | same
        · have := Nat.mul_le_mul_right need (Nat.succ_le_of_lt later)
          rw [Nat.succ_mul] at this
          rw [Nat.add_mul, Nat.one_mul] at reached
          omega
        · have equal := le_antisymm open_.1 same
          have := open_.2 equal.symm
          rw [← equal, Nat.add_mul, Nat.one_mul] at reached
          omega
    rw [roundEnd]
    constructor
    · intro all
      have last := (finished _).mp (all (warps - 1) (by omega))
      rwa [show old + (warps - 1) = old + warps - 1 by omega] at last
    · intro reached warp small
      refine (finished _).mpr (le_trans (Nat.mul_le_mul_right need (Nat.succ_le_succ ?_)) reached)
      exact Nat.div_le_div_right (by omega)

theorem arrive_count_expected : ArriveCountExpected Group waves := by
  intro r amount addr dst place next lane single word
  obtain ⟨location, located, space, queue, address⟩ := located_place r addr place lane word
  obtain ⟨op, effect, writes, lands⟩ := atom_row_settled (Group := Group) (waves := waves) r (.global addr 0) location .vm
    .add (some dst) amount 0 next located queue
  refine ⟨op, effect, fun m g i rest result allowed settled => ?_⟩
  obtain ⟨order, perm, memory, other, groups, values, keeps⟩ := lands m g i rest result allowed
    (settled_word single address writes settled g)
  have one := one_turn r lane _ place single address order perm
  rw [one, space] at memory
  have written : (m.complete g i op rest result).global =
      m.global.write place (m.global.read place + (r.vgpr amount)[lane]) := by
    refine memory.trans ?_
    simp only [List.foldl_cons, List.foldl_nil, atomTurn, address]
    rfl
  refine ⟨?_, ?_, fun byte away => ?_, ?_, keeps⟩
  · rw [counter, written, read_written, BitVec.toNat_add]
    rfl
  · have value := values dst rfl lane
    rw [one, space, address, single lane, decide_eq_true rfl] at value
    rw [value]
    simp only [ne_eq, not_true_eq_false, decide_false, List.takeWhile_cons, Bool.false_eq_true, ite_false, ite_true,
      List.foldl_nil]
    rfl
  · rw [written, Memory.write, ite_eq_right (by omega)]
  · funext h
    by_cases same : h = g
    · have := other .lds (by rw [space]; decide)
      rw [same]
      exact this
    · exact groups h same

end AMDGPU.Lowering.Rows
