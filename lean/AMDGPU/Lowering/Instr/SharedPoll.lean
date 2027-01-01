import AMDGPU.Lowering.Instr.Poll

/-! Proofs for the wait of a barrier with a thread count. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem round_total_expected : RoundTotalExpected := by
  intro state warp opened expected
  obtain ⟨rounds, warps, count⟩ := state
  obtain ⟨positive, whole, few⟩ := opened
  simp only at positive whole few
  have scale : count = 32 * expected := by simp only [expected]; omega
  have few' : warps.length < expected := by omega
  have finished : (({ warps := warps ++ [warp], count } : BarRound).done = true) ↔ warps.length + 1 = expected := by
    simp only [BarRound.done, List.length_append, List.length_singleton, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, ne_eq, List.append_eq_nil_iff, List.cons_ne_self, and_false, not_false_eq_true, true_and]
    omega
  have total : BarRound.total (rounds, { warps, count }) = rounds * expected + warps.length := rfl
  have next : (rounds + 1) * expected = rounds * expected + expected := Nat.succ_mul ..
  refine ⟨?_, ?_, ?_, ?_, fun number => ?_⟩
  · simp only [BarRound.arrive, finished]
    split_ifs with last
    · exact ⟨positive, whole, by simpa using positive⟩
    · exact ⟨positive, whole, by simp only [List.length_append, List.length_singleton]; omega⟩
  · simp only [BarRound.arrive]
    split_ifs <;> rfl
  · rw [total]
    simp only [BarRound.arrive, finished]
    split_ifs with last
    · change (rounds + 1) * expected + 0 = _
      omega
    · change rounds * expected + (warps ++ [warp]).length = _
      simp only [List.length_append, List.length_singleton]
      omega
  · rw [total, Nat.add_comm (rounds * expected), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt few']
    simp
  · rw [total]
    constructor
    · intro less
      have := Nat.mul_le_mul_right expected (Nat.succ_le_of_lt less)
      simp only [Nat.succ_eq_add_one] at this
      omega
    · intro enough
      by_contra late
      have := Nat.mul_le_mul_right expected (Nat.succ_le_succ (Nat.not_lt.mp late))
      simp only [Nat.succ_eq_add_one] at this
      omega

/-- The distance of a count to the start of a round, both modulo a multiple of the round. -/
theorem round_distance {total start expected period : Nat} (divides : expected ∣ period)
    (some_ : 0 < period) (small : period ≤ 2 ^ 32) (after : start * expected ≤ total) (near : total < start * expected + period) :
    ((2 ^ 32 - start * expected % period + total % period) % 2 ^ 32 < expected ↔ total < (start + 1) * expected) := by
  obtain ⟨rounds, rfl⟩ := divides
  have first : start * expected % (expected * rounds) = start % rounds * expected := by
    rw [Nat.mul_comm start, Nat.mul_mod_mul_left, Nat.mul_comm]
  have rounds' : 0 < rounds := Nat.pos_of_ne_zero fun none => by simp [none] at some_
  have room : start % rounds * expected + expected ≤ expected * rounds := by
    have := Nat.mul_le_mul_right expected (Nat.succ_le_of_lt (Nat.mod_lt start rounds'))
    rw [Nat.succ_mul, Nat.mul_comm rounds] at this
    exact this
  have next : (start + 1) * expected = start * expected + expected := Nat.succ_mul ..
  obtain ⟨distance, rfl⟩ := Nat.exists_eq_add_of_le after
  have inside : distance < expected * rounds := by omega
  have count : (start * expected + distance) % (expected * rounds) =
      if start % rounds * expected + distance < expected * rounds then start % rounds * expected + distance
      else start % rounds * expected + distance - expected * rounds := by
    rw [Nat.add_mod, first, Nat.mod_eq_of_lt inside]
    split_ifs with less
    · exact Nat.mod_eq_of_lt less
    · rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp less), Nat.mod_eq_of_lt (by omega)]
  rw [count, first, next]
  generalize start % rounds * expected = begin' at *
  generalize expected * rounds = whole at *
  generalize start * expected = origin at *
  split_ifs with less
  · omega
  · omega

theorem round_wait_expected : RoundWaitExpected Group waves := by
  intro program top stop blank value addr s place period number expected base lane run state g i from' left loop regs positive
    divides some_ small word wanted steps history near rests one isZero isPlace
  have over : ∀ k, from' ≤ k → (number < (state k).1 ↔ (number + 1) * expected ≤ BarRound.total (state k)) := fun k after => by
    obtain ⟨opened, count, -, -⟩ := history k after
    have := (round_total_expected (state k) 0 opened).2.2.2.2 number
    rwa [show (state k).2.count / 32 = expected by omega] at this
  have result := poll_general (done := fun k => number < (state k).1) (space := .lds) (test := .ltU32)
    (edge := .lit (BitVec.ofNat 32 expected)) (stop := stop) (place := place) loop regs (by simp) steps (fun n later none k after before => ?_)
    nofun rests.pc rests.running rests.idle one isZero isPlace
  · exact ⟨fun n later => (result.1 n later).imp_right fun inside => inside.1, result.2⟩
  · obtain ⟨opened, count, begun, held⟩ := history k after
    have close := near k after fun j early gone => none j gone.1 (early.trans before) gone
    have least : number * expected ≤ BarRound.total (state k) := by
      have := Nat.mul_le_mul_right expected begun
      unfold BarRound.total
      rw [show (state k).2.count / 32 = expected by omega]
      omega
    rw [over k after]
    change BitVec.ult ((((run k).lds g).read place) - ((run from').wave g i).regs.ssrc base) (BitVec.ofNat 32 expected) = true ↔ _
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, held, wanted, BitVec.toNat_ofNat, Nat.mod_eq_of_lt word,
      round_distance divides some_ small least close]
    omega

theorem round_arrive_expected : RoundArriveExpected Group waves := by
  intro r old limit addr place period next lane some_ small single value word
  obtain ⟨location, located, space, queue, address⟩ := lds_place r addr
  have address := address lane
  rw [word] at address
  obtain ⟨op, effect, lands⟩ := atom_row_lds (Group := Group) (waves := waves) r (.lds addr 0) location .lgkm
    .inc (some old) limit 0 next located queue space
  refine ⟨op, effect, fun m g i rest result allowed => ?_⟩
  obtain ⟨order, perm, memory, other, groups, values, keeps⟩ := lands m g i rest result allowed
  have order := one_turn r lane _ place single address order perm
  have on : r.exec[lane] = true := by rw [single, decide_eq_true rfl]
  rw [order, space] at memory
  have written : (m.complete g i op rest result).lds g =
      (m.lds g).write place (AtomicOp.inc.eval ((m.lds g).read place) (BitVec.ofNat 32 (period - 1)) 0) := by
    refine memory.trans ?_
    simp only [List.foldl_cons, List.foldl_nil, atomTurn, address, value]
    rfl
  refine ⟨fun total held => ⟨?_, ?_⟩, fun byte away => ?_, fun h away => groups h away, ?_, keeps⟩
  · have back : ∀ value : Word, ((m.lds g).write place value).read place = value := fun value => read_bytes _ _ _ fun k small => by
      rw [Memory.write, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    rw [written, back]
    change (if (BitVec.ofNat 32 (period - 1)).ule ((m.lds g).read place) then (0 : Word) else (m.lds g).read place + 1).toNat = _
    have bound := Nat.mod_lt total some_
    have limit' : (BitVec.ofNat 32 (period - 1)).toNat = period - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have test : (BitVec.ofNat 32 (period - 1)).ule ((m.lds g).read place) = true ↔ period - 1 ≤ total % period := by
      rw [BitVec.ule, decide_eq_true_eq, limit', held]
    split_ifs with last <;> rw [test] at last
    · have full : total % period = period - 1 := by omega
      rw [← Nat.mod_add_mod, full, Nat.sub_add_cancel some_, Nat.mod_self]
      rfl
    · have next : (total + 1) % period = total % period + 1 := by
        rw [← Nat.mod_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      rw [next, BitVec.toNat_add, held]
      exact Nat.mod_eq_of_lt (by change total % period + 1 < _; omega)
  · rw [values old rfl lane, on, ite_eq_left rfl, address, order, space]
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, not_false_eq_true, List.takeWhile_cons_of_neg,
      List.foldl_nil]
    exact held
  · rw [written, Memory.write, ite_eq_right (by omega)]
  · have := other .global (by rw [space]; decide)
    exact this

theorem round_base_expected : RoundBaseExpected := by
  intro state expected period opened count divides old
  have start := (round_total_expected state 0 opened).2.2.2.1
  rw [show state.2.count / 32 = expected by omega] at start
  obtain ⟨rounds, rfl⟩ := divides
  have rest : old % expected = BarRound.total state % expected := Nat.mod_mul_right_mod ..
  have few : BarRound.total state = state.1 * expected + state.2.warps.length := by
    unfold BarRound.total
    rw [show state.2.count / 32 = expected by omega]
  have small : state.2.warps.length < expected := by have := opened.few; omega
  rw [rest]
  simp only [old]
  rw [few, Nat.add_comm (state.1 * expected), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small, Nat.mod_mul,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt small, Nat.zero_add,
    Nat.add_sub_cancel_left, Nat.mul_comm state.1, Nat.mul_mod_mul_left]

end AMDGPU.Lowering.Rows
