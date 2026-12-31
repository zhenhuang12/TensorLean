import AMDGPU.Lowering.Instr.CollectiveSpec
import AMDGPU.Lowering.Instr.Integer
import Mathlib.Data.List.Perm.Basic

namespace AMDGPU.Lowering.Rows

theorem keeps_sand64 (r : Regs) (dst : Nat) (value : BitVec 64) (flag : Bool) :
    Keeps r (r.setAll (writeS64 dst value ++ [.scc flag])) [] [dst, dst + 1] := by
  refine ⟨fun _ _ => rfl, fun index outside => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  simp [writeS64, outside]

theorem pair_sand64 (r : Regs) (dst : Nat) (value : BitVec 64) (flag : Bool) :
    (r.setAll (writeS64 dst value ++ [.scc flag])).pair dst = value := by
  simp [writeS64, Regs.pair, writeS64_pair]

theorem exec_get (r : Regs) (lane : Fin 64) : r.exec[lane] = (r.pair execReg).getLsbD lane := by
  simp [Regs.exec]

theorem pred_and_expected : PredAndExpected := by
  intro dst a b r
  refine ⟨_, run_single fun _ => rfl, fun lane => ?_, keeps_sand64 ..⟩
  rw [pair_sand64, BitVec.getLsbD_and]

theorem ballot_expected : BallotExpected := by
  intro dst p r
  refine ⟨_, run_single fun _ => rfl, fun lane => ?_, keeps_sand64 ..⟩
  rw [pair_sand64, BitVec.getLsbD_and, exec_get]
  rfl

/-! ### Votes -/

theorem Keeps.exec {r r' : Regs} {vregs : List Nat} (keeps : Keeps r r' vregs []) :
    r'.exec = r.exec := by
  simp [Regs.exec, Regs.pair, keeps.2]

theorem Keeps.trans {r r' r'' : Regs} {vregs sregs : List Nat} (left : Keeps r r' vregs sregs)
    (right : Keeps r' r'' vregs sregs) : Keeps r r'' vregs sregs :=
  ⟨fun index outside => (right.1 index outside).trans (left.1 index outside),
    fun index outside => (right.2 index outside).trans (left.2 index outside)⟩

/-- Two register pairs share no register. -/
def PairsApart (a b : Nat) : Prop := a + 1 < b ∨ b + 1 < a

theorem Keeps.pair {r r' : Regs} {dst low : Nat} (keeps : Keeps r r' [] [dst, dst + 1])
    (apart : PairsApart dst low) : r'.pair low = r.pair low := by
  unfold PairsApart at apart
  simp only [Regs.pair]
  rw [keeps.2 low (by simp; omega), keeps.2 (low + 1) (by simp; omega)]

theorem Keeps.ssrc64 {r r' : Regs} {dst : Nat} (keeps : Keeps r r' [] [dst, dst + 1])
    {source : SSrc64} (apart : ∀ low : Nat, source = .reg low → PairsApart dst low) :
    r'.ssrc64 source = r.ssrc64 source := by
  cases source with
  | reg low => exact keeps.pair (apart low rfl)
  | lit => rfl

theorem and_step (r : Regs) (dst : Nat) (a b : SSrc64) :
    ∃ r', Run [.sand64 dst a b] r r' ∧ r'.pair dst = r.ssrc64 a &&& r.ssrc64 b ∧
      r'.scc = (r.ssrc64 a &&& r.ssrc64 b != 0) ∧ Keeps r r' [] [dst, dst + 1] :=
  ⟨_, run_single fun _ => rfl, pair_sand64 .., rfl, keeps_sand64 ..⟩

theorem select_step (r : Regs) (dst : Nat) (a b : SSrc64) :
    ∃ r', Run [.scselect64 dst a b] r r' ∧
      r'.pair dst = (if r.scc then r.ssrc64 a else r.ssrc64 b) ∧
      r'.scc = r.scc ∧ Keeps r r' [] [dst, dst + 1] :=
  ⟨_, run_single fun _ => rfl, pair_setAll_writeS64 .., rfl, keeps_writeS64 ..⟩

theorem compare_step (r : Regs) (a b : Nat) :
    Run [.scmpEqU32 (.reg a) (.reg b)] r { r with scc := r.sgpr a == r.sgpr b } :=
  run_single (writes := [.scc (r.sgpr a == r.sgpr b)]) fun _ => rfl

theorem pair_eq_iff (r : Regs) (a b : SReg) :
    r.pair a = r.pair b ↔ r.sgpr a = r.sgpr b ∧ r.sgpr (a + 1) = r.sgpr (b + 1) := by
  constructor
  · intro same
    have low := congrArg (BitVec.extractLsb' 0 32) same
    have high := congrArg (BitVec.extractLsb' 32 32) same
    simp only [Regs.pair, append_low, append_high] at low high
    exact ⟨low, high⟩
  · rintro ⟨low, high⟩
    simp only [Regs.pair, low, high]

theorem and_eq_iff (p mask : BitVec 64) : p &&& mask = mask ↔
    ∀ lane : Fin 64, mask.getLsbD lane = true → p.getLsbD lane = true := by
  constructor
  · intro same lane member
    have := congrArg (·.getLsbD lane.val) same
    simp only [BitVec.getLsbD_and, member, Bool.and_true] at this
    exact this
  · intro holds
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    have := holds ⟨i, bound⟩
    simp only [BitVec.getLsbD_and] at this ⊢
    cases member : mask.getLsbD i <;> simp_all

theorem zero_bit (i : Nat) : (0 : BitVec 64).getLsbD i = false := BitVec.getLsbD_zero

theorem and_ne_zero_iff (p mask : BitVec 64) : p &&& mask ≠ 0 ↔
    ∃ lane : Fin 64, mask.getLsbD lane = true ∧ p.getLsbD lane = true := by
  constructor
  · intro nonzero
    by_contra none
    refine nonzero (BitVec.eq_of_getLsbD_eq fun i bound => ?_)
    rw [BitVec.getLsbD_and]
    cases member : mask.getLsbD i with
    | false => rw [Bool.and_false, zero_bit]
    | true =>
      cases holds : p.getLsbD i with
      | false => rw [Bool.false_and, zero_bit]
      | true => exact absurd ⟨⟨i, bound⟩, member, holds⟩ none
  · rintro ⟨lane, member, holds⟩ zero
    have cleared : (p &&& mask).getLsbD lane = false := by rw [zero, zero_bit]
    rw [BitVec.getLsbD_and, member, holds] at cleared
    cases cleared

theorem allOnes_lane (lane : Fin 64) : (BitVec.allOnes 64).getLsbD lane = true := by
  rw [BitVec.getLsbD_allOnes, decide_eq_true lane.isLt]

theorem zero_lane (lane : Fin 64) : (0 : BitVec 64).getLsbD lane ≠ true := by
  rw [zero_bit]
  exact Bool.false_ne_true

theorem all_or_none (flag : Bool) (lane : Fin 64) :
    ((if flag then BitVec.allOnes 64 else 0 : BitVec 64).getLsbD lane = true) ↔ flag = true := by
  cases flag
  · exact iff_of_false (zero_lane lane) Bool.false_ne_true
  · exact iff_of_true (allOnes_lane lane) rfl

/-- Keeping one pair, then the other, keeps all other registers. -/
theorem keeps_both {r r' r'' : Regs} {a b : Nat} (left : Keeps r r' [] [a, a + 1])
    (right : Keeps r' r'' [] [b, b + 1]) : Keeps r r'' [] [b, b + 1, a, a + 1] := by
  refine ⟨fun index outside => (right.1 index outside).trans (left.1 index outside),
    fun index outside => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  rw [right.2 index (by simp [outside]), left.2 index (by simp [outside])]

theorem vote_any_run (dst temp : Nat) (p : SSrc64) (r : Regs) :
    Votes (voteAny dst temp p) r dst temp
      (∃ lane : Fin 64, r.exec[lane] = true ∧ (r.ssrc64 p).getLsbD lane = true) := by
  obtain ⟨r₁, run₁, -, scc₁, keeps₁⟩ := and_step r temp p execMask
  obtain ⟨r₂, run₂, pair₂, -, keeps₂⟩ := select_step r₁ dst allLanes (.lit 0)
  refine ⟨r₂, run₁.append run₂, fun lane => ?_, keeps_both keeps₁ keeps₂⟩
  have value : r₂.pair dst = if r₁.scc then BitVec.allOnes 64 else 0 := pair₂
  rw [value, all_or_none, scc₁, bne_iff_ne]
  simp only [exec_get]
  exact and_ne_zero_iff _ _

/-- The result of `voteAll` and the state it leaves for a further step. -/
theorem vote_all_run (dst temp : Nat) (p : SSrc64) (r : Regs) (regs : VoteRegs dst temp p) :
    ∃ r', Run (voteAll dst temp p) r r' ∧
      r'.pair dst = (if r.ssrc64 p &&& r.pair execReg = r.pair execReg then BitVec.allOnes 64
        else 0) ∧
      Keeps r r' [] [dst, dst + 1, temp, temp + 1] := by
  obtain ⟨dstLow, tempLow, apart, -⟩ := regs
  have apartExec : PairsApart temp execReg := Or.inl tempLow
  obtain ⟨r₁, run₁, pair₁, -, keeps₁⟩ := and_step r temp p execMask
  have exec₁ : r₁.pair execReg = r.pair execReg := keeps₁.pair apartExec
  obtain ⟨r₂, run₂, pair₂, -, keeps₂⟩ :=
    select_step { r₁ with scc := r₁.sgpr temp == r₁.sgpr execReg } dst allLanes (.lit 0)
  have temp₂ : r₂.sgpr (temp + 1) = r₁.sgpr (temp + 1) := keeps₂.2 _ (by simp; omega)
  have exec₂ : r₂.sgpr (execReg + 1) = r₁.sgpr (execReg + 1) :=
    keeps₂.2 _ (by simp only [execReg] at *; simp; omega)
  obtain ⟨r₃, run₃, pair₃, -, keeps₃⟩ :=
    select_step { r₂ with scc := r₂.sgpr (temp + 1) == r₂.sgpr (execReg + 1) } dst (.reg dst) (.lit 0)
  refine ⟨r₃, run₁.append ((compare_step _ _ _).append (run₂.append ((compare_step _ _ _).append
    run₃))), ?_, keeps_both keeps₁ (Keeps.trans (r' := r₂) keeps₂ keeps₃)⟩
  have ballot : r.ssrc64 p &&& r.pair execReg = r₁.pair temp := pair₁.symm
  rw [ballot, ← exec₁]
  simp only [pair_eq_iff]
  have selected : r₃.pair dst =
      if (r₂.sgpr (temp + 1) == r₂.sgpr (execReg + 1)) = true then r₂.pair dst else 0 := pair₃
  have first : r₂.pair dst =
      if (r₁.sgpr temp == r₁.sgpr execReg) = true then BitVec.allOnes 64 else 0 := pair₂
  rw [selected, first, temp₂, exec₂]
  simp only [beq_iff_eq]
  by_cases low : r₁.sgpr temp = r₁.sgpr execReg <;>
    by_cases high : r₁.sgpr (temp + 1) = r₁.sgpr (execReg + 1) <;> simp [low, high]

theorem vote_expected : VoteExpected := by
  intro dst temp p r regs holds member
  refine ⟨vote_any_run dst temp p r, ?_, ?_⟩
  · obtain ⟨r', run, pair, keeps⟩ := vote_all_run dst temp p r regs
    refine ⟨r', run, fun lane => ?_, keeps⟩
    have value : r'.pair dst = if decide (r.ssrc64 p &&& r.pair execReg = r.pair execReg) = true
      then BitVec.allOnes 64 else 0 := by simpa using pair
    rw [value, all_or_none, decide_eq_true_iff, and_eq_iff]
    simp only [member, holds, exec_get]
  · obtain ⟨r₁, run₁, pair₁, keeps₁⟩ := vote_all_run dst temp p r regs
    obtain ⟨dstLow, tempLow, apart, source⟩ := regs
    have execLow : execReg = 126 := rfl
    have source₁ : r₁.ssrc64 p = r.ssrc64 p := by
      cases p with
      | lit => rfl
      | reg low =>
        have := source low rfl
        simp only [Regs.ssrc64, Regs.pair]
        rw [keeps₁.2 low (by simp; omega), keeps₁.2 (low + 1) (by simp; omega)]
    have exec₁ : r₁.pair execReg = r.pair execReg := by
      simp only [Regs.pair]
      rw [keeps₁.2 execReg (by simp; omega), keeps₁.2 (execReg + 1) (by simp; omega)]
    obtain ⟨r₂, run₂, -, scc₂, keeps₂⟩ := and_step r₁ temp p execMask
    obtain ⟨r₃, run₃, pair₃, -, keeps₃⟩ := select_step r₂ dst (.reg dst) allLanes
    refine ⟨r₃, run₁.append (run₂.append run₃), fun lane => ?_,
      keeps₁.trans (keeps_both keeps₂ keeps₃)⟩
    have dst₂ : r₂.pair dst = r₁.pair dst := keeps₂.pair (Or.symm apart)
    have selected : r₃.pair dst = if r₂.scc = true then r₂.pair dst else BitVec.allOnes 64 := pair₃
    have flag : r₂.scc = (r₁.ssrc64 p &&& r₁.pair execReg != 0) := scc₂
    rw [source₁, exec₁] at flag
    have all := and_eq_iff (r.ssrc64 p) (r.pair execReg)
    have any := and_ne_zero_iff (r.ssrc64 p) (r.pair execReg)
    simp only [member, holds, exec_get]
    rw [selected, dst₂, pair₁, flag, ← all]
    by_cases some : r.ssrc64 p &&& r.pair execReg = 0
    · have none : ∀ lane : Fin 64, (r.pair execReg).getLsbD lane = true →
          ¬(r.ssrc64 p).getLsbD lane = true := fun lane active truth =>
        (any.mpr ⟨lane, active, truth⟩) some
      simp only [some, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact iff_of_true (allOnes_lane lane) (Or.inr none)
    · have exists_lane := any.mp some
      have notNone : ¬∀ lane : Fin 64, (r.pair execReg).getLsbD lane = true →
          ¬(r.ssrc64 p).getLsbD lane = true := fun none =>
        let ⟨lane, active, truth⟩ := exists_lane
        none lane active truth
      have nonzero : (r.ssrc64 p &&& r.pair execReg != 0) = true := bne_iff_ne.mpr some
      rw [nonzero, ite_eq_left rfl, or_iff_left notNone]
      by_cases every : r.ssrc64 p &&& r.pair execReg = r.pair execReg
      · rw [ite_eq_left every]
        exact iff_of_true (allOnes_lane lane) every
      · rw [ite_eq_right every]
        exact iff_of_false (zero_lane lane) every

/-! ### Exchanges and reduction -/

theorem butterfly_expected : ButterflyExpected := by
  intro dst src r entry member
  have partner : ∀ lane : Fin 64, entry.2.inRange lane = true ∧
      entry.2.source lane = Fin.ofNat 64 (lane.val ^^^ entry.1) := by
    revert entry
    decide
  obtain ⟨r', run, writes, rest⟩ :=
    single_vector (instr := .movDpp dst src entry.2) (r := r) fun _ => rfl
  refine ⟨r', run, fun lane => ?_, rest⟩
  rw [writes lane]
  simp only [Regs.fetch, partner, Bool.true_and]

theorem stage_run (op : VOp2) (reg temp : Nat) (select : Dpp) (r : Regs)
    (ranged : ∀ lane, select.inRange lane = true) (distinct : temp ≠ reg)
    (full : ∀ lane : Fin 64, r.exec[lane] = true) :
    ∃ r', Run (reduceStage op reg temp select) r r' ∧
      (∀ lane : Fin 64, (r'.vgpr reg)[lane] =
        op.eval (r.vgpr reg)[lane] (r.vgpr reg)[select.source lane]) ∧
      Keeps r r' [reg, temp] [] ∧ r'.scc = r.scc := by
  refine ⟨_, .cons (fun _ => rfl) (.cons (fun _ => rfl) (.cons (fun _ => rfl) (.nil _))), ?_,
    ⟨fun index outside => ?_, fun _ _ => rfl⟩, rfl⟩
  · intro lane
    have active : ∀ (i : Nat) (bound : i < 64), r.exec[i] = true := fun i bound => full ⟨i, bound⟩
    simp [Regs.fetch, ranged, active, distinct.symm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    simp [outside]

/-- Row `row`, position `position`. -/
def cell (row : Fin 4) (position : Fin 16) : Fin 64 := ⟨row.val * 16 + position.val, by omega⟩

/-- The positions that the four exchanges bring to `position`. -/
def visited (position : Fin 16) : List (Fin 16) :=
  let one := fun p : Fin 16 => [p, p ^^^ 1]
  let two := fun p : Fin 16 => one p ++ one (p ^^^ 2)
  let three := fun p : Fin 16 => two p ++ two (p ^^^ 7)
  three position ++ three (position ^^^ 8)

theorem visited_perm : ∀ position, (visited position).Perm (List.finRange 16) := by decide

theorem source_cell : ∀ (row : Fin 4) (position : Fin 16),
    Dpp.source (.quadPerm 1 0 3 2) (cell row position) = cell row (position ^^^ 1) ∧
    Dpp.source (.quadPerm 2 3 0 1) (cell row position) = cell row (position ^^^ 2) ∧
    Dpp.source .rowHalfMirror (cell row position) = cell row (position ^^^ 7) ∧
    Dpp.source (.rowRor 8) (cell row position) = cell row (position ^^^ 8) := by decide

theorem rowLane_cell : ∀ (row : Fin 4) (position other : Fin 16),
    rowLane (cell row position) other = cell row other := by decide

theorem lane_cell : ∀ lane : Fin 64, ∃ row position, lane = cell row position := by decide

/-- The four exchanges visit every lane of a row once. -/
theorem row_fold {α : Type} (op : α → α → α) (unit : α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (comm : ∀ a b, op a b = op b a)
    (right : ∀ a, op a unit = a) (x : Fin 64 → α) (lane : Fin 64) :
    let one := fun lane => op (x lane) (x (Dpp.source (.quadPerm 1 0 3 2) lane))
    let two := fun lane => op (one lane) (one (Dpp.source (.quadPerm 2 3 0 1) lane))
    let three := fun lane => op (two lane) (two (Dpp.source .rowHalfMirror lane))
    op (three lane) (three (Dpp.source (.rowRor 8) lane)) =
      ((List.finRange 16).map fun position => x (rowLane lane position)).foldr op unit := by
  obtain ⟨row, position, rfl⟩ := lane_cell lane
  have : LeftCommutative op := ⟨fun a b c => by rw [← assoc, comm a b, assoc]⟩
  simp only [rowLane_cell]
  rw [← ((visited_perm position).map fun other => x (cell row other)).foldr_eq unit]
  simp only [visited, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, right, assoc, source_cell]

theorem reduce_row (op : VOp2) (unit : Word)
    (assoc : ∀ a b c, op.eval (op.eval a b) c = op.eval a (op.eval b c))
    (comm : ∀ a b, op.eval a b = op.eval b a) (right : ∀ a, op.eval a unit = a)
    (reg temp : Nat) (r : Regs) (distinct : temp ≠ reg)
    (full : ∀ lane : Fin 64, r.exec[lane] = true) :
    ∃ r', Run (reduceRow op reg temp) r r' ∧
      (∀ lane : Fin 64, (r'.vgpr reg)[lane] =
        ((List.finRange 16).map fun position => (r.vgpr reg)[rowLane lane position]).foldr
          op.eval unit) ∧
      Keeps r r' [reg, temp] [] ∧ r'.scc = r.scc := by
  obtain ⟨r₁, run₁, value₁, keeps₁, scc₁⟩ := stage_run op reg temp (.quadPerm 1 0 3 2) r (fun _ => rfl) distinct full
  obtain ⟨r₂, run₂, value₂, keeps₂, scc₂⟩ := stage_run op reg temp (.quadPerm 2 3 0 1) r₁ (fun _ => rfl) distinct
    (by rw [keeps₁.exec]; exact full)
  obtain ⟨r₃, run₃, value₃, keeps₃, scc₃⟩ := stage_run op reg temp .rowHalfMirror r₂ (fun _ => rfl) distinct
    (by rw [keeps₂.exec, keeps₁.exec]; exact full)
  obtain ⟨r₄, run₄, value₄, keeps₄, scc₄⟩ := stage_run op reg temp (.rowRor 8) r₃ (fun _ => rfl) distinct
    (by rw [keeps₃.exec, keeps₂.exec, keeps₁.exec]; exact full)
  refine ⟨r₄, ((run₁.append run₂).append run₃).append run₄, fun lane => ?_,
    ((keeps₁.trans keeps₂).trans keeps₃).trans keeps₄,
    scc₄.trans (scc₃.trans (scc₂.trans scc₁))⟩
  rw [← row_fold op.eval unit assoc comm right (fun lane => (r.vgpr reg)[lane]) lane]
  simp only [value₄, value₃, value₂, value₁]

theorem reduce_row_expected : ReduceRowExpected := by
  intro reg temp r distinct full entry member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact reduce_row _ _ BitVec.add_assoc BitVec.add_comm BitVec.add_zero reg temp r distinct full
  · exact reduce_row _ _ BitVec.or_assoc BitVec.or_comm (fun _ => BitVec.or_zero) reg temp r distinct
      full
  · exact reduce_row _ _ BitVec.and_assoc BitVec.and_comm (fun _ => BitVec.and_allOnes) reg temp r
      distinct full

end AMDGPU.Lowering.Rows
