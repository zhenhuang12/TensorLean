import AMDGPU.Symbolic.MetaTheory.WordRules
import AMDGPU.Symbolic.Simplify.Lanes

/-! The rules for lane masks and lane exchange keep the value of the operation they rewrite. -/

namespace AMDGPU.Symbolic.Simplify

variable {env : Env} {G : Graph} {value : Id → LaneWord}

theorem maskOf_get (low high : Word) (lane : Fin 64) :
    (maskOf low high)[lane] = (pair low high).getLsbD lane := by
  simp [maskOf]

/-- The lane's bit, read from the half that holds it. -/
theorem maskOf_half (low high : Word) (lane : Fin 64) : (maskOf low high)[lane] =
    if lane.val < 32 then low.getLsbD lane else high.getLsbD (lane - 32) := by
  rw [maskOf_get, getLsbD_pair]

theorem maskOf_ones (lane : Fin 64) :
    (maskOf (BitVec.ofNat 32 0xffffffff) (BitVec.ofNat 32 0xffffffff))[lane] = true := by
  rw [maskOf_get]
  revert lane
  decide

theorem allLanes_eval (h : G.Consistent env value) {low high : Id}
    (found : allLanes G low high = true) (lane lane' : Fin 64) :
    (maskOf (value low lane) (value high lane))[lane'] = true := by
  unfold allLanes at found
  split at found
  · rename_i a b ha hb
    simp only [Bool.and_eq_true, beq_iff] at found
    rw [h.const ha, h.const hb, found.1, found.2]
    exact maskOf_ones lane'
  · cases found

theorem mask_halves (condition : Fin 64 → Bool) (lane : Fin 64) :
    (maskOf (half false (BitVec.ofFnLE condition)) (half true (BitVec.ofFnLE condition)))[lane] =
      condition lane := by
  have bit : (BitVec.ofFnLE condition).getLsbD lane = condition lane := by simp
  rw [maskOf_half, getLsbD_half, getLsbD_half]
  split
  · rename_i lt
    simp [lt]
  · rename_i ge
    have h1 : lane.val - 32 < 32 := by omega
    have h2 : 32 + (lane.val - 32) = lane.val := by omega
    simp only [h1, decide_true, Bool.true_and, ite_true, h2]
    exact bit

theorem flag_and (a b : Bool) : flag a &&& flag b = flag (a && b) := by
  cases a <;> cases b <;> rfl

theorem flag_or (a b : Bool) : flag a ||| flag b = flag (a || b) := by
  cases a <;> cases b <;> rfl

theorem flag_xor (a b : Bool) : flag a ^^^ flag b = flag (a ^^ b) := by
  cases a <;> cases b <;> rfl

theorem maskBit_eval (h : G.Consistent env value) {low high : Id} {result : Term}
    (found : maskBit G low high = some result) (lane : Fin 64) : result.eval env value lane =
      flag (maskOf (value low lane) (value high lane))[lane] := by
  unfold maskBit at found
  split at found
  · rename_i a b ha hb
    rw [h _ _ ha, h _ _ hb]
    simp only [Bool.cond_eq_ite, Bool.and_eq_true, beq_iff] at found
    split at found
    · rename_i ones
      cases found
      simp only [Op.eval, List.map, ones.1, ones.2, maskOf_ones]
      rfl
    · split at found
      · rename_i zeros
        cases found
        simp only [Op.eval, List.map, zeros.1, zeros.2, maskOf_half]
        have (i : Nat) : (BitVec.ofNat 32 0).getLsbD i = false := BitVec.getLsbD_zero
        simp only [this, ite_self]
        rfl
      · cases found
  · rename_i a b ha hb
    simp only [Bool.cond_eq_ite, beq_iff] at found
    split at found
    · rename_i same
      subst same
      cases found
      rw [h _ _ ha, h _ _ hb]
      simp only [Op.eval, List.map, mask_halves]
      rfl
    · cases found
  · rename_i op a b op' a' b' ha hb
    simp only [Bool.cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq] at found
    split at found
    · rename_i ok
      obtain ⟨bits, rfl⟩ := ok
      cases found
      rw [h _ _ ha, h _ _ hb]
      cases op <;> first
        | (cases bits; done)
        | (simp only [Term.eval, Op.eval, List.map, LaneOp.eval, BinOp.eval, flag_and, flag_or,
            flag_xor, maskOf_half, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]
           split <;> rfl)
    · cases found
  · rename_i c a b c' a' b' ha hb
    simp only [Bool.cond_eq_ite, beq_iff] at found
    split at found
    · rename_i same
      subst same
      cases found
      rw [h _ _ ha, h _ _ hb]
      simp only [Term.eval, Op.eval, List.map, LaneOp.eval]
      split <;> rfl
    · cases found
  · cases found

theorem uniformLeaf_eval (h : G.Consistent env value) {id : Id} (found : uniformLeaf G id = true)
    (lane lane' : Fin 64) : value id lane = value id lane' := by
  unfold uniformLeaf at found
  split at found
  all_goals first
    | (rename_i eq; rw [h _ _ eq]; rfl)
    | cases found

theorem uniform_eval (h : G.Consistent env value) : ∀ (depth : Nat) {id : Id},
    uniform G depth id = true → ∀ lane lane' : Fin 64, value id lane = value id lane' := by
  intro depth
  induction depth with
  | zero => intro id found; exact uniformLeaf_eval h found
  | succ depth ih =>
    intro id found lane lane'
    unfold uniform at found
    rw [Bool.or_eq_true] at found
    rcases found with found | found
    · exact uniformLeaf_eval h found lane lane'
    · split at found
      · rename_i op args eq
        rw [h _ _ eq]
        simp only [Op.eval, List.map_map]
        refine congrArg op.eval (List.map_congr_left fun arg member => ?_)
        exact ih (List.all_eq_true.mp found arg member) lane lane'
      · cases found

theorem laneSource_eval (h : G.Consistent env value) (k : Fin 64) : ∀ (fuel : Nat) (id : Id),
    value (laneSource G k fuel id) k = value id k := by
  intro fuel
  induction fuel with
  | zero => intro id; rfl
  | succ fuel ih =>
    intro id
    unfold laneSource
    split
    · rename_i condition new old eq
      split
      · rename_i lane index eq'
        split
        · rename_i written isLane isConst
          have here : value condition k = flag (BitVec.ofNat 32 k.val == BitVec.ofNat 32 written) := by
            rw [h _ _ eq']
            simp only [Op.eval, List.map, LaneOp.eval, h _ _ isLane, h.const isConst]
          have same : (BitVec.ofNat 32 k.val == BitVec.ofNat 32 written) =
              (written % 2 ^ 32).beq k := by
            have := k.isLt
            rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
              BitVec.toNat_ofNat]
            omega
          rw [h _ _ eq]
          simp only [Op.eval, List.map, LaneOp.eval, here, same]
          cases (written % 2 ^ 32).beq k
          · exact ih old
          · rfl
        · rfl
      · rfl
    · rfl

theorem find_first {p : Fin 64 → Bool} (first : p 0 = true) :
    ((List.finRange 64).find? p).getD 0 = 0 := by
  rw [List.finRange_succ, List.find?_cons_of_pos first]
  rfl

theorem acrossLanes_sound : Rule.Sound acrossLanes := by
  intro env G value op args result h found
  unfold acrossLanes at found
  split at found
  · funext lane
    exact maskBit_eval h found lane
  · rename_i select low high a
    simp only [Bool.cond_eq_ite] at found
    split at found
    · rename_i all
      cases found
      funext lane
      simp only [Term.eval, Op.eval, List.map]
      simp only [allLanes_eval h all lane _, Bool.and_true]
    · cases found
  · rename_i low high a
    simp only [Bool.cond_eq_ite] at found
    split at found
    · rename_i all
      cases found
      funext lane
      have first : firstActive (maskOf (value low lane) (value high lane)) = 0 :=
        find_first (allLanes_eval h all lane 0)
      simp only [Term.eval, Op.eval, List.map, first]
    · cases found
  · rename_i select a
    simp only [Bool.cond_eq_ite] at found
    split at found
    · rename_i same
      obtain ⟨every, same⟩ := Bool.and_eq_true_iff.mp same
      cases found
      funext lane
      have inside : select.inRange lane = true := by cases select <;> first | rfl | cases every
      simp only [Term.eval, Op.eval, List.map, inside, ite_true]
      exact uniform_eval h 3 same _ _
    · cases found
  · rename_i index a
    split at found
    · rename_i n eq
      cases found
      funext lane
      simp only [Term.eval, Op.eval, List.map, h.const eq, BitVec.toNat_ofNat]
    · simp only [Bool.cond_eq_ite] at found
      split at found
      · rename_i same
        cases found
        funext lane
        exact uniform_eval h 3 same _ _
      · cases found
  · rename_i k a
    have source := laneSource_eval h k laneWrites a
    simp only [Bool.cond_eq_ite] at found
    split at found
    · rename_i same
      cases found
      funext lane
      exact (uniform_eval h 3 same _ _).trans source
    · split at found
      · rename_i eq
        cases found
        funext lane
        simp only [Term.eval, Op.eval, List.map, ← source, h _ _ eq]
      · rename_i op x y eq
        cases found
        funext lane
        simp only [Term.eval, Op.eval, List.map, ← source, h _ _ eq]
      · split at found
        · cases found
        · cases found
          funext lane
          simp only [Term.eval, Op.eval, List.map, source]
  · cases found

end AMDGPU.Symbolic.Simplify
