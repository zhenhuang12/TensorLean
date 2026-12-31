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
    simp [lt, bit]
  · rename_i ge
    have h1 : lane.val - 32 < 32 := by omega
    have h2 : 32 + (lane.val - 32) = lane.val := by omega
    simp only [h1, decide_true, Bool.true_and, ite_true, h2]
    exact bit

theorem flag_and (a b : Bool) : flag a &&& flag b = flag (a && b) := by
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
  · rename_i a b a' b' ha hb
    cases found
    rw [h _ _ ha, h _ _ hb]
    simp only [Term.eval, Op.eval, List.map, LaneOp.eval, BinOp.eval, flag_and, maskOf_half,
      BitVec.getLsbD_and]
    split <;> rfl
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
      rw [ite_eq_left (allLanes_eval h all lane _)]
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
    · rename_i uniform
      cases found
      funext lane
      exact uniformLeaf_eval h uniform _ _
    · cases found
  · rename_i k a
    simp only [Bool.cond_eq_ite] at found
    split at found
    · rename_i uniform
      cases found
      funext lane
      exact uniformLeaf_eval h uniform _ _
    · split at found
      · rename_i eq
        cases found
        funext lane
        simp only [Term.eval, Op.eval, List.map, h _ _ eq]
      · rename_i op x y eq
        cases found
        funext lane
        simp only [Term.eval, Op.eval, List.map, h _ _ eq]
      · cases found
  · cases found

end AMDGPU.Symbolic.Simplify
