import AMDGPU.Symbolic.MetaTheory.TermEval
import AMDGPU.Symbolic.Simplify.Words
import Mathlib.Tactic.Ring

/-! Every rule of `Simplify.Words` keeps the value of the operation it rewrites. -/

namespace AMDGPU.Symbolic.Simplify

open Term (bin lit)

variable {env : Env} {G : Graph} {value : Id → LaneWord}

@[simp] theorem eval_bin (op : BinOp) (a b : Term) (lane : Fin 64) :
    (bin op a b).eval env value lane = op.eval (a.eval env value lane) (b.eval env value lane) := rfl

@[simp] theorem eval_lit (n : Nat) (lane : Fin 64) :
    (lit n).eval env value lane = BitVec.ofNat 32 n := by
  simp only [lit, Term.eval, Op.eval]
  exact BitVec.eq_of_toNat_eq (by simp)

@[simp] theorem eval_ref (id : Id) : (Term.ref id).eval env value = value id := rfl

theorem constants_eval (h : G.Consistent env value) : ∀ {args : List Id} {values : List Nat},
    constants G args = some values → ∀ lane,
      args.map (fun arg => value arg lane) = values.map (BitVec.ofNat 32)
  | [], values, found, _ => by cases found; rfl
  | id :: rest, values, found, lane => by
    simp only [constants] at found
    split at found
    · cases found
    · rename_i first eq
      split at found
      · cases found
      · rename_i others eq'
        cases found
        simp only [List.map_cons, h.const eq, constants_eval h eq' lane]

theorem foldConstants_sound : Rule.Sound foldConstants := by
  intro env G value op args result h found
  unfold foldConstants at found
  split at found
  · rename_i args op
    cases ok : foldable op
    · simp [ok] at found
    · simp only [ok, Bool.cond_true] at found
      split at found
      · rename_i values eq
        cases found
        funext lane
        simp only [Term.eval, Op.eval, List.map_map, Function.comp_def, constants_eval h eq lane,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · cases found
  · cases found

theorem constantRight_sound : Rule.Sound constantRight := by
  intro env G value op args result h found
  unfold constantRight at found
  split at found
  · rename_i op a b
    cases ok : commutes op
    · simp [ok] at found
    · simp only [ok, Bool.cond_true] at found
      split at found
      · cases found
        funext lane
        have comm : op.eval [value b lane, value a lane] = op.eval [value a lane, value b lane] := by
          unfold commutes at ok
          split at ok
          · exact BitVec.add_comm _ _
          · exact BitVec.mul_comm _ _
          · exact BitVec.and_comm _ _
          · exact BitVec.or_comm _ _
          · exact BitVec.xor_comm _ _
          · simp only [LaneOp.eval, Bool.beq_comm]
          · cases ok
        exact comm
      · cases found
  · cases found

theorem sub_eq_add (x : Word) (c : Nat) :
    x - BitVec.ofNat 32 c = x + BitVec.ofNat 32 (2 ^ 32 - c % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem identities_sound : Rule.Sound identities := by
  intro env G value op args result h found
  unfold identities at found
  split at found
  · rename_i op a b
    split at found
    · cases found
    · rename_i c eq
      have hb := h.const eq
      have ones (x : Word) : x &&& BitVec.ofNat 32 0xffffffff = x := by
        have : BitVec.ofNat 32 0xffffffff = BitVec.allOnes 32 := by decide
        rw [this, BitVec.and_allOnes]
      by_cases difference : op = .sub
      · subst difference
        cases found
        funext lane
        simp only [eval_bin, eval_ref, eval_lit, Op.eval, LaneOp.eval, BinOp.eval, List.map, hb,
          sub_eq_add]
      cases op <;> simp only [Bool.cond_eq_ite, beq_iff] at found <;> (try split at found)
      all_goals first
        | (exact absurd rfl difference)
        | (cases found; done)
        | (rename_i c0; subst c0; cases found; funext lane
           simp [Op.eval, LaneOp.eval, BinOp.eval, hb, ones])
        | (split at found
           · rename_i c0; subst c0; cases found; funext lane
             simp [Op.eval, LaneOp.eval, BinOp.eval, hb]
           · cases found)
  · cases found

theorem withConstant_eval (h : G.Consistent env value) {id : Id} {op : BinOp} {x : Id} {d : Nat}
    (found : withConstant? G id = some (op, x, d)) :
    value id = fun lane => op.eval (value x lane) (BitVec.ofNat 32 d) := by
  unfold withConstant? at found
  split at found
  · rename_i op x y eq
    split at found
    · rename_i d eq'
      cases found
      rw [h _ _ eq]
      funext lane
      simp [Op.eval, LaneOp.eval, h.const eq']
    · cases found
  · cases found

theorem shift_amount {c : Nat} (small : c < 32) : (BitVec.ofNat 32 c).toNat % 32 = c := by
  rw [BitVec.toNat_ofNat]; omega

theorem shl_add (x : Word) (d c : Nat) :
    (x + BitVec.ofNat 32 d) <<< c = x <<< c + BitVec.ofNat 32 (d <<< c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [← Nat.add_mod, ← Nat.add_mul, Nat.mod_mul_mod, Nat.mul_mod, Nat.add_mod_mod, ← Nat.mul_mod]

theorem chain_eval {outer inner : BinOp} {x : Id} {d c : Nat} {result : Term}
    (found : chain outer inner x d c = some result) (lane : Fin 64) :
    result.eval env value lane =
      outer.eval (inner.eval (value x lane) (BitVec.ofNat 32 d)) (BitVec.ofNat 32 c) := by
  unfold chain at found
  split at found
  all_goals try simp only [Bool.cond_eq_ite, blt_iff] at found
  all_goals try split at found
  all_goals cases found
  · simp [BinOp.eval, BitVec.ofNat_add, BitVec.add_assoc]
  · simp [BinOp.eval, BitVec.ofNat_mul, BitVec.mul_assoc]
  · simp [BinOp.eval, BitVec.ofNat_and, BitVec.and_assoc]
  · simp [BinOp.eval, BitVec.ofNat_or, BitVec.or_assoc]
  · rename_i small
    simp only [eval_bin, eval_ref, eval_lit, BinOp.eval]
    rw [shift_amount small, shift_amount (by omega), shift_amount (by omega), BitVec.shiftLeft_add]
  · rename_i small
    simp only [eval_bin, eval_ref, eval_lit, BinOp.eval]
    rw [shift_amount small, shift_amount (by omega), shift_amount (by omega),
      BitVec.shiftRight_add]
  · rename_i small
    simp only [eval_bin, eval_ref, eval_lit, BinOp.eval]
    rw [shift_amount small, shl_add]
  · simp [BinOp.eval, BitVec.ofNat_mul, BitVec.add_mul]

theorem chainConstants_sound : Rule.Sound chainConstants := by
  intro env G value op args result h found
  unfold chainConstants at found
  split at found
  · rename_i outer a b
    split at found
    · rename_i c inner x d eq eq'
      funext lane
      rw [chain_eval found lane]
      simp [Op.eval, LaneOp.eval, h.const eq, withConstant_eval h eq']
    · cases found
  · cases found

theorem constantLast_sound : Rule.Sound constantLast := by
  intro env G value op args result h found
  unfold constantLast at found
  split at found
  · rename_i a b
    split at found
    · cases found
    · split at found
      · rename_i x d eq
        cases found
        funext lane
        simp only [eval_bin, eval_ref, eval_lit, Op.eval, LaneOp.eval, BinOp.eval, List.map,
          withConstant_eval h eq]
        ac_rfl
      · split at found
        · rename_i y d eq
          cases found
          funext lane
          simp only [eval_bin, eval_ref, eval_lit, Op.eval, LaneOp.eval, BinOp.eval, List.map,
            withConstant_eval h eq]
          ac_rfl
        · cases found
  · cases found

theorem isFlag_eval (h : G.Consistent env value) {id : Id} (found : isFlag G id = true)
    (lane : Fin 64) : ∃ b, value id lane = flag b := by
  have zeroFlag : (0 : Word) = flag false := rfl
  unfold isFlag at found
  split at found
  all_goals first
    | (cases found; done)
    | (rename_i args eq; rw [h _ _ eq]; simp only [Op.eval]
       first
         | (unfold LaneOp.eval; split <;> first | exact ⟨_, rfl⟩ | simp_all)
         | (rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
              first | exact ⟨_, rfl⟩ | exact ⟨false, rfl⟩))

theorem flag_ne_zero (b : Bool) : (flag b != 0) = b := by cases b <;> rfl

theorem conditions_sound : Rule.Sound conditions := by
  intro env G value op args result h found
  unfold conditions at found
  split at found
  · rename_i a
    cases ok : isFlag G a
    · simp [ok] at found
    · simp only [ok, Bool.cond_true, Option.some.injEq] at found
      subst found
      funext lane
      obtain ⟨b, eq⟩ := isFlag_eval h ok lane
      simp only [eval_ref, Op.eval, LaneOp.eval, List.map, eq, flag_ne_zero]
  · rename_i c a b
    simp only [Bool.cond_eq_ite, beq_iff] at found
    split at found
    · rename_i same
      subst same
      cases found
      funext lane
      simp [Op.eval, LaneOp.eval]
    · split at found
      · rename_i v eq
        have zero_iff : BitVec.ofNat 32 v = 0 ↔ v % 2 ^ 32 = 0 := by
          rw [← BitVec.toNat_inj]; simp
        split at found
        · rename_i z
          cases found
          funext lane
          simp only [Op.eval, LaneOp.eval, List.map, h.const eq, eval_ref, zero_iff.mpr z, ite_true]
        · rename_i z
          cases found
          funext lane
          simp only [Op.eval, LaneOp.eval, List.map, h.const eq, eval_ref, mt zero_iff.mp z,
            ite_false]
      · split at found
        · rename_i ha hb
          split at found
          · rename_i ok
            cases found
            funext lane
            obtain ⟨b, eq⟩ := isFlag_eval h ok lane
            cases b <;> simp [Op.eval, LaneOp.eval, h.const ha, h.const hb, eq, flag]
          · cases found
        · cases found
  · cases found

theorem getLsbD_pair (low high : Word) (i : Nat) :
    (pair low high).getLsbD i = if i < 32 then low.getLsbD i else high.getLsbD (i - 32) := by
  unfold pair
  rw [show (high ++ low : BitVec 64) = (high ++ low : BitVec (32 + 32)) from rfl,
    BitVec.getLsbD_append]

theorem toNat_pair (low high : Word) :
    (pair low high).toNat = 2 ^ 32 * high.toNat + low.toNat := by
  unfold pair
  rw [show (high ++ low : BitVec 64) = (high ++ low : BitVec (32 + 32)) from rfl,
    BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt low.isLt]

theorem getLsbD_half (high : Bool) (x : BitVec 64) (i : Nat) :
    (half high x).getLsbD i = (decide (i < 32) && x.getLsbD ((if high then 32 else 0) + i)) := by
  unfold half
  rw [BitVec.getLsbD_extractLsb']

theorem half_pair (high : Bool) (a0 a1 : Word) :
    half high (pair a0 a1) = if high then a1 else a0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases high <;> simp only [getLsbD_half, getLsbD_pair, hi, decide_true, Bool.true_and,
    Bool.false_eq_true, ite_true, ite_false, Nat.zero_add, Nat.add_sub_cancel_left,
    show ¬32 + i < 32 by omega]

theorem shift_amount64 {c : Nat} (small : c < 64) (b : Word) :
    (pair (BitVec.ofNat 32 c) b).toNat % 64 = c := by
  rw [toNat_pair, BitVec.toNat_ofNat]; omega

theorem toNat_half (high : Bool) (x : BitVec 64) :
    (half high x).toNat = x.toNat / (if high then 2 ^ 32 else 1) % 2 ^ 32 := by
  unfold half
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  cases high <;> rfl

theorem half_add_low (a0 a1 b0 b1 : Word) :
    half false (pair a0 a1 + pair b0 b1) = a0 + b0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [toNat_half, BitVec.toNat_add, toNat_pair, Bool.false_eq_true, ite_false]
  omega

theorem half_add_high (a0 a1 b1 : Word) :
    half true (pair a0 a1 + pair (BitVec.ofNat 32 0) b1) = a1 + b1 := by
  apply BitVec.eq_of_toNat_eq
  have := a0.isLt
  simp only [toNat_half, BitVec.toNat_add, toNat_pair, ite_true, BitVec.toNat_ofNat]
  omega

theorem half_shl_low {c : Nat} (small : c < 32) (a0 a1 : Word) :
    half false (pair a0 a1 <<< c) = a0 <<< c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_half, BitVec.getLsbD_shiftLeft, getLsbD_pair, Bool.false_eq_true, ite_false,
    Nat.zero_add, hi, show i < 64 by omega, show i - c < 32 by omega, decide_true, Bool.true_and,
    ite_true]

theorem half_shl_high {c : Nat} (big : 32 ≤ c) (small : c < 64) (a0 a1 : Word) :
    half true (pair a0 a1 <<< c) = a0 <<< (c - 32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_half, BitVec.getLsbD_shiftLeft, getLsbD_pair, ite_true, hi,
    show 32 + i < 64 by omega, decide_true, Bool.true_and,
    show 32 + i - c = i - (c - 32) by omega, show 32 + i < c ↔ i < c - 32 by omega]
  rw [ite_eq_left (by omega)]

theorem half_shl_zero {c : Nat} (big : 32 ≤ c) (a0 a1 : Word) :
    half false (pair a0 a1 <<< c) = BitVec.ofNat 32 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_half, BitVec.getLsbD_shiftLeft, Bool.false_eq_true, ite_false, Nat.zero_add,
    show i < c by omega, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
  exact BitVec.getLsbD_zero.symm

theorem half_shr_high {c : Nat} (small : c < 32) (a0 a1 : Word) :
    half true (pair a0 a1 >>> c) = a1 >>> c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_half, BitVec.getLsbD_ushiftRight, getLsbD_pair, ite_true, hi, decide_true,
    Bool.true_and]
  rw [ite_eq_right (by omega), show c + (32 + i) - 32 = c + i by omega]

theorem half_shr_low {c : Nat} (big : 32 ≤ c) (a0 a1 : Word) :
    half false (pair a0 a1 >>> c) = a1 >>> (c - 32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_half, BitVec.getLsbD_ushiftRight, getLsbD_pair, Bool.false_eq_true, ite_false,
    Nat.zero_add, hi, decide_true, Bool.true_and]
  rw [ite_eq_right (by omega), show c + i - 32 = c - 32 + i by omega]

theorem half_shr_zero {c : Nat} (big : 32 ≤ c) (a0 a1 : Word) :
    half true (pair a0 a1 >>> c) = BitVec.ofNat 32 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_half, BitVec.getLsbD_ushiftRight, getLsbD_pair, ite_true, hi, decide_true,
    Bool.true_and]
  rw [ite_eq_right (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
  exact BitVec.getLsbD_zero.symm

theorem carry_kept {op : SOp2} (keeps : keepsCarry op = true) (a b : Word) (scc : Bool) :
    op.carry a b scc = scc := by
  cases op <;> first | rfl | cases keeps

theorem carry_unread {op : SOp2} (free : keepsCarry op = false) (a b : Word) (scc scc' : Bool) :
    op.carry a b scc = op.carry a b scc' := by
  cases op <;> first | rfl | cases free

theorem constantCarry_sound : Rule.Sound constantCarry := by
  intro env G value op args result h found
  unfold constantCarry at found
  split at found
  · rename_i op a b scc
    cases keeps : keepsCarry op
    · simp only [keeps, Bool.cond_false] at found
      split at found
      · rename_i x y first second
        cases found
        funext lane
        simp only [Term.eval, Op.eval, List.map, LaneOp.eval, h.const first, h.const second,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact congrArg _ (carry_unread keeps ..)
      · cases found
    · simp only [keeps, Bool.cond_true] at found
      split at found
      · rename_i c known
        cases found
        funext lane
        simp only [Term.eval, Op.eval, List.map, LaneOp.eval, h.const known, carry_kept keeps,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · cases found
  · cases found

theorem splitWide_sound : Rule.Sound splitWide := by
  intro env G value op args result h found
  unfold splitWide at found
  split at found
  · rename_i high a0 a1 b0 b1
    split at found
    · cases found
      funext lane
      exact (half_add_low ..).symm
    · split at found
      · rename_i eq
        cases found
        funext lane
        simp only [eval_bin, eval_ref, Op.eval, LaneOp.eval, List.map, WideOp.eval, h.const eq]
        exact (half_add_high ..).symm
      · cases found
  all_goals try (rename_i high a0 a1 b0 b1; split at found)
  all_goals try contradiction
  all_goals
    rename_i c eq
    simp only [Bool.cond_eq_ite, beq_iff, blt_iff] at found
    repeat' split at found
  all_goals try contradiction
  all_goals
    cases found
    funext lane
    simp only [eval_bin, eval_ref, eval_lit, Op.eval, LaneOp.eval, List.map, WideOp.eval,
      BinOp.eval, h.const eq, shift_amount64 (show c < 64 by omega)]
  · subst c; simp only [BitVec.shiftLeft_zero, half_pair, *, ite_true]
  · subst c; simp only [BitVec.shiftLeft_zero, half_pair, *, Bool.false_eq_true, ite_false]
  · rename_i small up
    rw [Bool.eq_false_iff.mpr up, half_shl_low small, shift_amount small]
  · rename_i big small up
    rw [up, half_shl_high (by omega) small, shift_amount (by omega)]
  · rename_i big small up
    rw [Bool.eq_false_iff.mpr up, half_shl_zero (by omega)]
  · subst c; simp only [BitVec.ushiftRight_zero, half_pair, *, ite_true]
  · subst c; simp only [BitVec.ushiftRight_zero, half_pair, *, Bool.false_eq_true, ite_false]
  · rename_i small up
    rw [up, half_shr_high small, shift_amount small]
  · rename_i big small up
    rw [up, half_shr_zero (by omega)]
  · rename_i big small up
    rw [Bool.eq_false_iff.mpr up, half_shr_low (by omega), shift_amount (by omega)]

theorem wordRules_sound (op : LaneOp) : ∀ rule ∈ wordRules op, rule.Sound := by
  intro rule member
  unfold wordRules at member
  simp only [Bool.cond_eq_ite] at member
  repeat' split at member
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals
    rcases member with rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact foldConstants_sound | exact constantRight_sound | exact identities_sound
      | exact chainConstants_sound | exact constantLast_sound | exact conditions_sound
      | exact splitWide_sound | exact constantCarry_sound

end AMDGPU.Symbolic.Simplify
