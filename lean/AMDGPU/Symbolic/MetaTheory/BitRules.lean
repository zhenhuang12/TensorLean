import AMDGPU.Symbolic.MetaTheory.WordRules
import AMDGPU.Symbolic.Simplify.Bits

/-! The range and low-bit analyses are correct in every lane, and so are the rules that use them. -/

namespace AMDGPU.Symbolic.Simplify

open Term (bin)

variable {env : Env} {G : Graph} {value : Id → LaneWord}

theorem lt_two_pow_min {n k : Nat} (small : n < 2 ^ 32) (h : n < 2 ^ k) : n < 2 ^ Nat.min 32 k := by
  rcases Nat.le_total 32 k with le | le
  · rwa [show Nat.min 32 k = 32 from Nat.min_eq_left le]
  · rwa [show Nat.min 32 k = k from Nat.min_eq_right le]

theorem lt_two_pow_max {n a b : Nat} (h : n < 2 ^ a ∨ n < 2 ^ b) : n < 2 ^ Nat.max a b := by
  rcases h with h | h
  · exact h.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_max_left a b))
  · exact h.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_max_right a b))

theorem flag_lt (b : Bool) : (flag b).toNat < 2 ^ 1 := by cases b <;> decide

/-- A shift amount is below 32. -/
theorem amount_le (c : Nat) : (BitVec.ofNat 32 c).toNat % 32 ≤ c := by
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_le _ _).trans (Nat.mod_le _ _)

theorem width_sound (h : G.Consistent env value) (lane : Fin 64) : ∀ depth id,
    (value id lane).toNat < 2 ^ width G depth id := by
  intro depth
  induction depth with
  | zero => intro id; exact (value id lane).isLt
  | succ depth ih =>
    intro id
    have full : (value id lane).toNat < 2 ^ 32 := (value id lane).isLt
    unfold width
    split
    · rename_i c eq
      rw [h _ _ eq] at full ⊢
      simp only [Op.eval, List.map, BitVec.toNat_ofNat] at full ⊢
      cases zero : c.beq 0
      · refine lt_two_pow_min full ((Nat.mod_le _ _).trans_lt ?_)
        exact Nat.lt_log2_self
      · rw [beq_iff.mp zero]; simp
    · rename_i eq
      rw [h _ _ eq]
      simp only [Op.eval, List.map, BitVec.toNat_ofNat]
      have := lane.isLt
      omega
    · rename_i args eq
      rw [h _ _ eq]
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> first | exact flag_lt _ | exact flag_lt false
    · rename_i op args eq
      rw [h _ _ eq] at full ⊢
      simp only [Op.eval] at full ⊢
      split
      · rename_i op a b
        have ha := ih a
        have hb := ih b
        simp only [List.map, LaneOp.eval] at full ⊢
        cases op <;> dsimp only [BinOp.eval] at full ⊢
        · refine lt_two_pow_min full ?_
          rw [BitVec.toNat_add]
          refine (Nat.mod_le _ _).trans_lt ?_
          have := lt_two_pow_max (.inl ha : _ ∨ (value a lane).toNat < 2 ^ width G depth b)
          have := lt_two_pow_max (.inr hb : (value b lane).toNat < 2 ^ width G depth a ∨ _)
          rw [Nat.pow_succ]; omega
        · refine lt_two_pow_min full ?_
          rw [BitVec.toNat_mul, Nat.pow_add]
          exact (Nat.mod_le _ _).trans_lt (Nat.mul_lt_mul'' ha hb)
        · rw [BitVec.toNat_and]
          rcases Nat.le_total (width G depth a) (width G depth b) with le | le
          · rw [show Nat.min (width G depth a) (width G depth b) = _ from Nat.min_eq_left le]
            exact Nat.and_le_left.trans_lt ha
          · rw [show Nat.min (width G depth a) (width G depth b) = _ from Nat.min_eq_right le]
            exact Nat.and_le_right.trans_lt hb
        · rw [BitVec.toNat_or]
          exact Nat.or_lt_two_pow (lt_two_pow_max (.inl ha)) (lt_two_pow_max (.inr hb))
        · split
          · rename_i c eq'
            refine lt_two_pow_min full ?_
            rw [h.const eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_add]
            refine (Nat.mod_le _ _).trans_lt ?_
            exact (Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _)).trans_le
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (amount_le c)))
          · exact full
        · split
          · rename_i c eq'
            cases small : c.blt 32
            · exact full
            · have small := blt_iff.mp small
              rw [Bool.cond_true, h.const eq', shift_amount small, BitVec.toNat_ushiftRight,
                Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
              exact ha.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
          · exact full
        · rw [BitVec.toNat_xor]
          exact Nat.xor_lt_two_pow (lt_two_pow_max (.inl ha)) (lt_two_pow_max (.inr hb))
        · exact full
        · exact full
      · rename_i c a b
        simp only [List.map, LaneOp.eval]
        split
        · exact lt_two_pow_max (.inr (ih b))
        · exact lt_two_pow_max (.inl (ih a))
      all_goals first
        | exact full
        | (unfold LaneOp.eval; split <;> first | exact flag_lt _ | simp_all)
    · exact full

theorem trailingZeros_dvd : ∀ limit n, 2 ^ trailingZeros limit n ∣ n
  | 0, n => by simp [trailingZeros]
  | limit + 1, n => by
    unfold trailingZeros
    cases even : (n % 2).beq 0
    · simp
    · have even := beq_iff.mp even
      rw [Bool.cond_true, Nat.pow_succ]
      obtain ⟨k, hk⟩ := trailingZeros_dvd limit (n / 2)
      exact ⟨k, by rw [Nat.mul_right_comm, ← hk]; omega⟩

theorem trailingZeros_le : ∀ limit n, trailingZeros limit n ≤ limit
  | 0, _ => Nat.le_refl _
  | limit + 1, n => by
    unfold trailingZeros
    have := trailingZeros_le limit (n / 2)
    cases (n % 2).beq 0 <;> (simp only [Bool.cond_true, Bool.cond_false]; omega)

theorem dvd_of_le {a b n : Nat} (le : a ≤ b) (h : 2 ^ b ∣ n) : 2 ^ a ∣ n :=
  (Nat.pow_dvd_pow 2 le).trans h

theorem dvd_min_left {a b n : Nat} (h : 2 ^ a ∣ n) : 2 ^ Nat.min a b ∣ n :=
  dvd_of_le (Nat.min_le_left a b) h

theorem dvd_min_right {a b n : Nat} (h : 2 ^ b ∣ n) : 2 ^ Nat.min a b ∣ n :=
  dvd_of_le (Nat.min_le_right a b) h

theorem dvd_mod_word {k n : Nat} (le : k ≤ 32) (h : 2 ^ k ∣ n) : 2 ^ k ∣ n % 2 ^ 32 :=
  (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 le)).mpr h

theorem dvd_iff_testBit {k n : Nat} : 2 ^ k ∣ n ↔ ∀ i < k, n.testBit i = false := by
  constructor
  · rintro ⟨m, rfl⟩ i lt
    rw [Nat.testBit_two_pow_mul]
    simp; omega
  · intro h
    apply Nat.dvd_of_mod_eq_zero
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases lt : i < k
    · simp [h i lt]
    · simp [lt]

theorem lowZeros_sound (h : G.Consistent env value) (lane : Fin 64) : ∀ depth id,
    lowZeros G depth id ≤ 32 ∧ 2 ^ lowZeros G depth id ∣ (value id lane).toNat := by
  intro depth
  induction depth with
  | zero => intro id; exact ⟨Nat.zero_le _, by simp [lowZeros]⟩
  | succ depth ih =>
    intro id
    unfold lowZeros
    split
    · rename_i c eq
      refine ⟨trailingZeros_le _ _, ?_⟩
      rw [h _ _ eq]
      simp only [Op.eval, List.map, BitVec.toNat_ofNat]
      exact dvd_mod_word (trailingZeros_le _ _) (trailingZeros_dvd _ _)
    · rename_i op args eq
      rw [h _ _ eq]
      simp only [Op.eval]
      split
      · rename_i op a b
        obtain ⟨la, ha⟩ := ih a
        obtain ⟨lb, hb⟩ := ih b
        have minLe : Nat.min (lowZeros G depth a) (lowZeros G depth b) ≤ 32 :=
          (Nat.min_le_left _ _).trans la
        simp only [List.map, LaneOp.eval]
        cases op <;> dsimp only [BinOp.eval]
        · refine ⟨minLe, ?_⟩
          rw [BitVec.toNat_add]
          exact dvd_mod_word minLe (Nat.dvd_add (dvd_min_left ha) (dvd_min_right hb))
        · refine ⟨Nat.min_le_left _ _, ?_⟩
          rw [BitVec.toNat_mul]
          refine dvd_mod_word (Nat.min_le_left _ _) (dvd_min_right ?_)
          rw [Nat.pow_add]
          exact Nat.mul_dvd_mul ha hb
        · refine ⟨Nat.max_le.mpr ⟨la, lb⟩, ?_⟩
          rw [BitVec.toNat_and, dvd_iff_testBit]
          intro i lt
          rw [Nat.testBit_and]
          rcases lt_max_iff.mp (show i < max _ _ from lt) with lt | lt
          · rw [dvd_iff_testBit.mp ha i lt, Bool.false_and]
          · rw [dvd_iff_testBit.mp hb i lt, Bool.and_false]
        · refine ⟨minLe, ?_⟩
          rw [BitVec.toNat_or, dvd_iff_testBit]
          intro i lt
          rw [Nat.testBit_or, dvd_iff_testBit.mp (dvd_min_left ha) i lt,
            dvd_iff_testBit.mp (dvd_min_right hb) i lt, Bool.false_or]
        · split
          · rename_i c eq'
            cases small : c.blt 32
            · simp
            · have small := blt_iff.mp small
              refine ⟨Nat.min_le_left _ _, ?_⟩
              rw [Bool.cond_true, h.const eq', shift_amount small, BitVec.toNat_shiftLeft,
                Nat.shiftLeft_eq]
              refine dvd_mod_word (Nat.min_le_left _ _) (dvd_min_right ?_)
              rw [Nat.pow_add]
              exact Nat.mul_dvd_mul_right ha _
          · simp
        · simp
        · refine ⟨minLe, ?_⟩
          rw [BitVec.toNat_xor, dvd_iff_testBit]
          intro i lt
          rw [Nat.testBit_xor, dvd_iff_testBit.mp (dvd_min_left ha) i lt,
            dvd_iff_testBit.mp (dvd_min_right hb) i lt, Bool.false_xor]
        · refine ⟨minLe, ?_⟩
          rw [BitVec.toNat_sub]
          refine dvd_mod_word minLe (Nat.dvd_add (Nat.dvd_sub ?_ (dvd_min_right hb))
            (dvd_min_left ha))
          exact Nat.pow_dvd_pow 2 minLe
        · simp
      · rename_i c a b
        refine ⟨(Nat.min_le_left _ _).trans (ih a).1, ?_⟩
        simp only [List.map, LaneOp.eval]
        split
        · exact dvd_min_right (ih b).2
        · exact dvd_min_left (ih a).2
      · simp
    · simp

theorem lowMask_eq {n count : Nat} (h : lowMask? n = some count) : n = 2 ^ count - 1 := by
  unfold lowMask? at h
  simp only [Bool.cond_eq_ite, beq_iff] at h
  split at h
  · rename_i eq; cases h; omega
  · cases h

theorem toNat_and_mask (x : Word) {count : Nat} (le : count ≤ 32) :
    (x &&& BitVec.ofNat 32 (2 ^ count - 1)).toNat = x.toNat % 2 ^ count := by
  have : 2 ^ count ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) le
  have : 0 < 2 ^ count := Nat.two_pow_pos _
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.and_two_pow_sub_one_eq_mod]

theorem maskLow_eval (h : G.Consistent env value) {a mask : Id} {count : Nat} {result : Term}
    (le : count ≤ 32) (found : maskLow G a mask count = some result)
    (constant : value mask = fun _ => BitVec.ofNat 32 (2 ^ count - 1)) (lane : Fin 64) :
    result.eval env value lane = value a lane &&& BitVec.ofNat 32 (2 ^ count - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_and_mask _ le]
  unfold maskLow at found
  simp only [Bool.cond_eq_ite, Nat.ble_eq] at found
  split at found
  · rename_i narrow
    cases found
    exact (Nat.mod_eq_of_lt ((width_sound h lane _ a).trans_le
      (Nat.pow_le_pow_right (by omega) narrow))).symm
  · split at found
    · rename_i zeros
      cases found
      have := dvd_of_le zeros (lowZeros_sound h lane analysisDepth a).2
      rw [Nat.mod_eq_zero_of_dvd this]
      rfl
    · split at found
      · rename_i x y eq
        have sum : (value a lane).toNat % 2 ^ count =
            ((value x lane).toNat + (value y lane).toNat) % 2 ^ count := by
          rw [h _ _ eq]
          simp only [Op.eval, List.map, LaneOp.eval, BinOp.eval, BitVec.toNat_add]
          exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le)
        rw [sum]
        split at found
        · rename_i zeros
          cases found
          rw [eval_bin, eval_ref, eval_ref, constant, BinOp.eval, toNat_and_mask _ le]
          obtain ⟨k, hk⟩ := dvd_of_le zeros (lowZeros_sound h lane analysisDepth x).2
          rw [hk, Nat.mul_add_mod]
        · split at found
          · rename_i zeros
            cases found
            rw [eval_bin, eval_ref, eval_ref, constant, BinOp.eval, toNat_and_mask _ le]
            obtain ⟨k, hk⟩ := dvd_of_le zeros (lowZeros_sound h lane analysisDepth y).2
            rw [hk, Nat.add_mul_mod_self_left]
          · cases found
      · cases found

theorem or_eq_add {x y : Word} {k : Nat} (small : x.toNat < 2 ^ k) (zeros : 2 ^ k ∣ y.toNat) :
    x ||| y = x + y := by
  obtain ⟨m, hm⟩ := zeros
  apply BitVec.eq_of_toNat_eq
  have or : (x ||| y).toNat = x.toNat + y.toNat := by
    rw [BitVec.toNat_or, Nat.or_comm, hm, ← Nat.two_pow_add_eq_or_of_lt small, Nat.add_comm]
  have := (x ||| y).isLt
  rw [BitVec.toNat_add, ← or, Nat.mod_eq_of_lt this]

theorem lowBits_sound : Rule.Sound lowBits := by
  intro env G value op args result h found
  unfold lowBits at found
  split at found
  · rename_i a b
    split at found
    · cases found
    · rename_i n eq
      split at found
      · cases found
      · rename_i count eq'
        simp only [Bool.cond_eq_ite, Nat.ble_eq] at found
        split at found
        · rename_i le
          have mask := h.const eq
          rw [lowMask_eq eq'] at mask
          funext lane
          rw [maskLow_eval h le found mask lane]
          simp only [Op.eval, List.map, LaneOp.eval, BinOp.eval, mask]
        · cases found
  · rename_i a b
    split at found
    · cases found
    · rename_i c eq
      simp only [Bool.cond_eq_ite, Bool.and_eq_true, blt_iff, Nat.ble_eq] at found
      split at found
      · rename_i ok
        cases found
        funext lane
        simp only [Term.eval, Op.eval, List.map, LaneOp.eval, BinOp.eval, h.const eq,
          shift_amount ok.1]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
          ((width_sound h lane _ a).trans_le (Nat.pow_le_pow_right (by omega) ok.2))]
        rfl
      · cases found
  · rename_i a b
    simp only [Bool.cond_eq_ite, Bool.or_eq_true, Nat.ble_eq] at found
    split at found
    · rename_i ok
      cases found
      funext lane
      simp only [eval_bin, eval_ref, Op.eval, List.map, LaneOp.eval, BinOp.eval]
      rcases ok with ok | ok
      · exact (or_eq_add (width_sound h lane _ a)
          (dvd_of_le ok (lowZeros_sound h lane analysisDepth b).2)).symm
      · rw [BitVec.or_comm, BitVec.add_comm]
        exact (or_eq_add (width_sound h lane _ b)
          (dvd_of_le ok (lowZeros_sound h lane analysisDepth a).2)).symm
    · cases found
  · rename_i a b
    simp only [Bool.cond_eq_ite, Nat.ble_eq] at found
    split at found
    · rename_i small
      cases found
      funext lane
      have small : (value a lane).toNat < 2 ^ 31 :=
        (width_sound h lane _ a).trans_le (Nat.pow_le_pow_right (by omega) small)
      simp only [eval_bin, eval_ref, Op.eval, List.map, LaneOp.eval, BinOp.eval]
      refine (BitVec.sshiftRight_eq_of_msb_false ?_).symm
      rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]
      omega
    · cases found
  · cases found

end AMDGPU.Symbolic.Simplify
