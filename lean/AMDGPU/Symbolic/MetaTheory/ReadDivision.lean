import AMDGPU.Symbolic.MetaTheory.IntReading
import AMDGPU.Symbolic.ReadDivision

/-!
`Term.readDivision` keeps every bit of a term. The rules hold for every operand, negative ones and the
least integer included.
-/

namespace AMDGPU.Symbolic

/-- What the first three instructions of a signed division by `2 ^ k` add to `x`. -/
theorem bias_toInt (x : Word) {k : Nat} (small : k < 31) :
    (x.sshiftRight 31 >>> (32 - k)).toInt = if x.toInt < 0 then 2 ^ k - 1 else 0 := by
  have bound : (2 : Nat) ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  have range := x.toInt_lt
  have range' := x.le_toInt
  have sign : x.sshiftRight 31 = if x.toInt < 0 then BitVec.allOnes 32 else 0 := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    split
    · have : x.toInt / 2 ^ 31 = -1 := by omega
      simpa using this
    · have : x.toInt / 2 ^ 31 = 0 := by omega
      simpa using this
  rw [sign]
  split
  · have value : (BitVec.allOnes 32 >>> (32 - k)).toNat = 2 ^ k - 1 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_allOnes, Nat.shiftRight_eq_div_pow]
      have split_ : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← pow_add]; congr 1; omega
      have positive : 0 < 2 ^ (32 - k) := Nat.two_pow_pos _
      have positive' : 0 < 2 ^ k := Nat.two_pow_pos _
      apply Nat.div_eq_of_lt_le
      · rw [Nat.sub_mul, ← split_]; omega
      · rw [Nat.sub_add_cancel positive', ← split_]; omega
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [value]; omega), value]
    have := Nat.two_pow_pos k
    push_cast [Nat.cast_sub this]
    rfl
  · simp

theorem biased_toInt (x : Word) {k : Nat} (small : k < 31) :
    (x + x.sshiftRight 31 >>> (32 - k)).toInt = x.toInt + if x.toInt < 0 then 2 ^ k - 1 else 0 := by
  have bound : (2 : Int) ^ k ≤ 2 ^ 30 := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 30)
  have positive : (0 : Int) < 2 ^ k := by positivity
  have range := x.toInt_lt
  have range' := x.le_toInt
  rw [BitVec.toInt_add, bias_toInt x small]
  generalize (2 : Int) ^ k = d at *
  apply Int.bmod_eq_of_le <;> split <;> norm_num <;> omega

theorem divisor_toInt {k : Nat} (small : k < 31) : (BitVec.ofNat 32 (2 ^ k)).toInt = 2 ^ k := by
  have bound : (2 : Nat) ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  have value : (BitVec.ofNat 32 (2 ^ k)).toNat = 2 ^ k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [value]; omega), value]
  push_cast; rfl

/-- Rounding down after the bias is rounding towards zero. -/
theorem biased_div (x : Int) {d : Int} (positive : 0 < d) :
    (x + if x < 0 then d - 1 else 0) / d = x.tdiv d := by
  rw [Int.tdiv_eq_ediv]
  have parts := Int.mul_ediv_add_emod x d
  have low := Int.emod_nonneg x positive.ne'
  have high := Int.emod_lt_of_pos x positive
  by_cases negative : x < 0
  · rw [ite_eq_left negative]
    by_cases divides : d ∣ x
    · rw [ite_eq_left (Or.inr divides), add_zero]
      obtain ⟨q, rfl⟩ := divides
      rw [Int.mul_ediv_cancel_left _ positive.ne', add_comm, Int.add_mul_ediv_left _ _ positive.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    · rw [ite_eq_right (by rintro (h | h); exacts [absurd negative (not_lt.mpr h), divides h]),
        Int.sign_eq_one_of_pos positive]
      have rest : x % d ≠ 0 := fun zero => divides (Int.dvd_of_emod_eq_zero zero)
      have : x + (d - 1) = (x % d - 1) + d * (x / d + 1) := by linarith [mul_add d (x / d) 1]
      rw [this, Int.add_mul_ediv_left _ _ positive.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  · rw [ite_eq_right negative, ite_eq_left (Or.inl (not_lt.mp negative)), add_zero, add_zero]

/-- The compiled quotient is the signed quotient, for every operand. -/
theorem quotient_bits (x : Word) {k : Nat} (small : k < 31) :
    (x + x.sshiftRight 31 >>> (32 - k)).sshiftRight k = x.sdiv (BitVec.ofNat 32 (2 ^ k)) := by
  rw [Term.ofInt_sar, biased_toInt x small, Term.ofInt_sdiv, divisor_toInt small]
  rw [biased_div x.toInt (by positivity)]

theorem and_high_mask (x : Word) {k : Nat} (small : k < 32) :
    x &&& BitVec.ofNat 32 (2 ^ 32 - 2 ^ k) = (x.sshiftRight k) <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  have mask : (BitVec.ofNat 32 (2 ^ 32 - 2 ^ k)).getLsbD i = decide (k ≤ i) := by
    have : BitVec.ofNat 32 (2 ^ 32 - 2 ^ k) = BitVec.allOnes 32 <<< k := by
      apply BitVec.eq_of_toNat_eq
      have le : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) small
      have positive := Nat.two_pow_pos k
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_shiftLeft,
        BitVec.toNat_allOnes, Nat.shiftLeft_eq, Nat.sub_mul, one_mul]
      have split_ : 2 ^ 32 * 2 ^ k - 2 ^ k = 2 ^ 32 * (2 ^ k - 1) + (2 ^ 32 - 2 ^ k) := by
        rw [Nat.mul_sub]; have : 2 ^ 32 * 1 ≤ 2 ^ 32 * 2 ^ k := Nat.mul_le_mul_left _ positive
        omega
      rw [split_, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [this, BitVec.getLsbD_shiftLeft]
    by_cases le : k ≤ i
    · rw [BitVec.getLsbD_allOnes]
      simp [le, lt, show i - k < 32 by omega, show ¬i < k by omega]
    · simp [le, show i < k by omega]
  rw [BitVec.getLsbD_and, mask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight]
  by_cases le : k ≤ i
  · simp [le, lt, show ¬i < k by omega,
      show ¬32 ≤ i - k by omega, show i - k < 32 by omega, show k + (i - k) = i by omega]
  · simp [le, show i < k by omega]

/-- The compiled remainder is the signed remainder, for every operand. -/
theorem remainder_bits (x : Word) {k : Nat} (small : k < 31) :
    x - ((x + x.sshiftRight 31 >>> (32 - k)) &&& BitVec.ofNat 32 (2 ^ 32 - 2 ^ k)) =
      x.srem (BitVec.ofNat 32 (2 ^ k)) := by
  rw [and_high_mask _ (by omega), quotient_bits x small, Term.ofInt_srem, Term.ofInt_sdiv,
    divisor_toInt small, Term.ofInt_shl]
  conv_lhs => arg 1; rw [← BitVec.ofInt_toInt (x := x)]
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
  congr 1
  have := Int.mul_tdiv_add_tmod x.toInt (2 ^ k)
  linarith [mul_comm ((2 : Int) ^ k) (x.toInt.tdiv (2 ^ k))]

namespace Term

variable {env : Env} {refs : Id → LaneWord}

theorem dividend?_eval {k : Nat} {sum x : Term} (h : dividend? k sum = some x) (lane : Fin 64) :
    sum.eval env refs lane = x.eval env refs lane +
      (x.eval env refs lane).sshiftRight 31 >>> ((32 - k) % 32) := by
  unfold dividend? at h
  split at h
  · rename_i a b
    dsimp only at h
    split at h
    · rename_i y found
      cases h
      split at found
      · split at found
        · rename_i same
          cases found
          obtain ⟨rfl, bias⟩ := same
          rw [bias]
          simp only [Term.eval, biasTerm, Op.eval, LaneOp.eval, BinOp.eval, List.map,
            BitVec.toNat_ofNat]
          congr 2
          have : (32 - k) % 2 ^ 32 = 32 - k := Nat.mod_eq_of_lt (by omega)
          rw [this]
        · cases found
      · cases found
    · split at h
      · rename_i y bias _ is
        cases h
        subst is
        simp only [Term.eval, biasTerm, addTerm, Op.eval, LaneOp.eval, BinOp.eval, List.map,
          BitVec.toNat_ofNat]
        have : (32 - k) % 2 ^ 32 = 32 - k := Nat.mod_eq_of_lt (by omega)
        rw [this, BitVec.add_assoc, BitVec.add_assoc]
        congr 1
        exact BitVec.add_comm _ _
      · cases h
    · cases h
  · cases h

theorem eval_divisionRoot (term : Term) :
    (divisionRoot term).eval env refs = term.eval env refs := by
  unfold divisionRoot
  split
  · rename_i sum k
    split
    · rename_i range
      split
      · rename_i x found
        funext lane
        simp only [divideTerm, Term.eval, Op.eval, LaneOp.eval, BinOp.eval, DivOp.eval, List.map,
          dividend?_eval found lane, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show 32 - k < 32 by omega), ← quotient_bits _ range.2]
        congr 1
        omega
      · rfl
    · rfl
  · rename_i x sum mask
    split
    · rename_i k found
      split
      · rename_i same
        unfold highMask? at found
        dsimp only at found
        split at found
        · rename_i range
          cases found
          generalize (2 ^ 32 - mask).log2 = k at *
          obtain ⟨positive, small, value⟩ := range
          funext lane
          simp only [divideTerm, Term.eval, Op.eval, LaneOp.eval, BinOp.eval, DivOp.eval, List.map,
            dividend?_eval same lane]
          rw [Nat.mod_eq_of_lt (show 32 - k < 32 by omega), ← remainder_bits _ small, ← value]
        · cases found
      · rfl
    · rfl
  · rfl

/-- `readDivision` keeps the bits of the term in every lane. -/
theorem eval_readDivision (term : Term) : term.readDivision.eval env refs = term.eval env refs := by
  induction term <;> simp only [readDivision, eval_divisionRoot, Term.eval, *]

end Term

end AMDGPU.Symbolic
