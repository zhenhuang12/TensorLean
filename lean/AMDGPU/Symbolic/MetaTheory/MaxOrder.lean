import AMDGPU.Semantics.Arith
import Mathlib.Tactic

/-!
The maximum of binary32 codes as the maximum of an order on the codes. `-0` is below `+0`, so two different codes
that are no NaN are never equal in it, and the maximum of several codes does not depend on their order, bit for
bit.
-/

namespace AMDGPU.F32

/-- The code without its sign. -/
def size (bits : Word) : ℕ := bits.toNat % 2 ^ 31

/-- The magnitude of a code, in units of `2 ^ -149`. Infinity continues the binades. -/
def units (size : ℕ) : ℕ :=
  if size / 2 ^ 23 = 0 then size else (size % 2 ^ 23 + 2 ^ 23) * 2 ^ (size / 2 ^ 23 - 1)

theorem units_lt {a b : ℕ} (h : a < b) : units a < units b := by
  unfold units
  have ha := Nat.div_add_mod a (2 ^ 23)
  have hb := Nat.div_add_mod b (2 ^ 23)
  have la := Nat.mod_lt a (show 0 < 2 ^ 23 by norm_num)
  have lb := Nat.mod_lt b (show 0 < 2 ^ 23 by norm_num)
  have le : a / 2 ^ 23 ≤ b / 2 ^ 23 := Nat.div_le_div_right h.le
  generalize a / 2 ^ 23 = e at *
  generalize b / 2 ^ 23 = f at *
  generalize a % 2 ^ 23 = m at *
  generalize b % 2 ^ 23 = n at *
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · split
    · exact h
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  · rw [if_neg (show f ≠ 0 by omega)]
    split
    · rename_i zero
      have one : 1 ≤ 2 ^ (f - 1) := Nat.one_le_two_pow
      nlinarith
    · rename_i positive
      have step : 2 * 2 ^ (e - 1) ≤ 2 ^ (f - 1) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have pos : 0 < 2 ^ (e - 1) := by positivity
      nlinarith

/-- The place of a code in the order. -/
def rank (bits : Word) : ℤ := if bits.getLsbD 31 then -(size bits : ℤ) - 1 else size bits

theorem size_fields (bits : Word) : (bits.extractLsb' 23 8).toNat = size bits / 2 ^ 23 ∧
    (bits.extractLsb' 0 23).toNat = size bits % 2 ^ 23 := by
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, size]
  omega

theorem sign_bit (bits : Word) : bits.getLsbD 31 = decide (2 ^ 31 ≤ bits.toNat) := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have := bits.isLt
  congr 1
  apply propext
  omega

theorem rank_injective {a b : Word} (same : rank a = rank b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  have := b.isLt
  unfold rank size at same
  rw [sign_bit, sign_bit] at same
  by_cases ha : 2 ^ 31 ≤ a.toNat <;> by_cases hb : 2 ^ 31 ≤ b.toNat <;> simp [ha, hb] at same <;> omega

theorem decode_units (bits : Word) : decode bits =
    if size bits / 2 ^ 23 = 255 then if size bits % 2 ^ 23 = 0 then .inf (bits.getLsbD 31) else .nan
    else .finite (bits.getLsbD 31) (units (size bits) * (2 : ℚ) ^ (-149 : ℤ)) := by
  unfold decode
  rw [(size_fields bits).1, (size_fields bits).2]
  dsimp only
  split
  · rfl
  unfold units
  split
  · rename_i zero
    have : size bits % 2 ^ 23 = size bits := by omega
    rw [this]
  · rename_i positive
    push_cast
    rw [mul_assoc]
    congr 2
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1
    omega

/-- A code that is no NaN is at most infinity. -/
theorem size_le {bits : Word} (number : isNaN bits = false) : size bits ≤ 255 * 2 ^ 23 := by
  unfold isNaN at number
  rw [decide_eq_false_iff_not, decode_units] at number
  have := Nat.mod_lt bits.toNat (show 0 < 2 ^ 31 by norm_num)
  change size bits < 2 ^ 31 at this
  split at number
  · split at number
    · omega
    · exact absurd rfl number
  · omega

/-- `less` compares signed magnitudes, infinities included. -/
theorem less_units {a b : Word} (ha : isNaN a = false) (hb : isNaN b = false) : less a b =
    decide ((if a.getLsbD 31 then -(units (size a) : ℤ) else units (size a)) <
      (if b.getLsbD 31 then -(units (size b) : ℤ) else units (size b))) := by
  have la := size_le ha
  have lb := size_le hb
  have top : 0 < units (255 * 2 ^ 23) := by unfold units; norm_num
  unfold less
  rw [decode_units, decode_units]
  have finite {n : ℕ} (small : n ≤ 255 * 2 ^ 23) (other : n / 2 ^ 23 ≠ 255) : units n < units (255 * 2 ^ 23) :=
    units_lt (by omega)
  have infinite {n : ℕ} (small : n ≤ 255 * 2 ^ 23) (same : n / 2 ^ 23 = 255) : n = 255 * 2 ^ 23 := by omega
  have positive : (0 : ℚ) < (2 : ℚ) ^ (-149 : ℤ) := by positivity
  by_cases ea : size a / 2 ^ 23 = 255 <;> by_cases eb : size b / 2 ^ 23 = 255
  · rw [infinite la ea, infinite lb eb]
    cases a.getLsbD 31 <;> cases b.getLsbD 31 <;> simp [lessValue] <;> omega
  · have := finite lb eb
    rw [infinite la ea, if_neg eb]
    generalize units (255 * 2 ^ 23) = most at *
    cases a.getLsbD 31 <;> cases b.getLsbD 31 <;> simp [lessValue] <;> omega
  · have := finite la ea
    rw [infinite lb eb, if_neg ea]
    generalize units (255 * 2 ^ 23) = most at *
    cases a.getLsbD 31 <;> cases b.getLsbD 31 <;> simp [lessValue] <;> omega
  · rw [if_neg ea, if_neg eb]
    simp only [lessValue, signed]
    congr 1
    apply propext
    have scale (x y : ℤ) : (x : ℚ) * (2 : ℚ) ^ (-149 : ℤ) < y * (2 : ℚ) ^ (-149 : ℤ) ↔ x < y := by
      rw [mul_lt_mul_iff_left₀ positive]
      exact Int.cast_lt
    rw [← scale]
    cases a.getLsbD 31 <;> cases b.getLsbD 31 <;> push_cast <;> simp [neg_mul]

theorem isZero_size (bits : Word) : isZero bits = decide (size bits = 0) := by
  have mask : (bits &&& 0x7fffffff).toNat = size bits := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod bits.toNat 31
  unfold isZero
  rw [← mask]
  rw [Bool.eq_iff_iff]
  simp [BitVec.toNat_eq]

/-- The order of signed magnitudes with `-0` below `+0`, when the operands are not both zero. -/
theorem order_cases {α : Type} (x y : α) (na nb : Bool) (sa sb ua ub : ℕ) (both : ¬(sa = 0 ∧ sb = 0))
    (oab : ua < ub ↔ sa < sb) (oba : ub < ua ↔ sb < sa) (pa : 0 < ua ↔ 0 < sa) (pb : 0 < ub ↔ 0 < sb) :
    (if (if na then -(ua : ℤ) else ua) < (if nb then -(ub : ℤ) else ub) then y else x) =
      if (if na then -(sa : ℤ) - 1 else sa) < (if nb then -(sb : ℤ) - 1 else sb) then y else x := by
  congr 1
  apply propext
  cases na <;> cases nb <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem maxValue_rank {a b : Word} (ha : isNaN a = false) (hb : isNaN b = false) :
    maxValue a b = if rank a < rank b then b else a := by
  have zero : units 0 = 0 := rfl
  have order {m n : ℕ} : units m < units n ↔ m < n :=
    ⟨fun h => by by_contra other; rcases Nat.eq_or_lt_of_le (not_lt.mp other) with rfl | lt
                 · exact lt_irrefl _ h
                 · exact lt_asymm h (units_lt lt), units_lt⟩
  have positive {n : ℕ} : 0 < units n ↔ 0 < n := by simpa [zero] using order (m := 0) (n := n)
  unfold maxValue isSignaling
  simp only [ha, hb, Bool.false_and, Bool.false_eq_true, if_false, isZero_size, less_units ha hb]
  by_cases both : size a = 0 ∧ size b = 0
  · obtain ⟨za, zb⟩ := both
    have sa : a = 0 ↔ a.getLsbD 31 = false := by
      rw [sign_bit, decide_eq_false_iff_not, ← BitVec.toNat_inj]
      unfold size at za
      have := a.isLt
      simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
      omega
    have sb : b.getLsbD 31 = a.getLsbD 31 → b = a := fun same => rank_injective (by unfold rank; rw [za, zb, same])
    cases signA : a.getLsbD 31 <;> cases signB : b.getLsbD 31 <;> simp_all [rank]
  · have none : (decide (size a = 0) && decide (size b = 0)) = false := by simpa using both
    rw [none]
    simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq, rank]
    exact order_cases a b _ _ _ _ _ _ both order order positive positive

theorem maxValue_number {a b : Word} (ha : isNaN a = false) (hb : isNaN b = false) :
    isNaN (maxValue a b) = false := by
  rw [maxValue_rank ha hb]
  split
  · exact hb
  · exact ha

/-- The last two operands of `V_MAX3_F32` can be exchanged. Zeros of both signs and infinities are included. -/
theorem max3_swap (target : Target) {m a b : Word} (hm : isNaN m = false) (ha : isNaN a = false)
    (hb : isNaN b = false) : max3 target m a b = max3 target m b a := by
  have same : maxValue (maxValue m a) b = maxValue (maxValue m b) a := by
    rw [maxValue_rank (maxValue_number hm ha) hb, maxValue_rank (maxValue_number hm hb) ha, maxValue_rank hm ha,
      maxValue_rank hm hb]
    apply rank_injective
    split_ifs <;> omega
  have number : decode (maxValue (maxValue m a) b) ≠ .nan := by
    simpa [isNaN] using maxValue_number (maxValue_number hm ha) hb
  unfold max3
  rw [withNaN_number number, withNaN_number (same ▸ number), same]

/-- The operands of a sum that is no NaN can be exchanged. -/
theorem add_swap (target : Target) {a b : Word} (number : isNaN (add target a b) = false) :
    add target a b = add target b a := by
  have value : decode (addValue (decode a) (decode b)) ≠ .nan := by simpa [isNaN, add] using number
  unfold add
  rw [withNaN_number value, addValue_comm (decode b), withNaN_number value]

end AMDGPU.F32
