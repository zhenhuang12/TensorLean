import AMDGPU.Lowering.Instr.ElementRowsSpec
import AMDGPU.Lowering.Instr.FieldRows
import AMDGPU.Lowering.Instr.FloatRows

/-! Proofs for narrow vector elements and for the rounding to `.bf16`. -/

namespace AMDGPU.Lowering.Rows

/-! ### Elements out of words -/

theorem and_byte (a : Word) : ((0xff : Word) &&& a).toNat = a.toNat % 2 ^ 8 := by
  rw [BitVec.toNat_and, Nat.and_comm]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem and_half (a : Word) : ((0xffff : Word) &&& a).toNat = a.toNat % 2 ^ 16 := by
  rw [BitVec.toNat_and, Nat.and_comm]
  exact Nat.and_two_pow_sub_one_eq_mod _ 16

/-- The element at `position`, as `v_bfe` gives it. -/
def elementWord (signed short : Bool) (a : Word) (position : Nat) : Word :=
  (if signed then VOp3.bfeI32 else .bfeU32).eval a (BitVec.ofNat 32 position)
    (BitVec.ofNat 32 (if short then 16 else 8))

theorem element_reading (signed short : Bool) (a : Word) (position : Nat)
    (place : position = 0 ∨ position = 16 ∨ (short = false ∧ (position = 8 ∨ position = 24))) :
    reading signed (elementWord signed short a position) =
      elementValue signed (if short then 16 else 8)
        (a.toNat / 2 ^ position % 2 ^ (if short then 16 else 8)) := by
  have offset : (BitVec.ofNat 32 position).toNat % 32 = position := by
    rw [BitVec.toNat_ofNat]; omega
  cases signed
  · have value : (elementWord false short a position).toNat =
        a.toNat / 2 ^ position % 2 ^ (if short then 16 else 8) := by
      cases short
      · change ((a >>> ((BitVec.ofNat 32 position).toNat % 32)) &&& (0xff : Word)).toNat = _
        rw [BitVec.and_comm, and_byte, offset, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        rfl
      · change ((a >>> ((BitVec.ofNat 32 position).toNat % 32)) &&& (0xffff : Word)).toNat = _
        rw [BitVec.and_comm, and_half, offset, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        rfl
    simp only [reading, elementValue, Bool.false_eq_true, ite_false, false_and, value]
  · have shifted := shifted_nat a position
    have wide := toInt_cases a
    have low : (a.sshiftRight position).toNat % 2 ^ (if short then 16 else 8) =
        a.toNat / 2 ^ position % 2 ^ (if short then 16 else 8) := by
      have := a.isLt
      split_ifs at wide <;> cases short <;>
        simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        rcases place with rfl | rfl | ⟨same, rfl | rfl⟩ <;> first | omega | cases same
    have trimmed := trim_signed (a.sshiftRight position) (if short then 16 else 8)
      (by cases short <;> decide) (by cases short <;> decide)
    rw [low] at trimmed
    have value : elementWord true short a position =
        ((a.sshiftRight position) <<< (32 - if short then 16 else 8)).sshiftRight
          (32 - if short then 16 else 8) := by
      have eval : ∀ size : Word, size.toNat % 32 ≠ 0 → bfeI32 a (BitVec.ofNat 32 position) size =
          ((a.sshiftRight position) <<< (32 - size.toNat % 32)).sshiftRight (32 - size.toNat % 32) := by
        intro size positive
        simp only [bfeI32, positive, ite_false, offset]
      cases short
      · exact eval 8 (by decide)
      · exact eval 16 (by decide)
    simp only [reading, ite_true, value, trimmed, elementValue, true_and]
    split_ifs <;> push_cast <;> omega

/-- An element in a register of 16 or 32 bits. -/
theorem element_word (signed short : Bool) (a : Word) (position : Nat)
    (place : position = 0 ∨ position = 16 ∨ (short = false ∧ (position = 8 ∨ position = 24))) :
    RegWidth.wrap .w32 (elementValue signed (if short then 16 else 8)
        (a.toNat / 2 ^ position % 2 ^ (if short then 16 else 8))) =
      (elementWord signed short a position).toNat := by
  rw [← element_reading signed short a position place, wrap_reading]

theorem element_half (signed short : Bool) (a : Word) (position : Nat)
    (place : position = 0 ∨ position = 16 ∨ (short = false ∧ (position = 8 ∨ position = 24))) :
    RegWidth.wrap .w16 (elementValue signed (if short then 16 else 8)
        (a.toNat / 2 ^ position % 2 ^ (if short then 16 else 8))) =
      (elementWord signed short a position).toNat % 2 ^ 16 := by
  rw [← element_reading signed short a position place, wrap_reading_half]

theorem element_wide (signed short : Bool) (a : Word) (position : Nat)
    (place : position = 0 ∨ position = 16 ∨ (short = false ∧ (position = 8 ∨ position = 24))) :
    RegWidth.wrap .w64 (elementValue signed (if short then 16 else 8)
        (a.toNat / 2 ^ position % 2 ^ (if short then 16 else 8))) =
      (elementWord signed short a position).toNat +
        2 ^ 32 * (if signed then VOp2.ashrrev.eval 31 (elementWord signed short a position) else 0).toNat := by
  rw [← element_reading signed short a position place, ← sign_word, wrap_readingWide]

theorem element_place (elements : Elements) (index : Nat) (small : index < elements.count) :
    elements.positionOf index = 0 ∨ elements.positionOf index = 16 ∨
      (elements.short = false ∧ (elements.positionOf index = 8 ∨ elements.positionOf index = 24)) := by
  obtain ⟨short, four⟩ := elements
  have : index < 4 := by
    cases four
    · exact Nat.lt_trans small (show 2 < 4 by decide)
    · exact small
  cases short <;> cases four <;> interval_cases index <;> decide

/-- The memory of an element, read from the register that holds it. Two bytes are a register's low half. -/
theorem element_memory (elements : Elements) (sources : List Word)
    (count : sources.length = regCount elements.memory) (index : Nat) (small : index < elements.count) :
    (values elements.memory sources).getD (elements.wordOf index) 0 / 2 ^ elements.positionOf index %
        2 ^ elements.size =
      (sources.getD (elements.wordOf index) 0).toNat / 2 ^ elements.positionOf index % 2 ^ elements.size := by
  obtain ⟨short, four⟩ := elements
  cases short <;> cases four <;> simp only [Elements.count] at small
  · match sources, count with
    | [a], _ =>
      have : index < 2 := small
      interval_cases index
      · change a.toNat % 2 ^ 16 / 2 ^ 0 % 2 ^ 8 = a.toNat / 2 ^ 0 % 2 ^ 8
        omega
      · change a.toNat % 2 ^ 16 / 2 ^ 8 % 2 ^ 8 = a.toNat / 2 ^ 8 % 2 ^ 8
        omega
  · match sources, count with
    | [a], _ => have : index < 4 := small; interval_cases index <;> rfl
  · match sources, count with
    | [a], _ => have : index < 2 := small; interval_cases index <;> rfl
  · match sources, count with
    | [a, b], _ => have : index < 4 := small; interval_cases index <;> rfl

theorem split_elements_expected : SplitElementsExpected := by
  intro elements signed result
  refine implements (by
      obtain ⟨short, four⟩ := elements
      cases short <;> cases four <;> cases signed <;> cases result <;> decide)
    (by obtain ⟨short, four⟩ := elements
        cases short <;> cases four <;> cases signed <;> cases result <;> rfl)
    (by obtain ⟨short, four⟩ := elements
        cases short <;> cases four <;> cases signed <;> cases result <;> decide) ?_
  intro sources bits count none expected found
  obtain rfl := List.length_eq_zero_iff.mp none
  cases found
  refine ⟨?_, by cases result <;> rfl⟩
  let taken (index : Nat) := elementWord signed elements.short
    (sources.getD (elements.wordOf index) 0) (elements.positionOf index)
  have value : ∀ index ∈ List.range elements.count,
      result.wrap (elementValue signed elements.size
        ((values elements.memory sources).getD (elements.wordOf index) 0 / 2 ^ elements.positionOf index %
          2 ^ elements.size)) =
        match result with
        | .w16 => (taken index).toNat % 2 ^ 16
        | .w32 => (taken index).toNat
        | .w64 => (taken index).toNat +
            2 ^ 32 * (if signed then VOp2.ashrrev.eval 31 (taken index) else 0).toNat := by
    intro index member
    have small := List.mem_range.mp member
    have place := element_place elements index small
    rw [element_memory elements sources count index small]
    cases result with
    | w16 => exact element_half signed elements.short _ _ place
    | w32 => exact element_word signed elements.short _ _ place
    | w64 => exact element_wide signed elements.short _ _ place
  refine Eq.trans ?_ (List.map_congr_left value).symm
  obtain ⟨short, four⟩ := elements
  cases short <;> cases four <;> cases signed <;> cases result <;> rfl

/-! ### Words out of elements -/

/-- `v_lshl_or_b32` puts one number above another. -/
theorem above_nat (high low : Word) (size : Nat) (bound : size < 32) (lowBits : low.toNat < 2 ^ size)
    (fits : high.toNat * 2 ^ size < 2 ^ 32) :
    (VOp3.lshlOr.eval high (BitVec.ofNat 32 size) low).toNat = low.toNat + 2 ^ size * high.toNat := by
  change ((high <<< ((BitVec.ofNat 32 size).toNat % 32)) ||| low).toNat = _
  have amount : (BitVec.ofNat 32 size).toNat % 32 = size := by rw [BitVec.toNat_ofNat]; omega
  rw [amount, BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt fits,
    Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt lowBits, Nat.add_comm]

theorem join_bytes (a b c d : Word) :
    (VOp3.lshlOr.eval ((0xff : Word) &&& b) 8 ((0xff : Word) &&& a)).toNat =
        a.toNat % 2 ^ 8 + 2 ^ 8 * (b.toNat % 2 ^ 8) ∧
      (VOp3.lshlOr.eval (VOp3.lshlOr.eval (VOp3.lshlOr.eval ((0xff : Word) &&& d) 8 ((0xff : Word) &&& c)) 8
          ((0xff : Word) &&& b)) 8 ((0xff : Word) &&& a)).toNat =
        a.toNat % 2 ^ 8 + 2 ^ 8 * (b.toNat % 2 ^ 8) + 2 ^ 16 * (c.toNat % 2 ^ 8) + 2 ^ 24 * (d.toNat % 2 ^ 8) := by
  have byte : ∀ x : Word, ((0xff : Word) &&& x).toNat < 2 ^ 8 := fun x => by rw [and_byte]; omega
  have pair : ∀ x y : Word, (VOp3.lshlOr.eval ((0xff : Word) &&& y) 8 ((0xff : Word) &&& x)).toNat =
      x.toNat % 2 ^ 8 + 2 ^ 8 * (y.toNat % 2 ^ 8) := fun x y => by
    have := byte y
    rw [show (8 : Word) = BitVec.ofNat 32 8 from rfl, above_nat _ _ 8 (by decide) (byte x) (by omega), and_byte,
      and_byte]
  have three : (VOp3.lshlOr.eval (VOp3.lshlOr.eval ((0xff : Word) &&& d) 8 ((0xff : Word) &&& c)) 8
      ((0xff : Word) &&& b)).toNat = b.toNat % 2 ^ 8 + 2 ^ 8 * (c.toNat % 2 ^ 8 + 2 ^ 8 * (d.toNat % 2 ^ 8)) := by
    have := above_nat (VOp3.lshlOr.eval ((0xff : Word) &&& d) 8 ((0xff : Word) &&& c)) ((0xff : Word) &&& b) 8
      (by decide) (byte b) (by rw [pair]; omega)
    rwa [pair, and_byte] at this
  refine ⟨pair a b, ?_⟩
  have := above_nat (VOp3.lshlOr.eval (VOp3.lshlOr.eval ((0xff : Word) &&& d) 8 ((0xff : Word) &&& c)) 8
      ((0xff : Word) &&& b)) ((0xff : Word) &&& a) 8 (by decide) (byte a) (by rw [three]; omega)
  rw [three, and_byte] at this
  refine Eq.trans this ?_
  omega

theorem join_halves (a b : Word) :
    (VOp3.lshlOr.eval ((0xffff : Word) &&& b) 16 ((0xffff : Word) &&& a)).toNat =
      a.toNat % 2 ^ 16 + 2 ^ 16 * (b.toNat % 2 ^ 16) := by
  have half : ∀ x : Word, ((0xffff : Word) &&& x).toNat < 2 ^ 16 := fun x => by rw [and_half]; omega
  have := half b
  rw [show (16 : Word) = BitVec.ofNat 32 16 from rfl, above_nat _ _ 16 (by decide) (half a) (by omega), and_half,
    and_half]

/-- The low bits of a register's value are those of its first word. -/
theorem value_low (source : RegWidth) (words : List Word) :
    source.value words % 2 ^ 16 = (words.getD 0 0).toNat % 2 ^ 16 ∧
      source.value words % 2 ^ 8 = (words.getD 0 0).toNat % 2 ^ 8 := by
  generalize first : (words.getD 0 0).toNat = low
  cases source <;> simp only [RegWidth.value, first]
  · omega
  · trivial
  · omega

theorem values_replicate (source : RegWidth) (n index : Nat) (small : index < n) (words : List Word) :
    (values (List.replicate n source) words).getD index 0 =
      source.value (words.drop (index * source.regs)) := by
  induction n generalizing index words with
  | zero => omega
  | succ n step =>
    rw [List.replicate_succ, values]
    cases index with
    | zero => simp
    | succ index =>
      rw [List.getD_cons_succ, step index (by omega), List.drop_drop]
      congr 2
      ring

theorem join_elements_expected : JoinElementsExpected := by
  rintro ⟨short, four⟩ source
  refine implements (by cases short <;> cases four <;> cases source <;> decide)
    (by cases short <;> cases four <;> cases source <;> rfl)
    (by cases short <;> cases four <;> cases source <;> decide) ?_
  intro sources bits count none expected found
  obtain rfl := List.length_eq_zero_iff.mp none
  cases found
  refine ⟨?_, by cases short <;> cases four <;> rfl⟩
  let element (index : Nat) := sources.getD (index * source.regs) 0
  have first : ∀ index, (sources.drop (index * source.regs)).getD 0 0 = element index := fun index => by
    simp only [element, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
  have half : ∀ n index, index < n → (values (List.replicate n source) sources).getD index 0 % 2 ^ 16 =
      (element index).toNat % 2 ^ 16 := fun n index small => by
    rw [values_replicate source n index small, (value_low source _).1, first]
  have byte : ∀ n index, index < n → (values (List.replicate n source) sources).getD index 0 % 2 ^ 8 =
      (element index).toNat % 2 ^ 8 := fun n index small => by
    rw [values_replicate source n index small, (value_low source _).2, first]
  cases short <;> cases four
  · have joined := (join_bytes (element 0) (element 1) 0 0).1
    change [(VOp3.lshlOr.eval ((0xff : Word) &&& element 1) 8 ((0xff : Word) &&& element 0)).toNat % 2 ^ 16] =
      [(values (List.replicate 2 source) sources).getD 0 0 % 2 ^ 8 +
        2 ^ 8 * ((values (List.replicate 2 source) sources).getD 1 0 % 2 ^ 8)]
    rw [joined, byte 2 0 (by decide), byte 2 1 (by decide), Nat.mod_eq_of_lt (by omega)]
  · have joined := (join_bytes (element 0) (element 1) (element 2) (element 3)).2
    change [(VOp3.lshlOr.eval (VOp3.lshlOr.eval (VOp3.lshlOr.eval ((0xff : Word) &&& element 3) 8
        ((0xff : Word) &&& element 2)) 8 ((0xff : Word) &&& element 1)) 8 ((0xff : Word) &&& element 0)).toNat] =
      [(values (List.replicate 4 source) sources).getD 0 0 % 2 ^ 8 +
        2 ^ 8 * ((values (List.replicate 4 source) sources).getD 1 0 % 2 ^ 8) +
        2 ^ 16 * ((values (List.replicate 4 source) sources).getD 2 0 % 2 ^ 8) +
        2 ^ 24 * ((values (List.replicate 4 source) sources).getD 3 0 % 2 ^ 8)]
    rw [joined, byte 4 0 (by decide), byte 4 1 (by decide), byte 4 2 (by decide), byte 4 3 (by decide)]
  · change [(VOp3.lshlOr.eval ((0xffff : Word) &&& element 1) 16 ((0xffff : Word) &&& element 0)).toNat] =
      [(values (List.replicate 2 source) sources).getD 0 0 % 2 ^ 16 +
        2 ^ 16 * ((values (List.replicate 2 source) sources).getD 1 0 % 2 ^ 16)]
    rw [join_halves, half 2 0 (by decide), half 2 1 (by decide)]
  · change [(VOp3.lshlOr.eval ((0xffff : Word) &&& element 1) 16 ((0xffff : Word) &&& element 0)).toNat,
        (VOp3.lshlOr.eval ((0xffff : Word) &&& element 3) 16 ((0xffff : Word) &&& element 2)).toNat] =
      [(values (List.replicate 4 source) sources).getD 0 0 % 2 ^ 16 +
        2 ^ 16 * ((values (List.replicate 4 source) sources).getD 1 0 % 2 ^ 16),
       (values (List.replicate 4 source) sources).getD 2 0 % 2 ^ 16 +
        2 ^ 16 * ((values (List.replicate 4 source) sources).getD 3 0 % 2 ^ 16)]
    rw [join_halves, join_halves, half 4 0 (by decide), half 4 1 (by decide), half 4 2 (by decide),
      half 4 3 (by decide)]

/-! ### Rounding to `.bf16` -/

/-- What `roundBf16` computes. -/
def roundedBf16 (word : Word) : Word :=
  if F32.isNaN word || F32.isNaN word then 0x7fc0
  else VOp2.lshrrev.eval 16 (word + 0x7fff + VOp2.and.eval 1 (VOp2.lshrrev.eval 16 word))

theorem rounded_bf16 (word : Word) : RoundsToBf16 word ((roundedBf16 word).extractLsb' 0 16) ∧
    (roundedBf16 word).toNat < 2 ^ 16 := by
  cases nan : F32.isNaN word
  · have same : (roundedBf16 word).extractLsb' 0 16 = F32.toBf16 .gfx950 word := by
      simp only [roundedBf16, nan, F32.toBf16, Bool.or_self, Bool.false_eq_true, ite_false]
      change ((word + 0x7fff + (1 &&& (word >>> 16))) >>> 16).extractLsb' 0 16 = _
      rw [BitVec.and_comm]
      generalize word + 0x7fff + (word >>> 16 &&& 1) = sum
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb'_toNat]
    refine ⟨same ▸ rounds_to_bf16 _ word, ?_⟩
    simp only [roundedBf16, nan, Bool.or_self, Bool.false_eq_true, ite_false]
    change ((word + 0x7fff + (1 &&& (word >>> 16))) >>> 16).toNat < _
    generalize word + 0x7fff + (1 &&& (word >>> 16)) = sum
    have := sum.isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  · have value : roundedBf16 word = 0x7fc0 := by simp [roundedBf16, nan]
    have decoded : F32.decode word = .nan := by simpa [F32.isNaN] using nan
    rw [value]
    refine ⟨?_, by decide⟩
    unfold RoundsToBf16
    rw [decoded]
    decide +kernel

theorem pack_words_expected : PackWordsExpected := by
  refine implements (by decide) rfl (by decide) ?_
  intro sources bits count none expected found
  match sources, count with
  | [a, b], _ =>
    cases found
    exact ⟨rfl, rfl⟩

theorem round_bf16_expected : RoundBf16Expected := by
  refine ⟨fun word => (roundedBf16 word).extractLsb' 0 16, fun word => (rounded_bf16 word).1, ?_, ?_⟩
  all_goals
    refine implements (by decide) rfl (by decide) ?_
    intro sources bits count none expected found
    obtain rfl := List.length_eq_zero_iff.mp none
  · match sources, count with
    | [a], _ =>
      cases found
      refine ⟨?_, rfl⟩
      change [(roundedBf16 a).toNat % 2 ^ 16] = [((roundedBf16 (BitVec.ofNat 32 a.toNat)).extractLsb' 0 16).toNat]
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  · match sources, count with
    | [a, b], _ =>
      cases found
      refine ⟨?_, rfl⟩
      have high := (rounded_bf16 a).2
      have low := (rounded_bf16 b).2
      change [(VOp3.lshlOr.eval (roundedBf16 a) (BitVec.ofNat 32 16) (roundedBf16 b)).toNat] =
        [2 ^ 16 * ((roundedBf16 (BitVec.ofNat 32 a.toNat)).extractLsb' 0 16).toNat +
          ((roundedBf16 (BitVec.ofNat 32 b.toNat)).extractLsb' 0 16).toNat]
      rw [above_nat _ _ 16 (by decide) low (by omega)]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
        Nat.mod_eq_of_lt high, Nat.mod_eq_of_lt low]
      rw [Nat.add_comm]

end AMDGPU.Lowering.Rows
