import AMDGPU.Reconstruct.LanesManySpec
import AMDGPU.Reconstruct.LanesSound

/-! Each operation on packed words works on the lanes separately, for any number of lanes. -/

namespace AMDGPU.Lanes.Many

open Symbolic

variable {count : Nat}

/-! ### Words -/

theorem geometric {base sum power : Nat} (positive : 0 < base) (some_ : 0 < power) (before : sum * (base - 1) = power - 1) :
    (1 + base * sum) * (base - 1) = power * base - 1 := by
  obtain ⟨base, rfl⟩ := Nat.exists_eq_add_of_lt positive
  obtain ⟨power, rfl⟩ := Nat.exists_eq_add_of_lt some_
  simp only [Nat.zero_add, Nat.add_sub_cancel] at before ⊢
  rw [← before]
  exact Nat.eq_sub_of_add_eq (by ring)

theorem ones_eq : ones count = pack count fun _ => 1 := by
  have all : ∀ count, pack count (fun _ => 1) * (2 ^ 64 - 1) = 2 ^ (64 * count) - 1 := by
    intro count
    induction count with
    | zero => rfl
    | succ count ih =>
      rw [pack, show 64 * (count + 1) = 64 * count + 64 from rfl, Nat.pow_add]
      exact geometric (Nat.two_pow_pos _) (Nat.two_pow_pos _) ih
  rw [ones, ← all count, Nat.mul_div_cancel _ (by decide)]

theorem times_ones (factor : Nat) : factor * ones count = pack count fun _ => factor := by
  rw [ones_eq, Nat.mul_comm, pack_scale]
  simp only [Nat.one_mul]

theorem full_eq : full count = pack count fun _ => 2 ^ 32 - 1 := times_ones _
theorem borrow_eq : 2 ^ 32 * ones count = pack count fun _ => 2 ^ 32 := times_ones _
theorem signs_eq : signs count = pack count fun _ => 2 ^ 31 := times_ones _

/-- The number in a lane. -/
def nat (words : Words count) (index : Nat) : Nat :=
  if inside : index < count then (words ⟨index, inside⟩).toNat else 0

theorem ofWords_eq (words : Words count) : ofWords count words = pack count (nat words) := rfl

theorem nat_lt (words : Words count) (index : Nat) : nat words index < 2 ^ 32 := by
  unfold nat; split
  · exact BitVec.isLt _
  · decide

theorem nat_wide (words : Words count) (index : Nat) (_ : index < count) : nat words index < 2 ^ 64 :=
  (nat_lt words index).trans (by decide)

theorem and_full {value : Nat} : value &&& 2 ^ 32 - 1 = value % 2 ^ 32 :=
  Nat.and_two_pow_sub_one_eq_mod _ _

/-- Packed numbers are the words, if they agree in every lane. -/
theorem pack_eq {f : Nat → Nat} {words : Words count}
    (same : ∀ index : Fin count, f index = (words index).toNat) : pack count f = ofWords count words :=
  pack_congr fun k less => by rw [dite_eq_left less]; exact same ⟨k, less⟩

theorem nat_fin (words : Words count) (index : Fin count) : nat words index = (words index).toNat :=
  dite_eq_left index.isLt

theorem read_expected : ReadExpected count := fun words index => by
  rw [ofWords_eq, lane_pack (nat_wide words) index.isLt, nat_fin,
    Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem bitwise_expected : BitwiseExpected count := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · exact (pack_and (nat_wide a) (nat_wide b)).trans
      (pack_eq fun index => by simp [nat_fin, BinOp.eval])
  · exact (pack_or (nat_wide a) (nat_wide b)).trans
      (pack_eq fun index => by simp [nat_fin, BinOp.eval])
  · exact (pack_xor (nat_wide a) (nat_wide b)).trans
      (pack_eq fun index => by simp [nat_fin, BinOp.eval])

/-- The low words of numbers below `2 ^ 64`. -/
theorem pack_full {f : Nat → Nat} (small : ∀ k < count, f k < 2 ^ 64) :
    pack count f &&& full count = pack count fun k => f k % 2 ^ 32 := by
  rw [full_eq, pack_and small fun _ _ => by decide]
  exact pack_congr fun _ _ => and_full

theorem scale_eq (a : Words count) {factor : Nat} (small : factor < 2 ^ 32) :
    scale count (ofWords count a) factor = pack count fun k => nat a k * factor % 2 ^ 32 := by
  rw [scale, ofWords_eq, pack_scale, pack_full]
  exact fun k _ => (Nat.mul_lt_mul'' (nat_lt a k) small).trans_le (by decide)

theorem map2_eq (op : Nat → Nat → Nat) (a b : Words count) :
    map2 count op (ofWords count a) (ofWords count b) = pack count fun k => op (nat a k) (nat b k) :=
  pack_congr fun k less => by
    rw [read_expected a ⟨k, less⟩, read_expected b ⟨k, less⟩, nat_fin a ⟨k, less⟩,
      nat_fin b ⟨k, less⟩]

theorem uniform_sound {b : Words count} {value : Nat} (found : uniform? count (ofWords count b) = some value) :
    value < 2 ^ 32 ∧ ∀ index, (b index).toNat = value := by
  rw [uniform?] at found
  cases same : (ofWords count b).beq (ofWords count b % 2 ^ 32 * ones count) with
  | false => rw [same] at found; cases found
  | true =>
    rw [same] at found
    have found : ofWords count b % 2 ^ 32 = value := Option.some.inj found
    have small : value < 2 ^ 32 := found ▸ Nat.mod_lt _ (by decide)
    refine ⟨small, fun index => ?_⟩
    rw [← read_expected, Nat.eq_of_beq_eq_true same, found, Nat.mul_comm, ones_eq, pack_scale,
      lane_pack (fun _ _ => by rw [Nat.one_mul]; exact small.trans (by decide)) index.isLt,
      Nat.one_mul, Nat.mod_eq_of_lt small]

theorem arithmetic_expected : ArithmeticExpected count := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [add, ofWords_eq, ofWords_eq, pack_add, pack_full fun k _ => by
      have := nat_lt a k; have := nat_lt b k; omega]
    exact pack_eq fun index => by simp [nat_fin, BinOp.eval, BitVec.toNat_add]
  · rw [sub, borrow_eq, ofWords_eq, ofWords_eq, pack_add,
      pack_sub count fun k _ => (nat_lt b k).le.trans (Nat.le_add_left _ _), pack_full fun k _ => by
        have := nat_lt a k; omega]
    refine pack_eq fun index => ?_
    have := (b index).isLt
    simp only [nat_fin, BinOp.eval, BitVec.toNat_sub]
    congr 1; omega
  · rw [mul]
    split
    · rename_i factor found
      obtain ⟨small, same⟩ := uniform_sound found
      rw [scale_eq a small]
      exact pack_eq fun index => by simp [nat_fin, BinOp.eval, BitVec.toNat_mul, same]
    · split
      · rename_i factor found
        obtain ⟨small, same⟩ := uniform_sound found
        rw [scale_eq b small]
        exact pack_eq fun index => by
          simp [nat_fin, BinOp.eval, BitVec.toNat_mul, same, Nat.mul_comm]
      · rw [map2_eq]
        exact pack_eq fun index => by simp [nat_fin, BinOp.eval, BitVec.toNat_mul]

theorem shifts : Computes₂ count (shl count) BinOp.shl.eval ∧ Computes₂ count (shr count) BinOp.shr.eval := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [shl]
    split
    · rename_i amount found
      obtain ⟨-, same⟩ := uniform_sound found
      rw [scale_eq a (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))]
      exact pack_eq fun index => by
        simp [nat_fin, BinOp.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, same]
    · rw [map2_eq]
      exact pack_eq fun index => by
        simp [nat_fin, BinOp.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  · rw [shr]
    split
    · rename_i amount found
      obtain ⟨-, same⟩ := uniform_sound found
      rw [ofWords_eq, full_eq, pack_shift (Nat.mod_lt _ (by decide)).le (nat_wide a)
        fun _ _ => by decide]
      refine pack_eq fun index => ?_
      rw [and_full, nat_fin, Nat.mod_eq_of_lt (Nat.shiftRight_le _ _ |>.trans_lt (BitVec.isLt _))]
      simp [BinOp.eval, same]
    · rw [map2_eq]
      exact pack_eq fun index => by
        simp [nat_fin, BinOp.eval, Nat.shiftRight_eq_div_pow]

/-- Whether bit 32 is set in every lane. -/
theorem pack_carry {f : Nat → Nat} (small : ∀ k < count, f k < 2 ^ 33) :
    pack count f >>> 32 &&& ones count = pack count fun k => if 2 ^ 32 ≤ f k then 1 else 0 := by
  rw [ones_eq, pack_shift (Nat.le_refl _) (fun k less => (small k less).trans (by decide))
    fun _ _ => by decide]
  refine pack_congr fun k less => ?_
  have := small k less
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  split <;> omega

theorem flag_toNat (value : Bool) : (flag value).toNat = if value then 1 else 0 := by
  cases value <;> rfl

theorem nonzero_eq (a : Words count) :
    nonzero count (ofWords count a) = ofWords count fun index => flag (a index != 0) := by
  rw [nonzero, ofWords_eq, full_eq, pack_add, pack_carry fun k _ => by have := nat_lt a k; omega]
  refine pack_eq fun index => ?_
  rw [nat_fin, flag_toNat]
  by_cases zero : a index = 0
  · simp [zero]
  · have : (a index).toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
    simp only [bne_iff_ne, ne_eq, zero, not_false_eq_true, ite_true]
    rw [ite_eq_left (by omega)]

theorem ult_eq (a b : Words count) :
    ult count (ofWords count a) (ofWords count b) = ofWords count fun index => flag ((a index).ult (b index)) := by
  rw [ult, ofWords_eq, ofWords_eq, full_eq, pack_add, pack_sub count fun k _ => by
    have := nat_lt a k; omega, pack_carry fun k _ => by have := nat_lt b k; omega]
  refine pack_eq fun index => ?_
  have := (a index).isLt
  rw [nat_fin, nat_fin, flag_toNat]
  simp only [BitVec.ult, decide_eq_true_eq]
  split <;> split <;> omega

theorem xor_eq (a b : Words count) :
    ofWords count a ^^^ ofWords count b = ofWords count fun index => a index ^^^ b index := bitwise_expected.2.2 a b

theorem signs_words : signs count = ofWords count fun _ => 0x80000000 := signs_eq.trans (pack_eq fun _ => rfl)
theorem ones_words : ones count = ofWords count fun _ => 1 := ones_eq.trans (pack_eq fun _ => rfl)
theorem full_words : full count = ofWords count fun _ => 0xffffffff := full_eq.trans (pack_eq fun _ => rfl)

theorem zero_words : 0 = ofWords count fun _ => 0 := by
  have := pack_scale (fun _ => 0) 0 count
  simp only [Nat.mul_zero] at this
  exact this.trans (pack_eq fun _ => rfl)

/-- Flipping the sign bit moves the signed order to the unsigned order. -/
theorem toggle (word : Word) :
    (word ^^^ 0x80000000).toNat = (word.toNat + 2 ^ 31) % 2 ^ 32 := by
  have small := word.isLt
  have low := Nat.xor_mod_two_pow (a := word.toNat) (b := 2 ^ 31) (n := 31)
  have high := Nat.xor_div_two_pow (a := word.toNat) (b := 2 ^ 31) (n := 31)
  rw [Nat.mod_self, Nat.xor_zero] at low
  rw [Nat.div_self (by decide)] at high
  rw [BitVec.toNat_xor, show (0x80000000 : Word).toNat = 2 ^ 31 from rfl]
  generalize word.toNat ^^^ 2 ^ 31 = flipped at low high ⊢
  have : word.toNat / 2 ^ 31 = 0 ∨ word.toNat / 2 ^ 31 = 1 := by omega
  rcases this with h | h <;> rw [h] at high
  · have : flipped / 2 ^ 31 = 1 := high
    omega
  · have : flipped / 2 ^ 31 = 0 := high
    omega

/-- A shift that keeps the sign, by way of the unsigned order. -/
theorem sar_word (x : Word) {amount : Nat} (small : amount < 32) :
    ((x.toNat ^^^ 2 ^ 31) >>> amount + 2 ^ 32 - 2 ^ (31 - amount)) % 2 ^ 32 = (x.sshiftRight amount).toNat := by
  have flipped : x.toNat ^^^ 2 ^ 31 = (x.toNat + 2 ^ 31) % 2 ^ 32 := by
    rw [← toggle, BitVec.toNat_xor]
    rfl
  have signed : (((x.toNat + 2 ^ 31) % 2 ^ 32 : Nat) : Int) = x.toInt + 2 ^ 31 := by
    have := x.isLt
    rw [BitVec.toInt]
    split <;> omega
  have whole : (2147483648 : Int) = 2 ^ (31 - amount) * 2 ^ amount := by
    rw [← pow_add, show 31 - amount + amount = 31 from by omega]
    rfl
  have quotient : (((x.toNat + 2 ^ 31) % 2 ^ 32 / 2 ^ amount : Nat) : Int) = x.toInt / 2 ^ amount + 2 ^ (31 - amount) := by
    push_cast [← signed]
    push_cast at signed
    rw [signed, whole, Int.add_mul_ediv_right _ _ (by positivity)]
  have bound : 2 ^ (31 - amount) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [flipped, Nat.shiftRight_eq_div_pow, BitVec.sshiftRight, BitVec.toNat_ofInt, Int.shiftRight_eq_div_pow]
  have cast' : ((2 ^ amount : Nat) : Int) = 2 ^ amount := by push_cast; rfl
  have cast : ((2 ^ (31 - amount) : Nat) : Int) = 2 ^ (31 - amount) := by push_cast; rfl
  rw [← cast] at quotient
  rw [cast']
  generalize x.toInt / 2 ^ amount = value at quotient ⊢
  generalize (x.toNat + 2 ^ 31) % 2 ^ 32 / 2 ^ amount = high at quotient ⊢
  generalize 2 ^ (31 - amount) = sign at quotient bound ⊢
  clear cast cast' whole signed flipped
  omega

theorem sar_eq : Computes₂ count (sar count) BinOp.sar.eval := fun a b => by
  have flipped : ofWords count a ^^^ signs count = pack count fun k => nat a k ^^^ 2 ^ 31 := by
    rw [signs_eq, ofWords_eq, pack_xor (nat_wide a) fun _ _ => by decide]
  have bound (amount : Nat) : 2 ^ (31 - amount) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [sar]
  split
  · rename_i amount found
    obtain ⟨-, same⟩ := uniform_sound found
    have small (k : Nat) : nat a k ^^^ 2 ^ 31 < 2 ^ 32 := Nat.xor_lt_two_pow (nat_lt a k) (by decide)
    have shifted (k : Nat) : (nat a k ^^^ 2 ^ 31) >>> (amount % 32) < 2 ^ 32 := (Nat.shiftRight_le _ _).trans_lt (small k)
    have := bound (amount % 32)
    rw [flipped, full_eq, pack_shift (Nat.mod_lt _ (by decide)).le (fun k _ => (small k).trans (by decide)) fun _ _ => by decide, borrow_eq, times_ones,
      pack_add, pack_sub count fun k _ => by omega, ← full_eq, pack_full fun k _ => by
        have := shifted k
        rw [and_full, Nat.mod_eq_of_lt this]
        generalize (nat a k ^^^ 2 ^ 31) >>> (amount % 32) = value at this ⊢
        generalize 2 ^ (31 - amount % 32) = sign
        omega]
    refine pack_eq fun index => ?_
    rw [and_full, Nat.mod_eq_of_lt (shifted index), nat_fin, sar_word _ (Nat.mod_lt _ (by decide))]
    simp only [BinOp.eval, same]
  · rw [map2_eq]
    refine pack_eq fun index => ?_
    rw [nat_fin, nat_fin, sar_word _ (Nat.mod_lt _ (by decide))]
    rfl

theorem shift_expected : ShiftExpected count := ⟨shifts.1, shifts.2, sar_eq⟩

theorem compare_expected : CompareExpected count := by
  refine ⟨fun a b => ?_, fun a b => ?_, ult_eq, nonzero_eq⟩
  · rw [eq, xor_eq, nonzero_eq, ones_words, xor_eq]
    congr 1; funext index
    by_cases same : a index = b index
    · simp [same, flag]
    · simp [same, flag]
  · rw [slt, signs_words, xor_eq, xor_eq, ult_eq]
    congr 1; funext index
    congr 1
    simp only [BitVec.ult, BitVec.slt, toggle, BitVec.toInt]
    have := (a index).isLt
    have := (b index).isLt
    congr 1
    apply propext
    split <;> split <;> omega

theorem and_eq (a b : Words count) :
    ofWords count a &&& ofWords count b = ofWords count fun index => a index &&& b index := bitwise_expected.1 a b

theorem or_eq (a b : Words count) :
    ofWords count a ||| ofWords count b = ofWords count fun index => a index ||| b index := bitwise_expected.2.1 a b

theorem select_expected : SelectExpected count := fun c a b => by
  have chosen : nonzero count (ofWords count c) * (2 ^ 32 - 1) =
      ofWords count fun index => if c index = 0 then 0 else 0xffffffff := by
    rw [nonzero_eq, ofWords_eq, pack_scale]
    refine pack_eq fun index => ?_
    rw [nat_fin]
    by_cases zero : c index = 0
    · simp [zero, flag]
    · rw [ite_eq_right zero, show (c index != 0) = true by simpa using zero]; rfl
  have all (x : Word) : x &&& 0xffffffff = x := BitVec.and_allOnes
  rw [select, chosen, full_words, xor_eq, and_eq, and_eq, or_eq]
  congr 1; funext index
  by_cases zero : c index = 0
  · rw [ite_eq_left zero, ite_eq_left zero]
    exact (congrArg₂ (· ||| ·) BitVec.and_zero (all _)).trans BitVec.zero_or
  · simp only [ite_eq_right zero, BitVec.xor_self, all]; simp

theorem testBit_byte (table : BitVec 8) (bit : Nat) :
    table.toNat.testBit bit = table.getLsbD bit := rfl

theorem table_expected : TableExpected count := fun table a b c => by
  have term (index : Nat) : minterm count (ofWords count a) (ofWords count b) (ofWords count c) index =
      ofWords count fun lane => (if index.testBit 2 then a lane else 0xffffffff ^^^ a lane) &&&
        (if index.testBit 1 then b lane else 0xffffffff ^^^ b lane) &&&
        (if index.testBit 0 then c lane else 0xffffffff ^^^ c lane) := by
    rw [minterm, full_words, xor_eq, xor_eq, xor_eq]
    cases index.testBit 2 <;> cases index.testBit 1 <;> cases index.testBit 0 <;>
      simp only [Bool.cond_true, Bool.cond_false, and_eq, Bool.false_eq_true, ite_true, ite_false]
  have fold (list : List Nat) (start : Words count) : list.foldl (fun result index =>
      bif table.toNat.testBit index then
        result ||| minterm count (ofWords count a) (ofWords count b) (ofWords count c) index else result) (ofWords count start) =
      ofWords count fun lane => list.foldl (fun result index =>
        bif table.toNat.testBit index then
          result ||| ((if index.testBit 2 then a lane else 0xffffffff ^^^ a lane) &&&
            (if index.testBit 1 then b lane else 0xffffffff ^^^ b lane) &&&
            (if index.testBit 0 then c lane else 0xffffffff ^^^ c lane)) else result)
        (start lane) := by
    induction list generalizing start with
    | nil => rfl
    | cons index list ih =>
      rw [List.foldl_cons, term]
      cases chosen : table.toNat.testBit index
      · simp only [Bool.cond_false, ih, List.foldl_cons, chosen]
      · simp only [Bool.cond_true, or_eq, ih, List.foldl_cons, chosen]
  rw [table3, show (0 : Nat) = ofWords count fun _ => 0 from zero_words, fold]
  congr 1; funext lane
  generalize a lane = x
  generalize b lane = y
  generalize c lane = z
  refine BitVec.eq_of_getLsbD_eq fun bit less => ?_
  have high : (0xffffffff : Word).getLsbD bit = true := by
    rw [show (0xffffffff : Word) = BitVec.allOnes 32 from rfl, BitVec.getLsbD_allOnes]
    exact decide_eq_true less
  have step (chosen : Bool) (result term : Word) :
      (bif chosen then result ||| term else result).getLsbD bit =
        (result.getLsbD bit || (chosen && term.getLsbD bit)) := by cases chosen <;> simp
  rw [bitop3, BitVec.getLsbD_ofFnLE, dite_eq_left less]
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldl_cons, List.foldl_nil,
    step, BitVec.getLsbD_and, apply_ite (BitVec.getLsbD · bit), BitVec.getLsbD_xor, high,
    testBit_byte, show (0 : Word).getLsbD bit = false from BitVec.getLsbD_zero]
  cases hx : x.getLsbD bit <;> cases hy : y.getLsbD bit <;> cases hz : z.getLsbD bit <;>
    simp (decide := true)

theorem mask_expected : MaskExpected count := fun low high mask found index => by
  rw [mask?] at found
  split at found
  · rename_i first second foundLow foundHigh
    obtain ⟨small, sameLow⟩ := uniform_sound foundLow
    obtain ⟨-, sameHigh⟩ := uniform_sound foundHigh
    rw [← Option.some.inj found, pair, BitVec.toNat_append, sameLow, sameHigh,
      Nat.shiftLeft_eq, Nat.mul_comm second, ← Nat.two_pow_add_eq_or_of_lt small, Nat.add_comm]
  · cases found

theorem items_expected : ItemsExpected count := fun first room => pack_eq fun index => by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := index.isLt; omega)]

theorem any_count_expected : AnyCountExpected := fun _ =>
  ⟨read_expected, bitwise_expected, arithmetic_expected, shift_expected, compare_expected, select_expected, table_expected, items_expected, mask_expected⟩

theorem ones_same : ones 64 = Lanes.ones := by decide +kernel
theorem full_same : full 64 = Lanes.full := by rw [full, Lanes.full, ones_same]
theorem signs_same : signs 64 = Lanes.signs := by rw [signs, Lanes.signs, ones_same]

theorem uniform_same : uniform? 64 = Lanes.uniform? := by
  funext a
  rw [uniform?, Lanes.uniform?, ones_same]

theorem scale_same : scale 64 = Lanes.scale := by
  funext a factor
  rw [scale, Lanes.scale, full_same]

theorem nonzero_same : nonzero 64 = Lanes.nonzero := by
  funext a
  rw [nonzero, Lanes.nonzero, full_same, ones_same]

theorem ult_same : ult 64 = Lanes.ult := by
  funext a b
  rw [ult, Lanes.ult, full_same, ones_same]

theorem same_expected : SameExpected := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ult_same, nonzero_same, ?_, ?_, ?_⟩ <;> funext a b
  · rw [add, Lanes.add, full_same]
  · rw [sub, Lanes.sub, full_same, ones_same]
  · rw [mul, Lanes.mul, uniform_same, scale_same]
    rfl
  · rw [shl, Lanes.shl, uniform_same, scale_same]
    rfl
  · rw [shr, Lanes.shr, uniform_same, full_same]
    rfl
  · rw [eq, Lanes.eq, nonzero_same, ones_same]
  · rw [slt, Lanes.slt, ult_same, signs_same]
  · funext c
    rw [select, Lanes.select, nonzero_same, full_same]
  · funext c d
    have terms : minterm 64 = Lanes.minterm := by
      funext a b c index
      rw [minterm, Lanes.minterm, full_same]
    rw [table3, Lanes.table3, terms]
  · rw [mask?, Lanes.mask?, uniform_same]
    rfl

end AMDGPU.Lanes.Many
