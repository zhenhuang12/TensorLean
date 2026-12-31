import AMDGPU.Reconstruct.LanesSpec
import Mathlib.Tactic.Ring

/-! Each operation on packed words works on the 64 lanes separately. -/

namespace AMDGPU.Lanes

open Symbolic

section Pack

theorem pack_congr {f g : Nat → Nat} : ∀ {count : Nat}, (∀ k < count, f k = g k) →
    pack count f = pack count g
  | 0, _ => rfl
  | count + 1, same => by
    simp only [pack, same 0 (Nat.succ_pos _)]
    rw [pack_congr fun k less => same (k + 1) (Nat.succ_lt_succ less)]

theorem pack_add (f g : Nat → Nat) : ∀ count,
    pack count f + pack count g = pack count fun k => f k + g k
  | 0 => rfl
  | count + 1 => by simp only [pack, ← pack_add]; ring

theorem pack_scale (f : Nat → Nat) (factor : Nat) : ∀ count,
    pack count f * factor = pack count fun k => f k * factor
  | 0 => Nat.zero_mul _
  | count + 1 => by simp only [pack, ← pack_scale]; ring

theorem pack_sub {f g : Nat → Nat} (count : Nat) (le : ∀ k < count, g k ≤ f k) :
    pack count f - pack count g = pack count fun k => f k - g k := by
  have : pack count f = (pack count fun k => f k - g k) + pack count g := by
    rw [pack_add]; exact pack_congr fun k less => (Nat.sub_add_cancel (le k less)).symm
  omega

theorem pack_testBit {f : Nat → Nat} : ∀ {count : Nat}, (∀ k < count, f k < 2 ^ 64) →
    ∀ index, (pack count f).testBit index =
      (decide (index / 64 < count) && (f (index / 64)).testBit (index % 64))
  | 0, _, index => by simp [pack]
  | count + 1, small, index => by
    have first := small 0 (Nat.succ_pos _)
    rw [pack, Nat.add_comm, Nat.testBit_two_pow_mul_add _ first]
    split
    · rename_i less
      rw [Nat.div_eq_of_lt less, Nat.mod_eq_of_lt less]; simp
    · rename_i large
      rw [pack_testBit fun k less => small (k + 1) (Nat.succ_lt_succ less)]
      obtain ⟨rest, rfl⟩ : ∃ rest, index = rest + 64 := ⟨index - 64, by omega⟩
      simp [Nat.add_div_right]

/-- An operation on bits works on every lane. -/
theorem pack_bitwise {op : Nat → Nat → Nat} {bit : Bool → Bool → Bool}
    (bits : ∀ a b index, (op a b).testBit index = bit (a.testBit index) (b.testBit index))
    (zero : bit false false = false) {f g : Nat → Nat} {count : Nat}
    (smallF : ∀ k < count, f k < 2 ^ 64) (smallG : ∀ k < count, g k < 2 ^ 64) :
    op (pack count f) (pack count g) = pack count fun k => op (f k) (g k) := by
  have small : ∀ k < count, op (f k) (g k) < 2 ^ 64 := fun k less =>
    Nat.lt_pow_two_of_testBit _ fun index large => by
      rw [bits, Nat.testBit_lt_two_pow ((smallF k less).trans_le (Nat.pow_le_pow_right
          (by simp) large)),
        Nat.testBit_lt_two_pow ((smallG k less).trans_le (Nat.pow_le_pow_right
            (by simp) large)), zero]
  refine Nat.eq_of_testBit_eq fun index => ?_
  rw [bits, pack_testBit smallF, pack_testBit smallG, pack_testBit small, bits]
  cases decide (index / 64 < count) <;> simp [zero]

theorem pack_and {f g : Nat → Nat} {count : Nat} (smallF : ∀ k < count, f k < 2 ^ 64)
    (smallG : ∀ k < count, g k < 2 ^ 64) :
    pack count f &&& pack count g = pack count fun k => f k &&& g k :=
  pack_bitwise (bit := (· && ·)) Nat.testBit_and rfl smallF smallG

theorem pack_or {f g : Nat → Nat} {count : Nat} (smallF : ∀ k < count, f k < 2 ^ 64)
    (smallG : ∀ k < count, g k < 2 ^ 64) :
    pack count f ||| pack count g = pack count fun k => f k ||| g k :=
  pack_bitwise (bit := (· || ·)) Nat.testBit_or rfl smallF smallG

theorem pack_xor {f g : Nat → Nat} {count : Nat} (smallF : ∀ k < count, f k < 2 ^ 64)
    (smallG : ∀ k < count, g k < 2 ^ 64) :
    pack count f ^^^ pack count g = pack count fun k => f k ^^^ g k :=
  pack_bitwise (bit := (· ^^ ·)) Nat.testBit_xor rfl smallF smallG

/-- After a shift by at most 32 bits, the low word of a lane has no bit of the next lane. -/
theorem pack_shift {f g : Nat → Nat} {count shift : Nat} (within : shift ≤ 32)
    (smallF : ∀ k < count, f k < 2 ^ 64) (smallG : ∀ k < count, g k < 2 ^ 32) :
    pack count f >>> shift &&& pack count g = pack count fun k => f k >>> shift &&& g k := by
  have wideG : ∀ k < count, g k < 2 ^ 64 := fun k less => (smallG k less).trans (by decide)
  have small : ∀ k < count, f k >>> shift &&& g k < 2 ^ 64 := fun k less =>
    Nat.and_le_right.trans_lt (wideG k less)
  refine Nat.eq_of_testBit_eq fun index => ?_
  rw [Nat.testBit_and, Nat.testBit_shiftRight, pack_testBit smallF, pack_testBit wideG,
    pack_testBit small, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases inside : index / 64 < count
  · by_cases low : index % 64 < 32
    · rw [show (shift + index) / 64 = index / 64 by omega,
        show (shift + index) % 64 = shift + index % 64 by omega]
      simp [inside]
    · rw [Nat.testBit_lt_two_pow (x := g (index / 64))
        ((smallG _ inside).trans_le (Nat.pow_le_pow_right (by simp) (by omega)))]
      simp
  · simp [inside]

theorem lane_pack {f : Nat → Nat} {count index : Nat} (small : ∀ k < count, f k < 2 ^ 64)
    (inside : index < count) : lane (pack count f) index = f index % 2 ^ 32 := by
  refine Nat.eq_of_testBit_eq fun bit => ?_
  rw [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, pack_testBit small,
    Nat.testBit_mod_two_pow]
  by_cases low : bit < 32
  · rw [show (64 * index + bit) / 64 = index by omega, show (64 * index + bit) % 64 = bit by omega]
    simp [inside]
  · simp [low]

end Pack

/-! ### Words -/

theorem ones_eq : ones = pack 64 fun _ => 1 := by decide +kernel
theorem full_eq : full = pack 64 fun _ => 2 ^ 32 - 1 := by decide +kernel
theorem borrow_eq : 2 ^ 32 * ones = pack 64 fun _ => 2 ^ 32 := by decide +kernel
theorem signs_eq : signs = pack 64 fun _ => 2 ^ 31 := by decide +kernel

/-- The number in a lane. -/
def nat (words : LaneWord) (index : Nat) : Nat :=
  if inside : index < 64 then (words ⟨index, inside⟩).toNat else 0

theorem ofWords_eq (words : LaneWord) : ofWords words = pack 64 (nat words) := rfl

theorem nat_lt (words : LaneWord) (index : Nat) : nat words index < 2 ^ 32 := by
  unfold nat; split
  · exact BitVec.isLt _
  · decide

theorem nat_wide (words : LaneWord) (index : Nat) (_ : index < 64) : nat words index < 2 ^ 64 :=
  (nat_lt words index).trans (by decide)

theorem and_full {value : Nat} : value &&& 2 ^ 32 - 1 = value % 2 ^ 32 :=
  Nat.and_two_pow_sub_one_eq_mod _ _

/-- Packed numbers are the words, if they agree in every lane. -/
theorem pack_eq {f : Nat → Nat} {words : LaneWord}
    (same : ∀ index : Fin 64, f index = (words index).toNat) : pack 64 f = ofWords words :=
  pack_congr fun k less => by rw [dite_eq_left less]; exact same ⟨k, less⟩

theorem nat_fin (words : LaneWord) (index : Fin 64) : nat words index = (words index).toNat :=
  dite_eq_left index.isLt

theorem read_expected : ReadExpected := fun words index => by
  rw [ofWords_eq, lane_pack (nat_wide words) index.isLt, nat_fin,
    Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem bitwise_expected : BitwiseExpected := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · exact (pack_and (nat_wide a) (nat_wide b)).trans
      (pack_eq fun index => by simp [nat_fin, BinOp.eval])
  · exact (pack_or (nat_wide a) (nat_wide b)).trans
      (pack_eq fun index => by simp [nat_fin, BinOp.eval])
  · exact (pack_xor (nat_wide a) (nat_wide b)).trans
      (pack_eq fun index => by simp [nat_fin, BinOp.eval])

/-- The low words of numbers below `2 ^ 64`. -/
theorem pack_full {f : Nat → Nat} (small : ∀ k < 64, f k < 2 ^ 64) :
    pack 64 f &&& full = pack 64 fun k => f k % 2 ^ 32 := by
  rw [full_eq, pack_and small fun _ _ => by decide]
  exact pack_congr fun _ _ => and_full

theorem scale_eq (a : LaneWord) {factor : Nat} (small : factor < 2 ^ 32) :
    scale (ofWords a) factor = pack 64 fun k => nat a k * factor % 2 ^ 32 := by
  rw [scale, ofWords_eq, pack_scale, pack_full]
  exact fun k _ => (Nat.mul_lt_mul'' (nat_lt a k) small).trans_le (by decide)

theorem map2_eq (op : Nat → Nat → Nat) (a b : LaneWord) :
    map2 op (ofWords a) (ofWords b) = pack 64 fun k => op (nat a k) (nat b k) :=
  pack_congr fun k less => by
    rw [read_expected a ⟨k, less⟩, read_expected b ⟨k, less⟩, nat_fin a ⟨k, less⟩,
      nat_fin b ⟨k, less⟩]

theorem uniform_sound {b : LaneWord} {value : Nat} (found : uniform? (ofWords b) = some value) :
    value < 2 ^ 32 ∧ ∀ index, (b index).toNat = value := by
  rw [uniform?] at found
  cases same : (ofWords b).beq (ofWords b % 2 ^ 32 * ones) with
  | false => rw [same] at found; cases found
  | true =>
    rw [same] at found
    have found : ofWords b % 2 ^ 32 = value := Option.some.inj found
    have small : value < 2 ^ 32 := found ▸ Nat.mod_lt _ (by decide)
    refine ⟨small, fun index => ?_⟩
    rw [← read_expected, Nat.eq_of_beq_eq_true same, found, Nat.mul_comm, ones_eq, pack_scale,
      lane_pack (fun _ _ => by rw [Nat.one_mul]; exact small.trans (by decide)) index.isLt,
      Nat.one_mul, Nat.mod_eq_of_lt small]

theorem arithmetic_expected : ArithmeticExpected := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [add, ofWords_eq, ofWords_eq, pack_add, pack_full fun k _ => by
      have := nat_lt a k; have := nat_lt b k; omega]
    exact pack_eq fun index => by simp [nat_fin, BinOp.eval, BitVec.toNat_add]
  · rw [sub, borrow_eq, ofWords_eq, ofWords_eq, pack_add,
      pack_sub 64 fun k _ => (nat_lt b k).le.trans (Nat.le_add_left _ _), pack_full fun k _ => by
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

theorem shift_expected : ShiftExpected := by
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
theorem pack_carry {f : Nat → Nat} (small : ∀ k < 64, f k < 2 ^ 33) :
    pack 64 f >>> 32 &&& ones = pack 64 fun k => if 2 ^ 32 ≤ f k then 1 else 0 := by
  rw [ones_eq, pack_shift (Nat.le_refl _) (fun k less => (small k less).trans (by decide))
    fun _ _ => by decide]
  refine pack_congr fun k less => ?_
  have := small k less
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  split <;> omega

theorem flag_toNat (value : Bool) : (flag value).toNat = if value then 1 else 0 := by
  cases value <;> rfl

theorem nonzero_eq (a : LaneWord) :
    nonzero (ofWords a) = ofWords fun index => flag (a index != 0) := by
  rw [nonzero, ofWords_eq, full_eq, pack_add, pack_carry fun k _ => by have := nat_lt a k; omega]
  refine pack_eq fun index => ?_
  rw [nat_fin, flag_toNat]
  by_cases zero : a index = 0
  · simp [zero]
  · have : (a index).toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
    simp only [bne_iff_ne, ne_eq, zero, not_false_eq_true, ite_true]
    rw [ite_eq_left (by omega)]

theorem ult_eq (a b : LaneWord) :
    ult (ofWords a) (ofWords b) = ofWords fun index => flag ((a index).ult (b index)) := by
  rw [ult, ofWords_eq, ofWords_eq, full_eq, pack_add, pack_sub 64 fun k _ => by
    have := nat_lt a k; omega, pack_carry fun k _ => by have := nat_lt b k; omega]
  refine pack_eq fun index => ?_
  have := (a index).isLt
  rw [nat_fin, nat_fin, flag_toNat]
  simp only [BitVec.ult, decide_eq_true_eq]
  split <;> split <;> omega

theorem xor_eq (a b : LaneWord) :
    ofWords a ^^^ ofWords b = ofWords fun index => a index ^^^ b index := bitwise_expected.2.2 a b

theorem signs_words : signs = ofWords fun _ => 0x80000000 := by decide +kernel
theorem ones_words : ones = ofWords fun _ => 1 := by decide +kernel
theorem full_words : full = ofWords fun _ => 0xffffffff := by decide +kernel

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

theorem compare_expected : CompareExpected := by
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

theorem and_eq (a b : LaneWord) :
    ofWords a &&& ofWords b = ofWords fun index => a index &&& b index := bitwise_expected.1 a b

theorem or_eq (a b : LaneWord) :
    ofWords a ||| ofWords b = ofWords fun index => a index ||| b index := bitwise_expected.2.1 a b

theorem select_expected : SelectExpected := fun c a b => by
  have chosen : nonzero (ofWords c) * (2 ^ 32 - 1) =
      ofWords fun index => if c index = 0 then 0 else 0xffffffff := by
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

theorem table_expected : TableExpected := fun table a b c => by
  have term (index : Nat) : minterm (ofWords a) (ofWords b) (ofWords c) index =
      ofWords fun lane => (if index.testBit 2 then a lane else 0xffffffff ^^^ a lane) &&&
        (if index.testBit 1 then b lane else 0xffffffff ^^^ b lane) &&&
        (if index.testBit 0 then c lane else 0xffffffff ^^^ c lane) := by
    rw [minterm, full_words, xor_eq, xor_eq, xor_eq]
    cases index.testBit 2 <;> cases index.testBit 1 <;> cases index.testBit 0 <;>
      simp only [Bool.cond_true, Bool.cond_false, and_eq, Bool.false_eq_true, ite_true, ite_false]
  have fold (list : List Nat) (start : LaneWord) : list.foldl (fun result index =>
      bif table.toNat.testBit index then
        result ||| minterm (ofWords a) (ofWords b) (ofWords c) index else result) (ofWords start) =
      ofWords fun lane => list.foldl (fun result index =>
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
  rw [table3, show (0 : Nat) = ofWords fun _ => 0 by decide +kernel, fold]
  congr 1; funext lane
  generalize a lane = x
  generalize b lane = y
  generalize c lane = z
  refine BitVec.eq_of_getLsbD_eq fun bit less => ?_
  have ones : (0xffffffff : Word).getLsbD bit = true := by
    rw [show (0xffffffff : Word) = BitVec.allOnes 32 from rfl, BitVec.getLsbD_allOnes]
    exact decide_eq_true less
  have step (chosen : Bool) (result term : Word) :
      (bif chosen then result ||| term else result).getLsbD bit =
        (result.getLsbD bit || (chosen && term.getLsbD bit)) := by cases chosen <;> simp
  rw [bitop3, BitVec.getLsbD_ofFnLE, dite_eq_left less]
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldl_cons, List.foldl_nil,
    step, BitVec.getLsbD_and, apply_ite (BitVec.getLsbD · bit), BitVec.getLsbD_xor, ones,
    testBit_byte, show (0 : Word).getLsbD bit = false from BitVec.getLsbD_zero]
  cases hx : x.getLsbD bit <;> cases hy : y.getLsbD bit <;> cases hz : z.getLsbD bit <;>
    simp (decide := true)

theorem mask_expected : MaskExpected := fun low high mask found index => by
  rw [mask?] at found
  split at found
  · rename_i first second foundLow foundHigh
    obtain ⟨small, sameLow⟩ := uniform_sound foundLow
    obtain ⟨-, sameHigh⟩ := uniform_sound foundHigh
    rw [← Option.some.inj found, pair, BitVec.toNat_append, sameLow, sameHigh,
      Nat.shiftLeft_eq, Nat.mul_comm second, ← Nat.two_pow_add_eq_or_of_lt small, Nat.add_comm]
  · cases found

end AMDGPU.Lanes
