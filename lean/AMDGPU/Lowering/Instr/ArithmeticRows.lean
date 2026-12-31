import AMDGPU.Lowering.Instr.IntegerRowsSpec
import AMDGPU.Lowering.Instr.OpsProof
import AMDGPU.Lowering.Instr.Straight

/-!
Proofs for the PTX integer arithmetic. `implements` reduces each instruction to the words its code
computes. The rest is arithmetic on their unsigned values.
-/

namespace AMDGPU.Lowering.Rows

/-! ### Words read by type -/

/-- A word read as a signed or unsigned integer. -/
def reading (signed : Bool) (a : Word) : Int := if signed then a.toInt else a.toNat

theorem toInt_cases (a : Word) :
    a.toInt = if 2 ^ 31 ≤ a.toNat then (a.toNat : Int) - 2 ^ 32 else (a.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs <;> omega

theorem reading_word (signed : Bool) (a : Word) :
    IntType.read ⟨signed, .w32⟩ a.toNat = reading signed a := by
  cases signed
  · rfl
  · exact (toInt_cases a).symm

/-- A word is its reading modulo `2 ^ 32`. -/
theorem wrap_reading (signed : Bool) (a : Word) : RegWidth.wrap .w32 (reading signed a) = a.toNat := by
  have := a.isLt
  cases signed <;> simp only [reading, RegWidth.wrap, RegWidth.bits, toInt_cases, Bool.false_eq_true, ite_false, ite_true]
  · omega
  · split_ifs <;> omega

theorem wrap_reading_half (signed : Bool) (a : Word) :
    RegWidth.wrap .w16 (reading signed a) = a.toNat % 2 ^ 16 := by
  have := a.isLt
  cases signed <;> simp only [reading, RegWidth.wrap, RegWidth.bits, toInt_cases, Bool.false_eq_true, ite_false, ite_true]
  · omega
  · split_ifs <;> omega

/-- What `narrow` computes. -/
def extended (signed : Bool) (a : Word) : Word :=
  if signed then bfeI32 a 0 16 else 0xffff &&& a

theorem extended_reading (signed : Bool) (a : Word) :
    reading signed (extended signed a) = IntType.read ⟨signed, .w16⟩ (a.toNat % 2 ^ 16) := by
  cases signed
  · have : ((0xffff : Word) &&& a).toNat = a.toNat % 2 ^ 16 := by
      rw [BitVec.toNat_and, Nat.and_comm]
      exact Nat.and_two_pow_sub_one_eq_mod a.toNat 16
    simp only [reading, extended, Bool.false_eq_true, ite_false, this]
    rfl
  · have shifted : (a <<< 16).toNat = a.toNat % 2 ^ 16 * 2 ^ 16 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
    have value : (extended true a) = (a <<< 16).sshiftRight 16 := by
      change ((a.sshiftRight 0) <<< 16).sshiftRight 16 = _
      rw [BitVec.sshiftRight_zero]
    simp only [reading, ite_true, value]
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, toInt_cases, shifted]
    simp only [IntType.read, ite_true, RegWidth.toSigned, RegWidth.bits]
    split_ifs <;> omega

theorem narrow_eval (signed : Bool) (sources : List Word) (bits : List Bool) (active : Bool) (env : Env)
    (a : Arg) : (narrow signed a).eval sources bits active env =
      ([extended signed (a.eval sources env)], []) := by
  cases signed <;> rfl

theorem reading_min (signed : Bool) (a b : Word) :
    reading signed ((if signed then VOp2.minI32 else .minU32).eval a b) =
      min (reading signed a) (reading signed b) := by
  obtain ⟨int, _, nat, _⟩ := Ops.min_max_expected a b
  cases signed
  · exact (congrArg Nat.cast nat).trans (Nat.cast_min _ _)
  · exact int

theorem reading_max (signed : Bool) (a b : Word) :
    reading signed ((if signed then VOp2.maxI32 else .maxU32).eval a b) =
      max (reading signed a) (reading signed b) := by
  obtain ⟨_, int, _, nat⟩ := Ops.min_max_expected a b
  cases signed
  · exact (congrArg Nat.cast nat).trans (Nat.cast_max _ _)
  · exact int

theorem reading_zero (signed : Bool) : reading signed 0 = 0 := by cases signed <;> rfl

/-! ### Two words as one value -/

/-- The value of a 64-bit register, read by type. -/
def readingWide (signed : Bool) (low high : Word) : Int := reading signed high * 2 ^ 32 + low.toNat

theorem read_wide (signed : Bool) (low high : Word) :
    IntType.read ⟨signed, .w64⟩ (low.toNat + 2 ^ 32 * high.toNat) = readingWide signed low high := by
  have := low.isLt
  cases signed <;> simp only [IntType.read, readingWide, reading, RegWidth.toSigned, RegWidth.bits, toInt_cases,
    Bool.false_eq_true, ite_false, ite_true]
  · push_cast; ring
  · split_ifs <;> omega

theorem wrap_readingWide (signed : Bool) (low high : Word) :
    RegWidth.wrap .w64 (readingWide signed low high) = low.toNat + 2 ^ 32 * high.toNat := by
  have := low.isLt
  have := high.isLt
  cases signed <;> simp only [RegWidth.wrap, readingWide, reading, RegWidth.bits, toInt_cases,
    Bool.false_eq_true, ite_false, ite_true]
  · omega
  · split_ifs <;> omega

theorem compare_reading (signed : Bool) (compare : Ops.Compare) (a b : Word) :
    (compareFor signed compare).eval a b =
      compareValue compare (reading signed a) (reading signed b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := Ops.compare_expected a b
  cases signed <;> cases compare <;>
    simp only [compareFor, VCmp.eval, compareValue, reading, Bool.false_eq_true, ite_false, ite_true, *] <;>
    simp

/-- What the last mask of `lessWide` holds. -/
def lessMask (signed : Bool) (aLow aHigh bLow bHigh : Word) : Bool :=
  (compareFor signed .lt).eval aHigh bHigh ||
    ((VCmp.u32 .eq).eval aHigh bHigh && (VCmp.u32 .lt).eval aLow bLow)

theorem less_reading (signed : Bool) (aLow aHigh bLow bHigh : Word) :
    lessMask signed aLow aHigh bLow bHigh =
      decide (readingWide signed aLow aHigh < readingWide signed bLow bHigh) := by
  have := aLow.isLt
  have := bLow.isLt
  have equal := compare_reading signed .eq aHigh bHigh
  have equal' : (compareFor signed .eq).eval aHigh bHigh = (VCmp.u32 .eq).eval aHigh bHigh := by
    cases signed <;> rfl
  have low := compare_reading false .lt aLow bLow
  change (VCmp.u32 .lt).eval aLow bLow = _ at low
  rw [lessMask, compare_reading, ← equal', equal, low]
  have unsigned : ∀ a : Word, reading false a = a.toNat := fun _ => rfl
  simp only [compareValue, readingWide, unsigned]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine Iff.trans ?_ decide_eq_true_iff.symm
  omega

/-! ### Sums with a carry -/

theorem add_carry (a b : Word) (flag : Bool) :
    (Ops.addcU32 a b flag).1.toNat = (a.toNat + b.toNat + flag.toNat) % 2 ^ 32 ∧
      (Ops.addcU32 a b flag).2 = decide (2 ^ 32 ≤ a.toNat + b.toNat + flag.toNat) :=
  ⟨by simp [Ops.addcU32], rfl⟩

theorem sub_borrow (a b : Word) (flag : Bool) :
    ((Ops.subbU32 a b flag).1.toNat : Int) =
        ((a.toNat : Int) - b.toNat - flag.toNat) % 2 ^ 32 ∧
      (Ops.subbU32 a b flag).2 = decide ((a.toNat : Int) - b.toNat - flag.toNat < 0) := by
  have exact := (Ops.carry_expected a b flag).2
  have := (Ops.subbU32 a b flag).1.isLt
  have borrow : (Ops.subbU32 a b flag).2 = decide ((a.toNat : Int) - b.toNat - flag.toNat < 0) := by
    simp only [Ops.subbU32]
    apply decide_eq_decide.mpr
    omega
  refine ⟨?_, borrow⟩
  have := Bool.toNat_le (Ops.subbU32 a b flag).2
  omega

/-- A 64-bit sum from two words. -/
theorem sum_wide (aLow aHigh bLow bHigh : Word) (flag : Bool) :
    let low := Ops.addcU32 aLow bLow flag
    let high := Ops.addcU32 aHigh bHigh low.2
    let sum := aLow.toNat + 2 ^ 32 * aHigh.toNat + (bLow.toNat + 2 ^ 32 * bHigh.toNat) + flag.toNat
    low.1.toNat + 2 ^ 32 * high.1.toNat = sum % 2 ^ 64 ∧ high.2 = decide (2 ^ 64 ≤ sum) := by
  intro low high sum
  have first := (Ops.carry_expected aLow bLow flag).1
  have second := (Ops.carry_expected aHigh bHigh low.2).1
  have := low.1.isLt
  have := high.1.isLt
  have := Bool.toNat_le high.2
  change low.1.toNat + 2 ^ 32 * low.2.toNat = _ at first
  change high.1.toNat + 2 ^ 32 * high.2.toNat = _ at second
  refine ⟨by omega, ?_⟩
  cases carry : high.2 <;> simp only [carry, Bool.toNat_true, Bool.toNat_false] at second <;>
    symm <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

theorem difference_wide (aLow aHigh bLow bHigh : Word) (flag : Bool) :
    let low := Ops.subbU32 aLow bLow flag
    let high := Ops.subbU32 aHigh bHigh low.2
    let difference : Int := ((aLow.toNat + 2 ^ 32 * aHigh.toNat : Nat) : Int) -
      (bLow.toNat + 2 ^ 32 * bHigh.toNat : Nat) - flag.toNat
    ((low.1.toNat + 2 ^ 32 * high.1.toNat : Nat) : Int) = difference % 2 ^ 64 ∧
      high.2 = decide (difference < 0) := by
  intro low high difference
  have first := (Ops.carry_expected aLow bLow flag).2
  have second := (Ops.carry_expected aHigh bHigh low.2).2
  have := low.1.isLt
  have := high.1.isLt
  have := Bool.toNat_le high.2
  change (low.1.toNat : Int) - 2 ^ 32 * low.2.toNat = _ at first
  change (high.1.toNat : Int) - 2 ^ 32 * high.2.toNat = _ at second
  refine ⟨by omega, ?_⟩
  cases borrow : high.2 <;> simp only [borrow, Bool.toNat_true, Bool.toNat_false] at second <;>
    symm <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

/-! ### Products -/

theorem mulHi_nat (a b : Word) : (Ops.mulHiU32 a b).toNat = a.toNat * b.toNat / 2 ^ 32 :=
  (Ops.wide_multiply_expected a b).1

theorem mulLo_nat (a b : Word) : (VOp2.mulLoU32.eval a b).toNat = a.toNat * b.toNat % 2 ^ 32 :=
  BitVec.toNat_mul ..

/-- Both words of a product of words, read by type. -/
theorem product_wide (signed : Bool) (a b : Word) :
    (VOp2.mulLoU32.eval a b).toNat +
        2 ^ 32 * ((if signed then VOp2.mulHiI32 else .mulHiU32).eval a b).toNat =
      RegWidth.wrap .w64 (reading signed a * reading signed b) := by
  have low := mulLo_nat a b
  cases signed
  · have high := mulHi_nat a b
    have small : a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' a.isLt b.isLt
    change _ + 2 ^ 32 * (Ops.mulHiU32 a b).toNat = ((a.toNat : Int) * (b.toNat : Int) % 2 ^ 64).toNat
    rw [low, high, ← Nat.cast_mul]
    generalize a.toNat * b.toNat = p at *
    omega
  · have high := (Ops.wide_multiply_expected a b).2.1
    obtain ⟨least, most⟩ := Ops.product_bounds a b
    have congruent : ((a.toNat * b.toNat : Nat) : Int) % 2 ^ 32 = a.toInt * b.toInt % 2 ^ 32 := by
      have ha : (a.toNat : Int) % 2 ^ 32 = a.toInt % 2 ^ 32 := by rw [toInt_cases]; split_ifs <;> omega
      have hb : (b.toNat : Int) % 2 ^ 32 = b.toInt % 2 ^ 32 := by rw [toInt_cases]; split_ifs <;> omega
      rw [Nat.cast_mul, Int.mul_emod, ha, hb, ← Int.mul_emod]
    change _ + 2 ^ 32 * (Ops.mulHiI32 a b).toNat = (a.toInt * b.toInt % 2 ^ 64).toNat
    have value := toInt_cases (Ops.mulHiI32 a b)
    have := (Ops.mulHiI32 a b).isLt
    rw [high] at value
    rw [low]
    generalize a.toInt * b.toInt = p at *
    generalize a.toNat * b.toNat = q at *
    split_ifs at value <;> omega

/-- The low 64 bits of a 64-bit product. -/
theorem low_product (aLow aHigh bLow bHigh : Word) :
    (VOp2.mulLoU32.eval aLow bLow).toNat + 2 ^ 32 * (VOp3.add3.eval (VOp2.mulHiU32.eval aLow bLow)
        (VOp2.mulLoU32.eval aLow bHigh) (VOp2.mulLoU32.eval aHigh bLow)).toNat =
      (aLow.toNat + 2 ^ 32 * aHigh.toNat) * (bLow.toNat + 2 ^ 32 * bHigh.toNat) % 2 ^ 64 := by
  have expand : (aLow.toNat + 2 ^ 32 * aHigh.toNat) * (bLow.toNat + 2 ^ 32 * bHigh.toNat) =
      aLow.toNat * bLow.toNat + 2 ^ 32 * (aLow.toNat * bHigh.toNat) +
        2 ^ 32 * (aHigh.toNat * bLow.toNat) + 2 ^ 64 * (aHigh.toNat * bHigh.toNat) := by ring
  have high : (VOp2.mulHiU32.eval aLow bLow).toNat = _ := mulHi_nat aLow bLow
  have small : aLow.toNat * bLow.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' aLow.isLt bLow.isLt
  rw [expand, VOp3.eval, BitVec.toNat_add, BitVec.toNat_add, mulLo_nat, mulLo_nat, mulLo_nat, high]
  generalize aLow.toNat * bLow.toNat = p at *
  generalize aLow.toNat * bHigh.toNat = q
  generalize aHigh.toNat * bLow.toNat = s
  generalize aHigh.toNat * bHigh.toNat = t
  omega

/-! ### Reducing an instruction to its words -/

/-- An instruction with one result register and no predicate. -/
theorem implements_word {code : Code} {inputs : List RegWidth} {output : RegWidth}
    {result : List Nat → Option (List Nat × List Bool)} (closed : code.Closed 0)
    (size : code.words.length = output.regs) (small : code.Allocatable) (noMasks : code.masks = [])
    (correct : ∀ sources : List Word, sources.length = regCount inputs →
      result (values inputs sources) = word (output.value (code.eval sources []).1)) :
    Implements code inputs 0 [output] fun operands _ => result operands := by
  refine implements closed (by simpa [regCount] using size) small ?_
  intro sources bits count none expected found
  obtain rfl := List.length_eq_zero_iff.mp none
  rw [correct sources count] at found
  cases found
  exact ⟨rfl, by simp [Code.eval, noMasks]⟩

theorem word_congr {a b : Nat} (same : a = b) : word a = word b := by rw [same]

/-! ### The instructions -/

theorem bitwise_wrap (width : RegWidth) (value : Nat) (small : value < 2 ^ width.bits) :
    width.wrap value = value := by
  cases width <;> simp only [RegWidth.wrap, RegWidth.bits] at * <;> omega

theorem wrap_read (signed : Bool) (width : RegWidth) (value : Nat) (small : value < 2 ^ width.bits) :
    width.wrap (IntType.read ⟨signed, width⟩ value) = value := by
  cases signed <;> cases width <;>
    simp only [IntType.read, RegWidth.toSigned, RegWidth.wrap, RegWidth.bits, Bool.false_eq_true, ite_false,
      ite_true] at * <;> (try split_ifs) <;> omega

/-- `and`, `or` and `xor` act on each part of a number. -/
theorem split_bits (op : Nat → Nat → Nat) (bitOp : Bool → Bool → Bool) (idle : bitOp false false = false)
    (spec : ∀ x y i, (op x y).testBit i = bitOp (x.testBit i) (y.testBit i))
    (aLow aHigh bLow bHigh : Nat) (smallA : aLow < 2 ^ 32) (smallB : bLow < 2 ^ 32) :
    op (aLow + 2 ^ 32 * aHigh) (bLow + 2 ^ 32 * bHigh) = op aLow bLow + 2 ^ 32 * op aHigh bHigh := by
  have small : op aLow bLow < 2 ^ 32 := by
    apply Nat.lt_pow_two_of_testBit
    intro i large
    rw [spec, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le smallA (Nat.pow_le_pow_right (by omega) large)),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le smallB (Nat.pow_le_pow_right (by omega) large)), idle]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [spec, Nat.add_comm aLow, Nat.add_comm bLow, Nat.add_comm (op aLow bLow),
    Nat.testBit_two_pow_mul_add _ smallA, Nat.testBit_two_pow_mul_add _ smallB,
    Nat.testBit_two_pow_mul_add _ small]
  split <;> rw [spec]

theorem half_bits (op : Nat → Nat → Nat) (bitOp : Bool → Bool → Bool) (idle : bitOp false false = false)
    (spec : ∀ x y i, (op x y).testBit i = bitOp (x.testBit i) (y.testBit i)) (a b : Nat) :
    op (a % 2 ^ 16) (b % 2 ^ 16) = op a b % 2 ^ 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [spec, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, spec]
  by_cases low : i < 16 <;> simp [low, idle]

theorem value_bound (width : RegWidth) (words : List Word) : width.value words < 2 ^ width.bits := by
  have first := (words.getD 0 0).isLt
  have second := (words.getD 1 0).isLt
  cases width <;> simp only [RegWidth.value, RegWidth.bits] <;> omega

theorem wrap_half (signed : Bool) (a : Word) :
    RegWidth.wrap .w16 (IntType.read ⟨signed, .w16⟩ (a.toNat % 2 ^ 16)) = a.toNat % 2 ^ 16 :=
  wrap_read signed .w16 _ (value_bound .w16 [a])

theorem wrap_word (signed : Bool) (a : Word) :
    RegWidth.wrap .w32 (IntType.read ⟨signed, .w32⟩ a.toNat) = a.toNat := wrap_read signed .w32 _ a.isLt

theorem wrap_wide (signed : Bool) (low high : Word) :
    RegWidth.wrap .w64 (IntType.read ⟨signed, .w64⟩ (low.toNat + 2 ^ 32 * high.toNat)) =
      low.toNat + 2 ^ 32 * high.toNat := wrap_read signed .w64 _ (value_bound .w64 [low, high])

/-- The three bitwise operations on every width. -/
theorem bitwise_row (op : VOp2) (natOp : Nat → Nat → Nat) (bitOp : Bool → Bool → Bool)
    (idle : bitOp false false = false)
    (spec : ∀ x y i, (natOp x y).testBit i = bitOp (x.testBit i) (y.testBit i))
    (onWords : ∀ a b : Word, (op.eval a b).toNat = natOp a.toNat b.toNat) (type : IntType) :
    Implements (if type.width = .w64 then eachWord op else oneOp op) [type.width, type.width] 0 [type.width]
      fun operands _ => match operands with
        | [a, b] => word (type.width.wrap
            (natOp (type.width.wrap (type.read a)) (type.width.wrap (type.read b)) : Nat))
        | _ => none := by
  obtain ⟨signed, width⟩ := type
  cases width
  · refine implements_word (by
    cases op <;> cases signed <;> first | decide | (rename_i target; cases target <;> decide)) rfl (by
    cases op <;> cases signed <;> first | decide | (rename_i target; cases target <;> decide)) rfl fun sources count => ?_
    match sources, count with
    | [a, b], _ =>
      have result := value_bound .w16 [op.eval a b]
      change word _ = word ((op.eval a b).toNat % 2 ^ 16)
      apply word_congr
      change RegWidth.wrap .w16 (natOp (RegWidth.wrap .w16 (IntType.read ⟨signed, .w16⟩ (a.toNat % 2 ^ 16)))
        (RegWidth.wrap .w16 (IntType.read ⟨signed, .w16⟩ (b.toNat % 2 ^ 16))) : Nat) = _
      rw [wrap_half, wrap_half,
        half_bits natOp bitOp idle spec, ← onWords]
      exact bitwise_wrap .w16 _ result
  · refine implements_word (by
    cases op <;> cases signed <;> first | decide | (rename_i target; cases target <;> decide)) rfl (by
    cases op <;> cases signed <;> first | decide | (rename_i target; cases target <;> decide)) rfl fun sources count => ?_
    match sources, count with
    | [a, b], _ =>
      apply word_congr
      change RegWidth.wrap .w32 (natOp (RegWidth.wrap .w32 (IntType.read ⟨signed, .w32⟩ a.toNat))
        (RegWidth.wrap .w32 (IntType.read ⟨signed, .w32⟩ b.toNat)) : Nat) = (op.eval a b).toNat
      rw [wrap_word, wrap_word, ← onWords]
      exact bitwise_wrap .w32 _ (op.eval a b).isLt
  · refine implements_word (by
    cases op <;> cases signed <;> first | decide | (rename_i target; cases target <;> decide)) rfl (by
    cases op <;> cases signed <;> first | decide | (rename_i target; cases target <;> decide)) rfl fun sources count => ?_
    match sources, count with
    | [aLow, aHigh, bLow, bHigh], _ =>
      have result := value_bound .w64 [op.eval aLow bLow, op.eval aHigh bHigh]
      apply word_congr
      change RegWidth.wrap .w64 (natOp
        (RegWidth.wrap .w64 (IntType.read ⟨signed, .w64⟩ (aLow.toNat + 2 ^ 32 * aHigh.toNat)))
        (RegWidth.wrap .w64 (IntType.read ⟨signed, .w64⟩ (bLow.toNat + 2 ^ 32 * bHigh.toNat))) : Nat) =
          (op.eval aLow bLow).toNat + 2 ^ 32 * (op.eval aHigh bHigh).toNat
      rw [wrap_wide, wrap_wide,
        split_bits natOp bitOp idle spec _ _ _ _ aLow.isLt bLow.isLt, ← onWords, ← onWords]
      exact bitwise_wrap .w64 _ result

theorem mul_wrap (width : RegWidth) (x y : Int) :
    width.wrap (x * y) = width.wrap ((width.wrap x : Int) * (width.wrap y : Int)) := by
  have cast : ∀ z : Int, ((width.wrap z : Nat) : Int) = z % 2 ^ width.bits := fun z =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  rw [cast, cast]
  simp only [RegWidth.wrap, ← Int.mul_emod]

/-- `add`, `sub` and `mul.lo` do not depend on the sign. -/
theorem add_row (type : IntType) : Implements (Binary.add.code type) [type.width, type.width] 0 [type.width]
    fun operands _ => match operands with
      | [a, b] => word (type.width.wrap (Binary.add.eval type (type.read a) (type.read b)))
      | _ => none := by
  obtain ⟨signed, width⟩ := type
  cases width <;> refine implements_word (by cases signed <;> decide) rfl (by cases signed <;> decide) rfl
    fun sources count => ?_
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      change RegWidth.wrap .w16 (IntType.read ⟨signed, .w16⟩ (a.toNat % 2 ^ 16) +
        IntType.read ⟨signed, .w16⟩ (b.toNat % 2 ^ 16)) = (a + b).toNat % 2 ^ 16
      rw [BitVec.toNat_add]
      cases signed <;> simp only [IntType.read, RegWidth.toSigned, RegWidth.wrap, RegWidth.bits,
        Bool.false_eq_true, ite_false, ite_true] <;> (try split_ifs) <;> omega
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      change RegWidth.wrap .w32 (IntType.read ⟨signed, .w32⟩ a.toNat + IntType.read ⟨signed, .w32⟩ b.toNat) =
        (a + b).toNat
      rw [BitVec.toNat_add]
      cases signed <;> simp only [IntType.read, RegWidth.toSigned, RegWidth.wrap, RegWidth.bits,
        Bool.false_eq_true, ite_false, ite_true] <;> (try split_ifs) <;> omega
  · match sources, count with
    | [aLow, aHigh, bLow, bHigh], _ =>
      apply word_congr
      have sum := (sum_wide aLow aHigh bLow bHigh false).1
      change RegWidth.wrap .w64 (IntType.read ⟨signed, .w64⟩ (aLow.toNat + 2 ^ 32 * aHigh.toNat) +
        IntType.read ⟨signed, .w64⟩ (bLow.toNat + 2 ^ 32 * bHigh.toNat)) =
          (Ops.addcU32 aLow bLow false).1.toNat +
            2 ^ 32 * (Ops.addcU32 aHigh bHigh (true && (Ops.addcU32 aLow bLow false).2)).1.toNat
      rw [Bool.true_and, sum]
      cases signed <;> simp only [IntType.read, RegWidth.toSigned, RegWidth.wrap, RegWidth.bits, Bool.toNat_false,
        Bool.false_eq_true, ite_false, ite_true] <;> (try split_ifs) <;> omega

theorem sub_row (type : IntType) : Implements (Binary.sub.code type) [type.width, type.width] 0 [type.width]
    fun operands _ => match operands with
      | [a, b] => word (type.width.wrap (Binary.sub.eval type (type.read a) (type.read b)))
      | _ => none := by
  obtain ⟨signed, width⟩ := type
  cases width <;> refine implements_word (by cases signed <;> decide) rfl (by cases signed <;> decide) rfl
    fun sources count => ?_
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      change RegWidth.wrap .w16 (IntType.read ⟨signed, .w16⟩ (a.toNat % 2 ^ 16) -
        IntType.read ⟨signed, .w16⟩ (b.toNat % 2 ^ 16)) = (a - b).toNat % 2 ^ 16
      rw [BitVec.toNat_sub]
      have := b.isLt
      cases signed <;> simp only [IntType.read, RegWidth.toSigned, RegWidth.wrap, RegWidth.bits,
        Bool.false_eq_true, ite_false, ite_true] <;> (try split_ifs) <;> omega
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      change RegWidth.wrap .w32 (IntType.read ⟨signed, .w32⟩ a.toNat - IntType.read ⟨signed, .w32⟩ b.toNat) =
        (a - b).toNat
      rw [BitVec.toNat_sub]
      have := b.isLt
      cases signed <;> simp only [IntType.read, RegWidth.toSigned, RegWidth.wrap, RegWidth.bits,
        Bool.false_eq_true, ite_false, ite_true] <;> (try split_ifs) <;> omega
  · match sources, count with
    | [aLow, aHigh, bLow, bHigh], _ =>
      apply word_congr
      have difference := (difference_wide aLow aHigh bLow bHigh false).1
      change RegWidth.wrap .w64 (IntType.read ⟨signed, .w64⟩ (aLow.toNat + 2 ^ 32 * aHigh.toNat) -
        IntType.read ⟨signed, .w64⟩ (bLow.toNat + 2 ^ 32 * bHigh.toNat)) =
          (Ops.subbU32 aLow bLow false).1.toNat +
            2 ^ 32 * (Ops.subbU32 aHigh bHigh (true && (Ops.subbU32 aLow bLow false).2)).1.toNat
      rw [Bool.true_and]
      simp only [Bool.toNat_false] at difference
      generalize (Ops.subbU32 aLow bLow false).1.toNat +
        2 ^ 32 * (Ops.subbU32 aHigh bHigh (Ops.subbU32 aLow bLow false).2).1.toNat = result at *
      cases signed <;> simp only [IntType.read, RegWidth.toSigned, RegWidth.wrap, RegWidth.bits,
        Bool.false_eq_true, ite_false, ite_true] <;> (try split_ifs) <;> omega

theorem mulLo_row (type : IntType) :
    Implements (Binary.mulLo.code type) [type.width, type.width] 0 [type.width]
      fun operands _ => match operands with
        | [a, b] => word (type.width.wrap (Binary.mulLo.eval type (type.read a) (type.read b)))
        | _ => none := by
  obtain ⟨signed, width⟩ := type
  cases width <;> refine implements_word (by cases signed <;> decide) rfl (by cases signed <;> decide) rfl
    fun sources count => ?_
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      change RegWidth.wrap .w16 (IntType.read ⟨signed, .w16⟩ (a.toNat % 2 ^ 16) *
        IntType.read ⟨signed, .w16⟩ (b.toNat % 2 ^ 16)) = (VOp2.mulLoU32.eval a b).toNat % 2 ^ 16
      rw [mulLo_nat, mul_wrap, wrap_half, wrap_half, ← Nat.cast_mul]
      change ((((a.toNat % 2 ^ 16) * (b.toNat % 2 ^ 16) : Nat) : Int) % 2 ^ 16).toNat = _
      rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod a.toNat]
      omega
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      change RegWidth.wrap .w32 (IntType.read ⟨signed, .w32⟩ a.toNat * IntType.read ⟨signed, .w32⟩ b.toNat) =
        (VOp2.mulLoU32.eval a b).toNat
      rw [mulLo_nat, mul_wrap, wrap_word, wrap_word,
        ← Nat.cast_mul]
      rfl
  · match sources, count with
    | [aLow, aHigh, bLow, bHigh], _ =>
      apply word_congr
      have product := low_product aLow aHigh bLow bHigh
      refine Eq.trans ?_ product.symm
      change RegWidth.wrap .w64 (IntType.read ⟨signed, .w64⟩ (aLow.toNat + 2 ^ 32 * aHigh.toNat) *
        IntType.read ⟨signed, .w64⟩ (bLow.toNat + 2 ^ 32 * bHigh.toNat)) = _
      rw [mul_wrap, wrap_wide, wrap_wide, ← Nat.cast_mul]
      rfl

end AMDGPU.Lowering.Rows
