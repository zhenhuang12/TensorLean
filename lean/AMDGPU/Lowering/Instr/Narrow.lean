import AMDGPU.Lowering.Instr.NarrowSpec
import AMDGPU.Lowering.Instr.Divide
import AMDGPU.Lowering.Instr.FieldRows
import AMDGPU.Lowering.Instr.BitRows
import AMDGPU.Lowering.Instr.ProductRows

/-! Proofs for the integer instructions on 8 and 16 bits. -/

namespace AMDGPU.Lowering.Rows

theorem readBits_word (signed : Bool) (word : Word) : (readBits signed 32 word.toNat % 2 ^ 32).toNat = word.toNat := by
  have := word.isLt
  simp only [readBits]
  split_ifs <;> omega

theorem extend_step (bits : Nat) (small : bits = 8 ∨ bits = 16) (extend : Extend) (dst : Nat) (source : VSrc) (r : Regs) :
    ∃ (r' : Regs) (value : Fin 64 → Word), Run [extend.instr bits dst source] r r' ∧ Writes r r' dst value ∧
      (∀ lane, (value lane).toNat = extend.value bits (r.vsrc lane source).toNat) ∧ Keeps r r' [dst] [] := by
  cases extend with
  | whole =>
    obtain ⟨r', run, writes, keeps⟩ := vector_step (r := r) (instr := .vop1 .mov dst source)
      (value := fun lane => r.vsrc lane source) fun _ => rfl
    exact ⟨r', _, run, writes, fun _ => rfl, keeps⟩
  | low signed =>
    obtain ⟨r', run, writes, keeps⟩ := vector_step (r := r) (instr := Extend.instr bits (.low signed) dst source)
      (value := fun lane => (if signed then VOp3.bfeI32 else .bfeU32).eval (r.vsrc lane source) 0 (BitVec.ofNat 32 bits))
      fun _ => rfl
    refine ⟨r', _, run, writes, fun lane => ?_, keeps⟩
    rw [Extend.value, ← narrow_reading signed bits small, readBits_word]

/-- The values of consecutive registers. -/
def registerValues (r : Regs) (lane : Fin 64) (first : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (r.vgpr first)[lane].toNat :: registerValues r lane (first + 1) k

def operandValues (bits : Nat) (r : Regs) (lane : Fin 64) (operands : List (Extend × VSrc)) : List Nat :=
  operands.map fun operand => operand.1.value bits (r.vsrc lane operand.2).toNat

theorem registerValues_eq (r : Regs) (lane : Fin 64) (k : Nat) : ∀ first : Nat,
    ((List.range k).map fun j => VSrc.vgpr (first + j)).map (fun source => (r.vsrc lane source).toNat) =
      registerValues r lane first k := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k step =>
    intro first
    rw [List.range_succ_eq_map, registerValues, ← step (first + 1), List.map_cons, List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl ?_
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp, Nat.succ_eq_add_one, show first + (j + 1) = first + 1 + j by omega]

theorem operandValues_congr (bits : Nat) (r r' : Regs) (lane : Fin 64) (operands : List (Extend × VSrc))
    (same : ∀ source ∈ operands.map Prod.snd, r'.vsrc lane source = r.vsrc lane source) :
    operandValues bits r' lane operands = operandValues bits r lane operands :=
  List.map_congr_left fun operand member => by rw [same _ (List.mem_map_of_mem member)]

theorem extend_all (bits : Nat) (small : bits = 8 ∨ bits = 16) (operands : List (Extend × VSrc)) : ∀ (first : Nat) (r : Regs),
    (∀ index : Nat, VSrc.vgpr index ∈ operands.map Prod.snd → index < first ∨ first + operands.length ≤ index) →
    ∃ r', Run (extendAll bits first operands) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        registerValues r' lane first operands.length = operandValues bits r lane operands) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → ∀ index : Nat, (r'.vgpr index)[lane] = (r.vgpr index)[lane]) ∧
      Keeps r r' ((List.range operands.length).map (first + ·)) [] := by
  induction operands with
  | nil => exact fun first r _ => ⟨r, .nil r, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons operand operands step =>
    intro first r apart
    simp only [List.length_cons] at apart ⊢
    obtain ⟨extend, source⟩ := operand
    obtain ⟨r₁, value, run₁, writes, valued, keeps₁⟩ := extend_step bits small extend first source r
    obtain ⟨r₂, run₂, rest, off₂, keeps₂⟩ := step (first + 1) r₁ fun index member => by
      have := apart index (List.mem_cons_of_mem _ member)
      omega
    have tail : ∀ lane : Fin 64, operandValues bits r₁ lane operands = operandValues bits r lane operands := fun lane =>
      operandValues_congr bits r r₁ lane operands fun other member =>
        keeps₁.sameSource other (fun index here inside => by
          have := apart index (List.mem_cons_of_mem _ (here ▸ member))
          have : index = first := List.mem_singleton.mp inside
          omega) (fun _ _ => List.not_mem_nil) lane
    have head : r₂.vgpr first = r₁.vgpr first :=
      keeps₂.1 first fun member => by have := (mem_block _ _ _).mp member; omega
    have exec : r₁.exec = r.exec := keeps₁.sameExec (by simp)
    refine ⟨r₂, run₁.append run₂, fun lane on => ?_, fun lane off index => ?_, (keeps₁.append keeps₂).mono ?_ (by simp)⟩
    · have later := rest lane (by rw [exec]; exact on)
      have now := writes.active lane on
      rw [registerValues, later, tail, head, now, valued]
      rfl
    · rw [off₂ lane (by rw [exec]; exact off), writes.inactive keeps₁ lane off]
    · intro index member
      simp only [List.mem_append, List.mem_singleton, mem_block] at member ⊢
      omega

theorem regCount_words (count : Nat) : regCount (List.replicate count .w32) = count := by
  simp [regCount, RegWidth.regs]

theorem values_words (words : List Word) : values (List.replicate words.length .w32) words = words.map BitVec.toNat := by
  induction words with
  | nil => rfl
  | cons word words step =>
    rw [List.length_cons, List.replicate_succ, values, List.map_cons]
    exact congrArg _ step

theorem narrow_code_expected : NarrowCodeExpected := by
  intro bits code operands outputs result first place r small implemented fits sources predicates maskCount apart free
  obtain ⟨r₁, run₁, extended, off, keeps₁⟩ := extend_all bits small operands first r apart
  obtain ⟨-, -, all⟩ := implemented
  obtain ⟨r₂, words, masks, run₂, correct, writes, predicates₂, keeps₂⟩ := all place r₁ fits
    (by rw [sources, regCount_words, List.length_map, List.length_range]) (by rw [predicates]; rfl) maskCount
  have exec : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  refine ⟨r₂, words, masks, run₁.append run₂, fun lane on expected found => correct lane expected ?_,
    fun index inside lane => ?_, fun index low here lane => ?_, by simpa using keeps₁.append keeps₂⟩
  · have read : values (List.replicate operands.length .w32) (place.sources.map (r₁.vsrc lane)) =
        operands.map fun operand => operand.1.value bits (r.vsrc lane operand.2).toNat := by
      have length : (place.sources.map (r₁.vsrc lane)).length = operands.length := by
        rw [sources, List.length_map, List.length_map, List.length_range]
      rw [← length, values_words, List.map_map, sources]
      exact (registerValues_eq r₁ lane operands.length first).trans (extended lane on)
    rw [read, predicates]
    exact found
  · rw [writes index inside lane, exec]
    cases on : r.exec[lane] with
    | false => rw [off lane on]
    | true => rfl
  · rw [predicates₂ index low here lane, exec, keeps₁.sameMask low (by simp) (by simp)]

/-! ### Values -/

theorem read_extended (signed : Bool) (bits : Nat) (small : bits = 8 ∨ bits = 16) (word : Nat) :
    IntType.read ⟨signed, .w32⟩ ((Extend.low signed).value bits word) = readBits signed bits word := by
  have range : -2 ^ 31 ≤ readBits signed bits word ∧ readBits signed bits word < 2 ^ 32 ∧
      (signed = true → readBits signed bits word < 2 ^ 31) ∧ (signed = false → 0 ≤ readBits signed bits word) := by
    simp only [readBits]
    rcases small with rfl | rfl <;> cases signed <;>
      simp only [Bool.false_eq_true, false_and, ite_false, true_and] <;> (try split_ifs) <;>
      refine ⟨by omega, by omega, fun h => ?_, fun h => ?_⟩ <;> first | omega | cases h
  simp only [Extend.value]
  generalize readBits signed bits word = z at range ⊢
  obtain ⟨least, most, high, positive⟩ := range
  simp only [IntType.read, RegWidth.toSigned, RegWidth.bits]
  cases signed
  · have := positive rfl
    simp only [Bool.false_eq_true, ite_false]
    omega
  · have := high rfl
    simp only [ite_true]
    split_ifs <;> omega

theorem wide_unsigned (bits : Nat) (small : bits = 8 ∨ bits = 16) (word : Nat) :
    (Extend.low false).value bits word = word % 2 ^ bits := by
  simp only [Extend.value, readBits, Bool.false_eq_true, false_and, ite_false]
  rcases small with rfl | rfl <;> omega

theorem wide_low (signed : Bool) (bits : Nat) (small : bits = 8 ∨ bits = 16) (word : Nat) :
    (((Extend.low signed).value bits word : Nat) : Int) % 2 ^ bits = ((word % 2 ^ bits : Nat) : Int) ∧
      (Extend.low signed).value bits word < 2 ^ 32 := by
  simp only [Extend.value, readBits]
  rcases small with rfl | rfl <;> cases signed <;>
    simp only [Bool.false_eq_true, false_and, ite_false, true_and] <;> (try split_ifs) <;> omega

/-- Reducing to a word first does not change the low bits. -/
theorem low_wrap (bits : Nat) (small : bits = 8 ∨ bits = 16) (z : Int) :
    (RegWidth.wrap .w32 z : Int) % 2 ^ bits = z % 2 ^ bits := by
  simp only [RegWidth.wrap, RegWidth.bits]
  rcases small with rfl | rfl <;> omega

/-- A bit of the extended word is a bit of the operand or a copy of its sign. -/
theorem wide_bit (signed : Bool) (bits : Nat) (small : bits = 8 ∨ bits = 16) (word i : Nat) (bound : i < 32) :
    ((Extend.low signed).value bits word).testBit i =
      if i < bits then word.testBit i else signed && word.testBit (bits - 1) := by
  have low : (BitVec.ofNat bits word).toNat = word % 2 ^ bits := BitVec.toNat_ofNat ..
  cases signed
  · rw [wide_unsigned bits small, Nat.testBit_mod_two_pow]
    by_cases inside : i < bits <;> simp [inside]
  · have value : (Extend.low true).value bits word = ((BitVec.ofNat bits word).signExtend 32).toNat := by
      rw [BitVec.signExtend, BitVec.toNat_ofInt, toInt_eq _ (by omega), low]
      simp only [Extend.value, readBits, true_and]
      split_ifs <;> rfl
    rw [value]
    change ((BitVec.ofNat bits word).signExtend 32).getLsbD i = _
    rw [BitVec.getLsbD_signExtend, decide_eq_true bound, Bool.true_and]
    have bit : ∀ j, j < bits → (BitVec.ofNat bits word).getLsbD j = word.testBit j := fun j inside => by
      rw [BitVec.getLsbD_ofNat, decide_eq_true inside, Bool.true_and]
    split_ifs with inside
    · exact bit i inside
    · rw [BitVec.msb_eq_getLsbD_last, bit _ (by omega)]
      rfl

theorem narrow_product_expected : NarrowProductExpected := by
  intro bits a b c signed small read
  simp only [read, read_extended signed bits small]
  generalize readBits signed bits a * readBits signed bits b + c = z
  simp only [RegWidth.wrap, RegWidth.bits]
  rcases small with rfl | rfl <;> omega

/-- A bitwise operation on extended words. -/
theorem low_bitwise (natOp : Nat → Nat → Nat) (bitOp : Bool → Bool → Bool) (idle : bitOp false false = false)
    (spec : ∀ x y i, (natOp x y).testBit i = bitOp (x.testBit i) (y.testBit i)) (bits : Nat)
    (small : bits = 8 ∨ bits = 16) (x y : Int) :
    (RegWidth.wrap .w32 (natOp (RegWidth.wrap .w32 x) (RegWidth.wrap .w32 y) : Nat) : Int) % 2 ^ bits =
      ((natOp (x % 2 ^ bits).toNat (y % 2 ^ bits).toNat : Nat) : Int) % 2 ^ bits := by
  have cast : ((2 ^ bits : Nat) : Int) = 2 ^ bits := by push_cast; rfl
  have part : ∀ z : Int, (z % 2 ^ bits).toNat = RegWidth.wrap .w32 z % 2 ^ bits := fun z => by
    simp only [RegWidth.wrap, RegWidth.bits]
    rcases small with rfl | rfl <;> omega
  rw [low_wrap bits small, part, part, ← cast, ← Int.natCast_mod, ← Int.natCast_mod]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, spec]
  by_cases inside : i < bits <;> simp [inside, idle]

/-- `fieldValue` as bits: the field, and copies of its last bit for a signed type. -/
theorem field_bits {w : Nat} (signed : Bool) (a : BitVec w) (p l i : Nat) (bound : i < w) :
    ((fieldAt signed w a.toNat p l % 2 ^ w).toNat).testBit i =
      if signed then decide (l ≠ 0) && a.toNat.testBit (min (p + min i (l - 1)) (w - 1))
      else decide (i < l) && a.toNat.testBit (p + i) := by
  rcases Nat.eq_zero_or_pos l with rfl | positive
  · cases signed <;> simp [fieldAt]
  have value := trimmed signed a p l (by omega) positive
  have whole : (fieldAt signed w a.toNat p l % 2 ^ w).toNat =
      (if signed then ((a.sshiftRight p) <<< (w - min l w)).sshiftRight (w - min l w)
        else ((a >>> p) <<< (w - min l w)) >>> (w - min l w)).toNat := by
    rw [fieldAt]
    simp only at value ⊢
    rw [← value, Int.toNat_natCast]
  rw [whole]
  change BitVec.getLsbD _ i = _
  have moved : ∀ j, j < w → (a.sshiftRight p).getLsbD j = a.getLsbD (min (p + j) (w - 1)) := fun j inside => by
    rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
    split_ifs with within
    · rw [Nat.min_eq_left (by omega)]
      simp [inside]
    · rw [Nat.min_eq_right (by omega)]
      simp [inside]
  cases signed with
  | true =>
    simp only [ite_true]
    rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    rw [decide_eq_true (by omega : l ≠ 0), Bool.true_and]
    change _ = a.getLsbD _
    split_ifs with within
    · rw [show w - min l w + i - (w - min l w) = i by omega, moved i bound]
      simp [bound, within, show min i (l - 1) = i by omega]
    · rw [show w - 1 - (w - min l w) = min l w - 1 by omega, moved _ (by omega),
        show min (p + min i (l - 1)) (w - 1) = min (p + (min l w - 1)) (w - 1) by omega]
      simp [bound, show w - 1 < w by omega, show ¬w - 1 < w - min l w by omega]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      show w - min l w + i - (w - min l w) = i by omega]
    change _ = (decide (i < l) && a.getLsbD (p + i))
    by_cases within : i < l
    · simp [within, show w - min l w + i < w by omega]
    · simp [within, show ¬w - min l w + i < w by omega]

theorem narrow_value_expected : NarrowValueExpected := by
  intro bits a b c amount length small smallA smallB smallC wide read low narrow
  have readEq : ∀ (signed : Bool) (word : Nat), read signed word = readBits signed bits word := fun signed word =>
    read_extended signed bits small word
  have lowEq : ∀ z : Int, low z = z % 2 ^ bits := low_wrap bits small
  have wideEq : ∀ word : Nat, wide false word = narrow word := wide_unsigned bits small
  have narrowLt : ∀ word : Nat, narrow word < 2 ^ bits := fun word => Nat.mod_lt _ (Nat.two_pow_pos _)
  have power : 2 ^ bits ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
  have congruent : ∀ (signed : Bool), (wide signed a : Int) % 2 ^ bits = (narrow a : Int) % 2 ^ bits := fun signed => by
    have := (wide_low signed bits small a).1
    change ((wide signed a : Nat) : Int) % 2 ^ bits = (narrow a : Int) at this
    rw [this]
    have := narrowLt a
    rcases small with rfl | rfl <;> omega
  refine ⟨fun signed => readEq signed a, fun op signed other => ?_, fun signed => ?_, fun signed => ⟨?_, ?_, ?_⟩, ?_,
    fun signed => ?_, ?_, fun signed => ?_, fun i inside => ?_, ?_, fun word same i => ?_, ?_, fun signed => ?_,
    fun flag => ⟨?_, ?_⟩, wideEq a⟩
  · rw [readEq, readEq]
    cases op with
    | mulHi => exact absurd rfl other
    | and => exact low_bitwise (· &&& ·) (· && ·) rfl (fun _ _ _ => Nat.testBit_and ..) bits small _ _
    | or => exact low_bitwise (· ||| ·) (· || ·) rfl (fun _ _ _ => Nat.testBit_or ..) bits small _ _
    | xor => exact low_bitwise (· ^^^ ·) (· ^^ ·) rfl (fun _ _ _ => Nat.testBit_xor ..) bits small _ _
    | _ => exact lowEq _
  · rw [readEq, readEq, Binary.at]
    generalize readBits signed bits a * readBits signed bits b = z
    simp only [RegWidth.wrap, RegWidth.bits]
    rcases small with rfl | rfl <;> omega
  · rw [lowEq]
    have := congruent signed
    generalize (wide signed a : Int) = x at this
    generalize (narrow a : Int) = y at this
    rcases small with rfl | rfl <;> omega
  · rw [lowEq, readEq]
  · rw [lowEq]
    have := congruent signed
    generalize (wide signed a : Int) = x at this
    generalize (narrow a : Int) = y at this
    rcases small with rfl | rfl <;> omega
  · rw [lowEq, wideEq]
    rcases Nat.le_total amount bits with inside | outside
    · rw [Nat.min_eq_left inside, Nat.min_eq_left (by omega)]
    · have divides : ∀ n, bits ≤ n → (narrow a : Int) * 2 ^ n % 2 ^ bits = 0 := fun n large =>
        Int.emod_eq_zero_of_dvd (Dvd.dvd.mul_left (pow_dvd_pow 2 large) _)
      rw [divides _ (by omega), divides _ (by omega)]
  · rw [lowEq, readEq]
    rcases Nat.le_total amount bits with inside | outside
    · rw [Nat.min_eq_left inside, Nat.min_eq_left (by omega)]
    · have range : -2 ^ bits ≤ readBits signed bits a ∧ readBits signed bits a < 2 ^ bits := by
        simp only [readBits]
        rcases small with rfl | rfl <;> split_ifs <;> omega
      have settle : ∀ n, bits ≤ n → readBits signed bits a / 2 ^ n = if readBits signed bits a < 0 then -1 else 0 :=
        fun n large => by
          have grows : (2 : Int) ^ bits ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) large
          split_ifs with negative
          · exact Int.ediv_eq_neg_one_of_neg_of_le negative (by omega)
          · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
      rw [settle _ (by omega), settle _ (by omega)]
  · rw [lowEq, wideEq, wideEq, wideEq]
  · rw [lowEq]
    have cast : ((2 ^ bits : Nat) : Int) = 2 ^ bits := by push_cast; rfl
    have reduce : ∀ z : Int, z % 2 ^ bits = (((z % 2 ^ 32).toNat % 2 ^ bits : Nat) : Int) := fun z => by
      rcases small with rfl | rfl <;> omega
    have fits : wide signed a < 2 ^ 32 := (wide_low signed bits small a).2
    have full := fun i bound => field_bits signed (BitVec.ofNat 32 (wide signed a)) amount length i bound
    have part := fun i bound => field_bits signed (BitVec.ofNat bits (narrow a)) amount length i bound
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at full
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (narrowLt a)] at part
    have nonneg : 0 ≤ fieldAt signed bits (narrow a) amount length % 2 ^ bits := Int.emod_nonneg _ (by positivity)
    rw [reduce, ← Int.toNat_of_nonneg nonneg]
    congr 1
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases inside : i < bits
    · rw [decide_eq_true inside, Bool.true_and]
      refine (full i (by omega)).trans (Eq.trans ?_ (part i inside).symm)
      have bit : ∀ j, j < 32 → (wide signed a).testBit j =
          if j < bits then a.testBit j else signed && a.testBit (bits - 1) := wide_bit signed bits small a
      have low' : ∀ j, (narrow a).testBit j = (decide (j < bits) && a.testBit j) := fun j => Nat.testBit_mod_two_pow ..
      cases signed with
      | true =>
        simp only [ite_true]
        rw [bit _ (by omega), low', decide_eq_true (by omega : min (amount + min i (length - 1)) (bits - 1) < bits),
          Bool.true_and]
        split_ifs with place
        · rw [show min (amount + min i (length - 1)) (32 - 1) = min (amount + min i (length - 1)) (bits - 1) by omega]
          rfl
        · rw [show min (amount + min i (length - 1)) (bits - 1) = bits - 1 by omega]
          rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        rw [wideEq]
    · rw [decide_eq_false inside, Bool.false_and]
      symm
      refine Nat.testBit_lt_two_pow (lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by omega) (not_lt.mp inside)))
      have := Int.emod_lt_of_pos (fieldAt signed bits (narrow a) amount length) (by positivity : (0 : Int) < 2 ^ bits)
      omega
  · rw [testBit_ofBits, decide_eq_true (by omega : i < 32), Bool.true_and, wideEq, wideEq]
  · rw [wideEq]
    obtain ⟨more, total⟩ : ∃ more, 32 = bits + more := ⟨32 - bits, by omega⟩
    rw [onesBelow, onesBelow, total, List.range_add, List.countP_append, List.countP_map]
    have none_ : (List.range more).countP ((narrow a).testBit ∘ (bits + ·)) = 0 := by
      refine List.countP_eq_zero.mpr fun j _ => ?_
      rw [Function.comp, Nat.testBit_lt_two_pow (lt_of_lt_of_le (narrowLt a) (Nat.pow_le_pow_right (by omega) (by omega)))]
      exact Bool.false_ne_true
    rw [none_, Nat.add_zero]
  · have low' : ∀ j, (narrow a).testBit j = (decide (j < bits) && a.testBit j) := fun j => Nat.testBit_mod_two_pow ..
    have amount' : (BitVec.ofNat 32 (32 - bits)).toNat % 32 = 32 - bits := by rcases small with rfl | rfl <;> rfl
    change ((word.reverse >>> ((BitVec.ofNat 32 (32 - bits)).toNat % 32))).getLsbD i = _
    rw [amount', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_reverse, BitVec.getMsbD, ← wideEq a, ← same]
    change _ = (decide (i < bits) && word.getLsbD (bits - 1 - i))
    by_cases inside : i < bits
    · rw [show 32 - 1 - (32 - bits + i) = bits - 1 - i by omega]
      simp [inside, show 32 - bits + i < 32 by omega]
    · simp [inside, show ¬32 - bits + i < 32 by omega]
  · rw [wideEq]
    have := narrowLt a
    split_ifs with zero
    · omega
    · have := (Nat.log2_lt zero).mpr this
      omega
  · have bound := narrowLt a
    have fits : wide signed a < 2 ^ 32 := (wide_low signed bits small a).2
    have topWide := sign_bit 31 (wide signed a) fits
    have topNarrow := sign_bit (bits - 1) (narrow a) (by rwa [Nat.sub_add_cancel (by omega)])
    have value : wide signed a = (readBits signed bits a % 2 ^ 32).toNat := rfl
    simp only [readBits] at value
    change wide signed a = ((if signed = true ∧ 2 ^ (bits - 1) ≤ narrow a then (narrow a : Int) - 2 ^ bits else narrow a) %
      2 ^ 32).toNat at value
    rw [differing, differing, show 32 - 1 = 31 from rfl, topWide, topNarrow]
    generalize wide signed a = x at *
    generalize narrow a = y at *
    cases signed
    · simp only [Bool.false_eq_true, false_and, ite_false] at value ⊢
      omega
    · simp only [true_and, decide_eq_true_eq] at value ⊢
      rcases small with rfl | rfl <;> split_ifs at value ⊢ <;> omega
  · rw [wideEq, wideEq]
    have := narrowLt a
    have := narrowLt b
    have := Bool.toNat_le flag
    omega
  · rw [wideEq, wideEq]

/-- What the code of `mul.hi` gives for extended operands. -/
def highPart (signed : Bool) (bits : Nat) (operands : List Nat) (_ : List Bool) : Option (List Nat × List Bool) :=
  match operands with
  | [x, y] => word (RegWidth.wrap .w32 (IntType.read ⟨signed, .w32⟩ x * IntType.read ⟨signed, .w32⟩ y) / 2 ^ bits)
  | _ => none

theorem high_part (bits : Nat) (small : bits = 8 ∨ bits = 16) (signed : Bool) :
    Implements (Binary.narrowCode .mulHi signed bits) [.w32, .w32] 0 [.w32] (highPart signed bits) := by
  refine implements_word (by rcases small with rfl | rfl <;> cases signed <;> decide) rfl
    (by rcases small with rfl | rfl <;> cases signed <;> decide) rfl
    fun sources count => ?_
  match sources, count with
  | [a, b], _ =>
    apply word_congr
    have value : ((Binary.narrowCode .mulHi signed bits).eval [a, b] []).1 =
        [VOp2.lshrrev.eval (BitVec.ofNat 32 bits) (VOp2.mulLoU32.eval a b)] := by
      simp only [Binary.narrowCode]
      evaluate
    have amount : (BitVec.ofNat 32 bits).toNat % 32 = bits := by rcases small with rfl | rfl <;> rfl
    have product := product_wide signed a b
    rw [value, value_word]
    change RegWidth.wrap .w32 (IntType.read ⟨signed, .w32⟩ a.toNat * IntType.read ⟨signed, .w32⟩ b.toNat) / 2 ^ bits =
      ((VOp2.mulLoU32.eval a b) >>> ((BitVec.ofNat 32 bits).toNat % 32)).toNat
    rw [amount, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, reading_word, reading_word]
    have := (VOp2.mulLoU32.eval a b).isLt
    congr 1
    simp only [RegWidth.wrap, RegWidth.bits] at product ⊢
    omega

theorem narrow_binary_expected : NarrowBinaryExpected := by
  intro op signed bits dst a b temp p r small free apart sources
  let place : Placement :=
    { sources := [.vgpr temp, .vgpr (temp + 1)], predicates := [], dst, masks := [], temp := temp + 2, maskTemp := p }
  have shape : (op.narrowCode signed bits).words.length = 1 ∧ (op.narrowCode signed bits).temps ≤ 2 ∧
      (op.narrowCode signed bits).maskTemps = 0 ∧ (op.narrowCode signed bits).masks = [] := by
    cases op <;> cases signed <;> exact ⟨rfl, by simp [Binary.narrowCode, Binary.code, oneOp, Code.temps, Step.words], rfl, rfl⟩
  obtain ⟨one, few, none_, noMasks⟩ := shape
  have fits : place.Fits (op.narrowCode signed bits) := by
    refine ⟨fun index member => .inl ?_, fun index member => ?_, fun _ member => absurd member List.not_mem_nil, ?_,
      fun _ member => absurd member List.not_mem_nil, .nil, ?_⟩
    · have register : index = temp ∨ index = temp + 1 :=
        (List.mem_pair.mp member).imp VSrc.vgpr.inj VSrc.vgpr.inj
      change index < temp + 2
      omega
    · simp [place] at member
    · rw [one]
      change dst + 1 ≤ temp + 2 ∨ temp + 2 + _ ≤ dst
      omega
    · rw [none_]
      exact free
  have run := fun (result : List Nat → List Bool → Option (List Nat × List Bool))
      (implemented : Implements (op.narrowCode signed bits) [.w32, .w32] 0 [.w32] result) =>
    narrow_code_expected bits (op.narrowCode signed bits) [(.low signed, a), (.low signed, b)] [.w32] result temp place r small
      implemented fits rfl rfl (by rw [noMasks]) sources (by rw [one]; change dst + 1 ≤ temp ∨ temp + 2 ≤ dst; omega)
  have regs : ∀ index, index ∈ (List.range 2).map (temp + ·) ++ place.vregs (op.narrowCode signed bits) →
      index ∈ dst :: (List.range 4).map (temp + ·) := fun index member => by
    simp only [Placement.vregs, one, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, place] at member ⊢
    rcases member with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
    · exact .inr ⟨k, by omega, rfl⟩
    · exact .inl (by omega)
    · exact .inr ⟨k + 2, by omega, by omega⟩
  have scalars : place.sregs (op.narrowCode signed bits) = [p, p + 1] := by
    simp [Placement.sregs, none_, place, List.range_succ]
  have finish : ∀ result : List Nat → List Bool → Option (List Nat × List Bool),
      Implements (op.narrowCode signed bits) [.w32, .w32] 0 [.w32] result →
      (∀ x y : Word, ∃ z : Nat, result [(Extend.low signed).value bits x.toNat, (Extend.low signed).value bits y.toNat] [] = word z ∧
        (z : Int) % 2 ^ bits = op.at bits (readBits signed bits x.toNat) (readBits signed bits y.toNat) % 2 ^ bits) →
      ∃ (r' : Regs) (value : Fin 64 → Word), Run (narrowBinary op signed bits dst a b temp p) r r' ∧ Writes r r' dst value ∧
        (∀ lane : Fin 64, r.exec[lane] = true → ((value lane).toNat : Int) % 2 ^ bits =
          op.at bits (readBits signed bits (r.vsrc lane a).toNat) (readBits signed bits (r.vsrc lane b).toNat) % 2 ^ bits) ∧
        Keeps r r' (dst :: (List.range 4).map (temp + ·)) [p, p + 1] := fun result implemented meaning => by
    obtain ⟨r', words, masks, run', correct, writes, -, keeps⟩ := run result implemented
    refine ⟨r', fun lane => (words lane).getD 0 0, run', writes 0 (by omega), fun lane on => ?_,
      keeps.mono regs (by rw [scalars])⟩
    obtain ⟨z, found, equal⟩ := meaning (r.vsrc lane a) (r.vsrc lane b)
    have first := (correct lane on _ found).1
    have first : ((words lane).getD 0 0).toNat = z := (List.cons.inj first).1
    rw [first]
    exact equal
  by_cases isHigh : op = .mulHi
  · subst isHigh
    refine finish _ (high_part bits small signed) fun x y => ⟨_, rfl, ?_⟩
    have := (narrow_value_expected bits x.toNat y.toNat 0 0 0 small x.isLt y.isLt (by omega)).2.2.1 signed
    exact_mod_cast this
  · have same : op.narrowCode signed bits = op.code ⟨signed, .w32⟩ := by
      cases op <;> first | rfl | exact absurd rfl isHigh
    refine finish _ (same ▸ binary_expected op ⟨signed, .w32⟩) fun x y => ⟨_, rfl, ?_⟩
    exact (narrow_value_expected bits x.toNat y.toNat 0 0 0 small x.isLt y.isLt (by omega)).2.1 op signed isHigh

end AMDGPU.Lowering.Rows
