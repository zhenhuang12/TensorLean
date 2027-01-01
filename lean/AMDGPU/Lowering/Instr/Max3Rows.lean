import AMDGPU.Lowering.Instr.Max3RowsSpec
import AMDGPU.Lowering.Instr.LaneSteps
import AMDGPU.Lowering.Instr.HalfOrder
import AMDGPU.Lowering.Instr.Divide
import AMDGPU.Lowering.Instr.DoubleRows

/-! Proofs for `fmax3`. -/

namespace AMDGPU.Lowering.Rows

open F32 (order decode)

/-! ### Two operands -/

theorem order_nan {value : Value} {p : WithBot (WithTop ℚ)} (h : order value = some p) : value ≠ .nan := by
  rintro rfl
  cases h

theorem order_finite {value : Value} {p : WithBot (WithTop ℚ)} (h : order value = some p) (s : Bool) (zero : value = .finite s 0) :
    p = ((0 : ℚ) : WithTop ℚ) := by
  subst zero
  cases s <;> simpa [order, F32.signed, eq_comm] using h

theorem half_max_order (target : Target) (a b c : Half) {p q : WithBot (WithTop ℚ)} (first : order (F16.decode a) = some p)
    (second : order (F16.decode b) = some q) : order (F16.decode (F16Op.max.eval target a b c)) = some (p ⊔ q) := by
  have na : F16.isNaN a = false := decide_eq_false (order_nan first)
  have nb : F16.isNaN b = false := decide_eq_false (order_nan second)
  have zero (x : Half) (h : F16.isZero x = true) : F16.decode x = .finite (x.getLsbD 15) 0 := by
    have clear : x &&& 0x7fff = 0 := by simpa [F16.isZero] using h
    have exponent : x.extractLsb' 10 5 = 0 := by
      have this : (x &&& 0x7fff).extractLsb' 10 5 = (0 : Half).extractLsb' 10 5 := congrArg (·.extractLsb' 10 5) clear
      rw [BitVec.extractLsb'_and, show (0x7fff : Half).extractLsb' 10 5 = BitVec.allOnes 5 by decide, BitVec.and_allOnes] at this
      exact this.trans (by decide)
    have mantissa : x.extractLsb' 0 10 = 0 := by
      have this : (x &&& 0x7fff).extractLsb' 0 10 = (0 : Half).extractLsb' 0 10 := congrArg (·.extractLsb' 0 10) clear
      rw [BitVec.extractLsb'_and, show (0x7fff : Half).extractLsb' 0 10 = BitVec.allOnes 10 by decide, BitVec.and_allOnes] at this
      exact this.trans (by decide)
    simp [F16.decode, exponent, mantissa]
  have less : F16.less a b = decide (p < q) := by
    rw [Bool.eq_iff_iff, F16.less, F32.lessValue_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨p', q', hp, hq, lt⟩
      rw [first] at hp; rw [second] at hq
      cases hp; cases hq; exact lt
    · exact fun lt => ⟨p, q, first, second, lt⟩
  have result : order (F16.decode (F16.extremum false a b)) = some (p ⊔ q) := by
    simp only [F16.extremum, F16.isSignaling, na, nb, Bool.false_and, Bool.or_self, Bool.false_eq_true, ite_false]
    split_ifs with zeros sign lt
    · rw [Bool.and_eq_true] at zeros
      rw [first, order_finite first _ (zero a zeros.1), order_finite second _ (zero b zeros.2), sup_idem]
    · rw [Bool.and_eq_true] at zeros
      rw [second, order_finite first _ (zero a zeros.1), order_finite second _ (zero b zeros.2), sup_idem]
    · rw [less] at lt
      rw [first, sup_eq_left.mpr (by simpa using lt)]
    · rw [less] at lt
      rw [second, sup_eq_right.mpr (le_of_lt (by simpa using lt))]
  have number : F16.isNaN (F16.extremum false a b) = false := decide_eq_false (order_nan result)
  simp only [F16Op.eval, number, Bool.false_eq_true, ite_false, result]

theorem zero_code (x : Double) (h : F64.isZero x = true) : F64.decode x = .finite (x.getLsbD 63) 0 := by
  have clear : x &&& 0x7fffffffffffffff = 0 := by simpa [F64.isZero] using h
  have exponent : x.extractLsb' 52 11 = 0 := by
    have this : (x &&& 0x7fffffffffffffff).extractLsb' 52 11 = (0 : Double).extractLsb' 52 11 := congrArg (·.extractLsb' 52 11) clear
    rw [BitVec.extractLsb'_and, show (0x7fffffffffffffff : Double).extractLsb' 52 11 = BitVec.allOnes 11 by decide, BitVec.and_allOnes] at this
    exact this.trans (by decide)
  have mantissa : x.extractLsb' 0 52 = 0 := by
    have this : (x &&& 0x7fffffffffffffff).extractLsb' 0 52 = (0 : Double).extractLsb' 0 52 := congrArg (·.extractLsb' 0 52) clear
    rw [BitVec.extractLsb'_and, show (0x7fffffffffffffff : Double).extractLsb' 0 52 = BitVec.allOnes 52 by decide, BitVec.and_allOnes] at this
    exact this.trans (by decide)
  simp [F64.decode, F64.exponent, exponent, mantissa]

theorem double_max_order (target : Target) (a b c : Double) {p q : WithBot (WithTop ℚ)} (first : order (F64.decode a) = some p)
    (second : order (F64.decode b) = some q) : order (F64.decode (F64Op.max.eval target a b c)) = some (p ⊔ q) := by
  have na : F64.isNaN a = false := decide_eq_false (order_nan first)
  have nb : F64.isNaN b = false := decide_eq_false (order_nan second)
  have less := less_order a b p q first second
  simp only [F64Op.eval, F64.decode_withNaN, F64.extremum, F64.isSignaling, na, nb, Bool.false_and, Bool.or_self,
    Bool.false_eq_true, ite_false]
  split_ifs with zeros sign lt
  · rw [Bool.and_eq_true] at zeros
    rw [first, order_finite first _ (zero_code a zeros.1), order_finite second _ (zero_code b zeros.2), sup_idem]
  · rw [Bool.and_eq_true] at zeros
    rw [second, order_finite first _ (zero_code a zeros.1), order_finite second _ (zero_code b zeros.2), sup_idem]
  · rw [less] at lt
    rw [first, sup_eq_left.mpr (by simpa using lt)]
  · rw [less] at lt
    rw [second, sup_eq_right.mpr (le_of_lt (by simpa using lt))]

theorem double_min_order (target : Target) (a b c : Double) {p q : WithBot (WithTop ℚ)} (first : order (F64.decode a) = some p)
    (second : order (F64.decode b) = some q) : order (F64.decode (F64Op.min.eval target a b c)) = some (p ⊓ q) := by
  have na : F64.isNaN a = false := decide_eq_false (order_nan first)
  have nb : F64.isNaN b = false := decide_eq_false (order_nan second)
  have less := less_order a b p q first second
  simp only [F64Op.eval, F64.decode_withNaN, F64.extremum, F64.isSignaling, na, nb, Bool.false_and, Bool.or_self,
    Bool.false_eq_true, ite_false, ite_true]
  split_ifs with zeros sign lt
  · rw [Bool.and_eq_true] at zeros
    rw [first, order_finite first _ (zero_code a zeros.1), order_finite second _ (zero_code b zeros.2), inf_idem]
  · rw [Bool.and_eq_true] at zeros
    rw [second, order_finite first _ (zero_code a zeros.1), order_finite second _ (zero_code b zeros.2), inf_idem]
  · rw [less] at lt
    rw [first, inf_eq_left.mpr (le_of_lt (by simpa using lt))]
  · rw [less] at lt
    rw [second, inf_eq_right.mpr (by simpa using lt)]

/-- The maximum of three numbers is one of the codes. -/
theorem max3_code (target : Target) {a b c : Word} {p q s : WithBot (WithTop ℚ)} (first : order (decode a) = some p)
    (second : order (decode b) = some q) (third : order (decode c) = some s) :
    order (decode (F32.max3 target a b c)) = some (p ⊔ q ⊔ s) ∧
      (F32.max3 target a b c = a ∨ F32.max3 target a b c = b ∨ F32.max3 target a b c = c) := by
  obtain ⟨inner, one⟩ := (F32.maxValue_cases a b).1 p q first second
  obtain ⟨outer, two⟩ := (F32.maxValue_cases _ c).1 _ s inner third
  have same : F32.max3 target a b c = F32.maxValue (F32.maxValue a b) c := F32.withNaN_number (order_nan outer)
  rw [same]
  refine ⟨outer, ?_⟩
  rcases two with h | h <;> rw [h]
  · rcases one with h | h <;> rw [h] <;> simp
  · simp

/-! ### The rows -/

theorem double_max3_expected : DoubleMax3Expected := by
  intro target dst a b c temp r away
  let steps : List LaneStep := [
    .two (.f64 target .max temp ⟨.vgpr a, false⟩ ⟨.vgpr b, false⟩ ⟨.scalar (.lit 0), false⟩) temp
      fun view => F64Op.max.eval target (view.pair a) (view.pair b) 0,
    .two (.f64 target .max dst ⟨.vgpr temp, false⟩ ⟨.vgpr c, false⟩ ⟨.scalar (.lit 0), false⟩) dst
      fun view => F64Op.max.eval target (view.pair temp) (view.pair c) 0]
  obtain ⟨r', run⟩ := lanes_plain steps (by
    simp only [steps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩) rfl r
  refine run.double (temps := [temp, temp + 1]) rfl (by
    intro index member
    simp only [steps, List.flatMap_cons, List.flatMap_nil, LaneStep.words, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at member ⊢
    omega) fun lane _ p q s first second third => ?_
  have low : c ≠ temp + 1 ∧ c ≠ temp ∧ c + 1 ≠ temp + 1 ∧ c + 1 ≠ temp := by omega
  simp only [steps, runLanes, List.foldl, LaneStep.apply, LaneView.pair, low, ite_true, ite_false, Nat.left_eq_add,
    Nat.reduceEqDiff, pair_code, Nat.succ_ne_self]
  exact double_max_order target _ _ _ (double_max_order target _ _ _ first second) third

/-- A code of 16 bits above zeros. -/
def raised (code : Half) : Word := code ++ (0 : Half)

theorem raised_bit (code : Half) (i : Nat) : (raised code).getLsbD i = (decide (16 ≤ i) && code.getLsbD (i - 16)) := by
  rw [raised, BitVec.getLsbD_append]
  by_cases low : i < 16
  · simp [low, not_le.mpr low]
  · simp [low, not_lt.mp low]

theorem raise_low (word : Word) : VOp2.lshlrev.eval 16 word = raised (half word false) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  change (word <<< 16).getLsbD i = _
  rw [raised_bit, BitVec.getLsbD_shiftLeft, half, BitVec.getLsbD_extractLsb']
  by_cases high : 16 ≤ i
  · simp [high, inside, not_lt.mpr high, show i - 16 < 16 by omega]
  · simp [high, inside]

theorem raise_high (word : Word) : VOp2.and.eval 0xffff0000 word = raised (half word true) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  have mask : (0xffff0000 : Word) = raised (BitVec.allOnes 16) := by decide
  change ((0xffff0000 : Word) &&& word).getLsbD i = _
  rw [mask, BitVec.getLsbD_and, raised_bit, raised_bit, BitVec.getLsbD_allOnes, half, BitVec.getLsbD_extractLsb']
  by_cases high : 16 ≤ i
  · simp [high, show i - 16 < 16 by omega, show 16 + (i - 16) = i by omega]
  · simp [high]

theorem decode_raised (code : Half) : decode (raised code) = F32.decodeBf16 code := by
  have value := F32.bf16_widen_expected.2.1 ((0 : Half) ++ code)
  rw [show (((0 : Half) ++ code : Word) <<< 16) = raised (half ((0 : Half) ++ code) false) from raise_low _, half_low] at value
  exact value.trans (congrArg F32.decodeBf16 (half_low code))

theorem half_of (word : Word) (high : Bool) : half (halfWord word high) false = half word high := by
  cases high
  · rfl
  · apply BitVec.eq_of_getLsbD_eq
    intro i inside
    simp [half, halfWord, BitVec.getLsbD_extractLsb', inside]

/-- The largest of three raised codes is one of them. -/
theorem raised_max3 (target : Target) {a b c : Half} {p q s : WithBot (WithTop ℚ)} (first : order (F32.decodeBf16 a) = some p)
    (second : order (F32.decodeBf16 b) = some q) (third : order (F32.decodeBf16 c) = some s) :
    ∃ code, F32.max3 target (raised a) (raised b) (raised c) = raised code ∧ order (F32.decodeBf16 code) = some (p ⊔ q ⊔ s) := by
  rw [← decode_raised] at first second third
  obtain ⟨value, one⟩ := max3_code target first second third
  rcases one with h | h | h <;> refine ⟨_, h, ?_⟩ <;> rw [← decode_raised, ← h] <;> exact value

theorem raised_half (code : Half) : half (raised code) true = code := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [half, BitVec.getLsbD_extractLsb', raised_bit]
  simp [inside]

/-- The halves of the result, for any words that the two maxima give. -/
theorem joined_words (high low : Word) :
    half (VOp2.or.eval high (VOp2.lshrrev.eval 16 low)) false = half high false ||| half low true ∧
      half (VOp2.or.eval high (VOp2.lshrrev.eval 16 low)) true = half high true := by
  constructor <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i inside
    change (half (high ||| low >>> 16) _).getLsbD i = _
    simp only [half, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
    have beyond : low.getLsbD (16 + (16 + i)) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [inside, beyond]

theorem raised_low (code : Half) : half (raised code) false = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [half, BitVec.getLsbD_extractLsb', raised_bit]
  simp [inside]

theorem half_max3_expected : HalfMax3Expected := by
  intro target element dst a b c temp r short away
  have ha := away a (by simp)
  have hb := away b (by simp)
  have hc := away c (by simp)
  have value (element : Element) (word : Word) (high : Bool) (short : element = .f16 ∨ element = .bf16) :
      halfValue element word high =
        if element = .f16 then F16.decode (half word high) else F32.decodeBf16 (half word high) := by
    rcases short with rfl | rfl <;> simp only [halfValue, Element.value, half_of, ite_true, reduceCtorEq, ite_false]
  rcases short with rfl | rfl
  · let both (word : Word) (other : Word) : Word :=
      F16Op.max.eval target (half word true) (half other true) (half 0 false) ++
        F16Op.max.eval target (half word false) (half other false) (half 0 false)
    let steps : List LaneStep := [
      .one (.pkF16 target .max temp (⟨.vgpr a, false, false⟩, ⟨.vgpr a, true, false⟩) (⟨.vgpr b, false, false⟩, ⟨.vgpr b, true, false⟩)
        (⟨.scalar (.lit 0), false, false⟩, ⟨.scalar (.lit 0), false, false⟩)) temp fun view => both (view.word a) (view.word b),
      .one (.pkF16 target .max dst (⟨.vgpr temp, false, false⟩, ⟨.vgpr temp, true, false⟩) (⟨.vgpr c, false, false⟩, ⟨.vgpr c, true, false⟩)
        (⟨.scalar (.lit 0), false, false⟩, ⟨.scalar (.lit 0), false, false⟩)) dst fun view => both (view.word temp) (view.word c)]
    obtain ⟨r', run⟩ := lanes_plain steps (by
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩) rfl r
    refine run.typed rfl (by
      intro index member
      simp only [steps, List.flatMap_cons, List.flatMap_nil, LaneStep.words, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at member
      simp only [List.mem_cons, List.mem_map, List.mem_range]
      rcases member with h | h
      · exact .inr ⟨0, by omega, h.symm⟩
      · exact .inl h) fun lane high p q s first second third => ?_
    have join (x y : Half) (high : Bool) : half (x ++ y) high = if high then x else y := by
      apply BitVec.eq_of_getLsbD_eq
      intro i inside
      rw [half, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      cases high <;> simp [inside]
    rw [value _ _ _ (.inl rfl), ite_eq_left rfl] at first second third ⊢
    have other : c ≠ temp := by omega
    simp only [steps, runLanes, List.foldl, LaneStep.apply, ite_true, ite_false, other, both, join]
    cases high <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
      exact half_max_order target _ _ _ (half_max_order target _ _ _ first second) third
  · let low (word : Word) : Word := VOp2.lshlrev.eval 16 word
    let high (word : Word) : Word := VOp2.and.eval 0xffff0000 word
    let read (register : Nat) : FSrc := ⟨.vgpr register, false⟩
    let steps : List LaneStep := [
      .one (.vop2 .lshlrev temp (.scalar (.lit 16)) (.vgpr a)) temp fun view => low (view.word a),
      .one (.vop2 .lshlrev (temp + 1) (.scalar (.lit 16)) (.vgpr b)) (temp + 1) fun view => low (view.word b),
      .one (.vop2 .lshlrev (temp + 2) (.scalar (.lit 16)) (.vgpr c)) (temp + 2) fun view => low (view.word c),
      .one (.fop3 target .max3 (temp + 3) (read temp) (read (temp + 1)) (read (temp + 2))) (temp + 3)
        fun view => F32.max3 target (view.word temp) (view.word (temp + 1)) (view.word (temp + 2)),
      .one (.vop2 .and temp (.scalar (.lit 0xffff0000)) (.vgpr a)) temp fun view => high (view.word a),
      .one (.vop2 .and (temp + 1) (.scalar (.lit 0xffff0000)) (.vgpr b)) (temp + 1) fun view => high (view.word b),
      .one (.vop2 .and (temp + 2) (.scalar (.lit 0xffff0000)) (.vgpr c)) (temp + 2) fun view => high (view.word c),
      .one (.fop3 target .max3 (temp + 4) (read temp) (read (temp + 1)) (read (temp + 2))) (temp + 4)
        fun view => F32.max3 target (view.word temp) (view.word (temp + 1)) (view.word (temp + 2)),
      .one (.vop2 .lshrrev (temp + 3) (.scalar (.lit 16)) (.vgpr (temp + 3))) (temp + 3)
        fun view => VOp2.lshrrev.eval 16 (view.word (temp + 3)),
      .one (.vop2 .and (temp + 4) (.scalar (.lit 0xffff0000)) (.vgpr (temp + 4))) (temp + 4) fun view => high (view.word (temp + 4)),
      .one (.vop2 .or dst (.vgpr (temp + 4)) (.vgpr (temp + 3))) dst
        fun view => VOp2.or.eval (view.word (temp + 4)) (view.word (temp + 3))]
    obtain ⟨r', run⟩ := lanes_plain steps (by
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun _ _ => rfl) rfl r
    refine run.typed rfl (by
      intro index member
      simp only [steps, List.flatMap_cons, List.flatMap_nil, LaneStep.words, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at member
      simp only [List.mem_cons, mem_block]
      omega) fun lane upper p q s first second third => ?_
    rw [value _ _ _ (.inr rfl), ite_eq_right (by decide)] at first second third ⊢
    have apart (k : Nat) (small : k < 5) : a ≠ temp + k ∧ b ≠ temp + k ∧ c ≠ temp + k := by omega
    have a₀ : a ≠ temp ∧ b ≠ temp ∧ c ≠ temp := by omega
    have a₁ := apart 1 (by omega)
    have a₂ := apart 2 (by omega)
    have a₃ := apart 3 (by omega)
    have result : (runLanes steps (viewOf r [] lane)).word dst =
        VOp2.or.eval (high (F32.max3 target (high (r.vgpr a)[lane]) (high (r.vgpr b)[lane]) (high (r.vgpr c)[lane])))
          (VOp2.lshrrev.eval 16 (F32.max3 target (low (r.vgpr a)[lane]) (low (r.vgpr b)[lane]) (low (r.vgpr c)[lane]))) := by
      simp [steps, runLanes, LaneStep.apply, viewOf, a₀.1, a₀.2.1, a₀.2.2, a₁.1, a₁.2.1, a₁.2.2, a₂.1, a₂.2.1, a₂.2.2,
        a₃.1, a₃.2.1, a₃.2.2]
    rw [result]
    simp only [low, high, raise_low, raise_high]
    cases upper
    · obtain ⟨code, same, correct⟩ := raised_max3 target first second third
      rw [(joined_words _ _).1, same, raised_half, raised_low]
      simpa using correct
    · obtain ⟨code, same, correct⟩ := raised_max3 target first second third
      rw [(joined_words _ _).2, same, raised_half, raised_half]
      exact correct

end AMDGPU.Lowering.Rows
