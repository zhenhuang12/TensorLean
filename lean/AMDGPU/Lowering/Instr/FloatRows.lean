import AMDGPU.Lowering.Instr.FloatRowsSpec
import AMDGPU.Lowering.Instr.OpsProof
import AMDGPU.Lowering.Instr.PredicateRows
import AMDGPU.Lowering.Instr.WarpWords
import AMDGPU.Semantics.FloatOps

/-! Proofs for the PTX float rows and the integer conversions. -/

namespace AMDGPU.Lowering

open F32 (decode order opposite addExpected mulExpected fmaExpected decodeBf16)

/-- One instruction that writes one register. -/
theorem float_result {instr : Instr} {r : Regs} {dst : Nat} {value : Fin 64 → Word}
    {result : Fin 64 → Word → Prop}
    (effect : ∀ next, instr.effect r next = .regs [.v dst r.exec (Vector.ofFn value)] next)
    (correct : ∀ lane, result lane (value lane)) : FloatResult [instr] r dst [] result := by
  obtain ⟨r', run, writes, keeps⟩ := vector_step effect
  exact ⟨r', value, run, writes, correct, keeps⟩

/-- An inactive lane keeps every register. -/
theorem Writes.inactive {r r' : Regs} {dst : Nat} {value : Fin 64 → Word} (writes : Writes r r' dst value)
    (keeps : Keeps r r' [dst] []) (lane : Fin 64) (off : r.exec[lane] = false) (index : Nat) :
    (r'.vgpr index)[lane] = (r.vgpr index)[lane] := by
  by_cases same : index = dst
  · rw [same, writes lane, off]
    rfl
  · rw [keeps.1 index (by simpa using same)]

/-- `V_MIN_F32` on the number line. -/
theorem min_order (target : Target) (a b : Word) (p q : WithBot (WithTop ℚ)) (first : order (decode a) = some p)
    (second : order (decode b) = some q) : order (decode (FOp2.min.eval target a b)) = some (p ⊓ q) := by
  change order (decode (F32.withNaN target .min [a, b] (Ops.minF32 true a b))) = _
  rw [F32.decode_withNaN]
  have less : ∀ x y : Value, Ops.Value.less x y = F32.lessValue x y := by
    intro x y
    rcases x with _ | ⟨_ | _⟩ | _ <;> rcases y with _ | ⟨_ | _⟩ | _ <;> rfl
  have number : ∀ (c : Word) s, order (decode c) = some s → Ops.isNaN c = false := by
    intro c s some_
    rw [Ops.isNaN, decide_eq_false_iff_not]
    intro nan
    rw [nan] at some_
    cases some_
  obtain ⟨choice, notFirst, notSecond⟩ :=
    Ops.min_float_expected.2.2.1 true a b (number a p first) (number b q second)
  rw [less, ← Bool.not_eq_true, F32.lessValue_iff] at notFirst notSecond
  rcases choice with same | same <;> rw [same] at notFirst notSecond ⊢
  · have : p ≤ q := not_lt.mp fun below => notSecond ⟨q, p, second, first, below⟩
    rw [first, inf_eq_left.mpr this]
  · have : q ≤ p := not_lt.mp fun below => notFirst ⟨p, q, first, second, below⟩
    rw [second, inf_eq_right.mpr this]

theorem float_binary_expected : FloatBinaryExpected := by
  intro target op dst a b r
  cases op with
  | add => exact float_result (fun _ => rfl) fun lane => F32.add_expected target _ _
  | sub =>
    refine float_result (fun _ => rfl) fun lane => ?_
    change decode (F32.add target (r.vsrc lane a) (F32.negate target (r.vsrc lane b))) = _
    rw [F32.add_expected, F32.decode_negate]
  | mul => exact float_result (fun _ => rfl) fun lane => F32.mul_expected target _ _
  | min => exact float_result (fun _ => rfl) fun lane p q first second => min_order target _ _ p q first second
  | max => exact float_result (fun _ => rfl) fun lane p q first second =>
      ((F32.max_expected target _ _).1 p q first second).1

theorem float_fma_expected : FloatFmaExpected := fun target _ _ _ _ _ =>
  float_result (fun _ => rfl) fun _ => F32.fma_expected target _ _ _

/-- The maximum of two codes, before the choice of a NaN. -/
theorem max_value_order (a b : Word) (p q : WithBot (WithTop ℚ)) (first : order (decode a) = some p)
    (second : order (decode b) = some q) : order (decode (F32.maxValue a b)) = some (p ⊔ q) := by
  have result := ((F32.max_expected .gfx942 a b).1 p q first second).1
  rwa [F32.max, F32.decode_withNaN] at result

theorem float_max3_expected : FloatMax3Expected := fun target _ _ _ _ _ =>
  float_result (fun _ => rfl) fun _ p q s first second third => by
    change order (decode (F32.max3 target _ _ _)) = _
    rw [F32.max3, F32.decode_withNaN]
    exact max_value_order _ _ _ _ (max_value_order _ _ _ _ first second) third

theorem one_order : order (decode 0x3f800000) = some (((1 : ℚ) : WithTop ℚ) : WithBot (WithTop ℚ)) := by
  simp [F32.decode, F32.order, F32.signed]

theorem zero_order : order (decode 0) = some (((0 : ℚ) : WithTop ℚ) : WithBot (WithTop ℚ)) := by
  simp [F32.decode, F32.order, F32.signed]

theorem float_saturate_expected : FloatSaturateExpected := by
  intro target dst a r
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r)
    (instr := .fop2 target .max dst ⟨a, false⟩ ⟨.scalar (.lit 0), false⟩)
    (value := fun lane => F32.max target (r.vsrc lane a) 0) fun _ => rfl
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
    (instr := .fop2 target .min dst ⟨.vgpr dst, false⟩ ⟨.scalar (.lit 0x3f800000), false⟩)
    (value := fun lane => FOp2.min.eval target (r₁.vgpr dst)[lane] 0x3f800000) fun _ => rfl
  have same : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  refine ⟨r₂, fun lane => FOp2.min.eval target (F32.max target (r.vsrc lane a) 0) 0x3f800000, run₁.append run₂,
    fun lane => ?_, fun lane p first => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
  · cases active : r.exec[lane] with
    | true =>
      simp only [ite_true]
      rw [writes₂.active lane (by rw [same]; exact active), writes₁.active lane active]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [writes₂.inactive keeps₂ lane (by rw [same]; exact active), writes₁.inactive keeps₁ lane active]
  · exact min_order target _ _ _ _ ((F32.max_expected target _ _).1 _ _ first zero_order).1 one_order

theorem decode_magnitude (bits : Word) : decode (0x7fffffff &&& bits) = magnitudeValue (decode bits) := by
  have exponent : ((0x7fffffff : Word) &&& bits).extractLsb' 23 8 = bits.extractLsb' 23 8 := by
    rw [BitVec.extractLsb'_and]
    exact BitVec.allOnes_and
  have fraction : ((0x7fffffff : Word) &&& bits).extractLsb' 0 23 = bits.extractLsb' 0 23 := by
    rw [BitVec.extractLsb'_and]
    exact BitVec.allOnes_and
  have sign : ((0x7fffffff : Word) &&& bits).getLsbD 31 = false := by
    rw [BitVec.getLsbD_and]
    exact Bool.false_and _
  simp only [F32.decode, exponent, fraction, sign]
  split_ifs <;> rfl

theorem float_sign_expected : FloatSignExpected := by
  intro dst a r
  refine ⟨float_result (fun _ => rfl) fun lane => ?_, float_result (fun _ => rfl) fun lane => decode_magnitude _⟩
  change decode ((0x80000000 : Word) ^^^ r.vsrc lane a) = _
  rw [BitVec.xor_comm]
  exact F32.decode_flip _

theorem float_approx_expected : FloatApproxExpected := by
  intro target accurate op dst a r
  refine float_result (fun _ => rfl) fun lane x normal => ?_
  cases op with
  | exp => exact accurate.exp _ x normal
  | log => exact accurate.log _ x normal
  | rcp => exact accurate.rcp _ x normal
  | sqrt => exact fun roots => roots.sqrt_normal _ x normal
  | rsq => exact fun roots => roots.rsq_normal _ x normal
  | rcpIflag => exact fun integer => integer.normal _ x normal

/-! ### bf16 -/

theorem widen_bf16 (a : Word) : decode (VOp2.lshlrev.eval 16 a) = decodeBf16 (a.extractLsb' 0 16) :=
  F32.bf16_widen_expected.2.1 a

theorem float_widen_bf16_expected : FloatWidenBf16Expected := fun _ _ _ =>
  float_result (fun _ => rfl) fun _ => widen_bf16 _

theorem float_fma_mix_expected : FloatFmaMixExpected := by
  intro target dst temp a b c r bSafe cSafe cSafe'
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r)
    (instr := .vop2 .lshlrev temp (.scalar (.lit 16)) a)
    (value := fun lane => VOp2.lshlrev.eval 16 (r.vsrc lane a)) fun _ => rfl
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
    (instr := .vop2 .lshlrev (temp + 1) (.scalar (.lit 16)) b)
    (value := fun lane => VOp2.lshlrev.eval 16 (r₁.vsrc lane b)) fun _ => rfl
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂)
    (instr := .fop3 target .fma dst ⟨.vgpr temp, false⟩ ⟨.vgpr (temp + 1), false⟩ ⟨c, false⟩)
    (value := fun lane => F32.fma target (r₂.vgpr temp)[lane] (r₂.vgpr (temp + 1))[lane] (r₂.vsrc lane c)) fun _ => rfl
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have second : ∀ lane : Fin 64, r₁.vsrc lane b = r.vsrc lane b := fun lane =>
    keeps₁.sameSource b (fun index here outside => bSafe (by rw [here, List.mem_singleton.mp outside])) (by simp) lane
  have third : ∀ lane : Fin 64, r₂.vsrc lane c = r.vsrc lane c := fun lane =>
    (keeps₂.sameSource c (fun index here outside => cSafe' (by rw [here, List.mem_singleton.mp outside]))
      (by simp) lane).trans (keeps₁.sameSource c
      (fun index here outside => cSafe (by rw [here, List.mem_singleton.mp outside])) (by simp) lane)
  have all : Keeps r r₃ (dst :: [temp, temp + 1]) [] := by
    refine ((keeps₁.append keeps₂).append keeps₃).mono ?_ (by simp)
    intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    tauto
  refine ⟨r₃, fun lane => F32.fma target (VOp2.lshlrev.eval 16 (r.vsrc lane a)) (VOp2.lshlrev.eval 16 (r.vsrc lane b))
    (r.vsrc lane c), (run₁.append run₂).append run₃, fun lane => ?_, fun lane => ?_, all⟩
  · cases active : r.exec[lane] with
    | true =>
      simp only [ite_true]
      rw [writes₃.active lane (by rw [e₂]; exact active), third, keeps₂.1 temp (by simp),
        writes₁.active lane active, writes₂.active lane (by rw [e₁]; exact active), second]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [writes₃.inactive keeps₃ lane (by rw [e₂]; exact active), writes₂.inactive keeps₂ lane (by rw [e₁]; exact active),
        writes₁.inactive keeps₁ lane active]
  · beta_reduce
    rw [F32.fma_expected, widen_bf16, widen_bf16]

theorem rounds_to_bf16 (target : Target) (word : Word) : RoundsToBf16 word (F32.toBf16 target word) := by
  obtain ⟨nan, inf, finite⟩ := F32.to_bf16_expected
  unfold RoundsToBf16
  cases value : decode word with
  | nan => exact nan target word value
  | inf s => exact inf target word s value
  | finite s m => exact finite target word s m value

theorem float_pack_bf16_expected : FloatPackBf16Expected := by
  intro target dst a b r
  refine float_result (fun _ => rfl) fun lane => ?_
  change RoundsToBf16 _ ((F32.toBf16 target (r.vsrc lane a) ++ F32.toBf16 target (r.vsrc lane b)).extractLsb' 16 16) ∧
    RoundsToBf16 _ ((F32.toBf16 target (r.vsrc lane a) ++ F32.toBf16 target (r.vsrc lane b)).extractLsb' 0 16)
  rw [Ops.halves_high, Ops.halves_low]
  exact ⟨rounds_to_bf16 target _, rounds_to_bf16 target _⟩

/-! ### Comparison -/

/-- The five comparison masks of two codes. -/
theorem compare_masks (a b : Word) :
    (∃ p q, order (decode a) = some p ∧ order (decode b) = some q ∧
      F32.less b a = decide (q < p) ∧ F32.less a b = decide (p < q) ∧ F32.equal a b = decide (p = q) ∧
      F32.isNaN a = false ∧ F32.isNaN b = false) ∨
    ((order (decode a) = none ∨ order (decode b) = none) ∧ F32.less b a = false ∧ F32.less a b = false ∧
      F32.equal a b = false ∧ (F32.isNaN a || F32.isNaN b) = true) := by
  have below := fun x y : Word => (F32.compare_expected x y).1
  have equal := (F32.compare_expected a b).2
  have nan : ∀ c : Word, F32.isNaN c = true ↔ order (decode c) = none := fun c => by
    rw [F32.isNaN, decide_eq_true_iff, F32.order_none]
  cases first : order (decode a) with
  | none =>
    right
    refine ⟨.inl rfl, ?_, ?_, ?_, by rw [(nan a).mpr first, Bool.true_or]⟩ <;>
      rw [← Bool.not_eq_true] <;> simp [below, equal, first]
  | some p =>
    cases second : order (decode b) with
    | none =>
      right
      refine ⟨.inr rfl, ?_, ?_, ?_, by rw [(nan b).mpr second, Bool.or_true]⟩ <;>
        rw [← Bool.not_eq_true] <;> simp [below, equal, first, second]
    | some q =>
      left
      refine ⟨p, q, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · exact Bool.eq_iff_iff.mpr (by simp [below, first, second])
      · exact Bool.eq_iff_iff.mpr (by simp [below, first, second])
      · exact Bool.eq_iff_iff.mpr (by simp [equal, first, second, eq_comm])
      · rw [← Bool.not_eq_true, nan, first]; simp
      · rw [← Bool.not_eq_true, nan, second]; simp

theorem float_predicate_expected : FloatPredicateExpected := by
  intro compare unordered
  refine implements (by cases compare <;> cases unordered <;> decide) rfl (by cases compare <;> cases unordered <;> decide) ?_
  intro sources bits count flags expected found
  match sources, count with
  | [a, b], _ =>
    cases found
    refine ⟨rfl, ?_⟩
    have back : ∀ c : Word, BitVec.ofNat 32 c.toNat = c := fun c => by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have value : ((compare.code unordered).eval [a, b] bits).2 =
        [(compare.result unordered a b), !(compare.result unordered a b)] := by
      rcases compare_masks a b with ⟨p, q, first, second, greater, less, equal, numberA, numberB⟩ |
        ⟨none_, greater, less, equal, nan⟩
      · have result : compare.result unordered a b = compare.holds p q := by
          simp only [FloatCompare.result, first, second]
        have total := lt_trichotomy p q
        rw [result]
        cases compare <;> cases unordered <;>
          simp only [FloatCompare.code, FloatCompare.masks, FloatCompare.opposite] <;> evaluate <;>
          simp only [VCmp.eval, greater, less, equal, numberA, numberB, FloatCompare.holds] <;>
          rcases total with below | same | above <;>
          simp_all [ne_of_lt, ne_of_gt, le_of_lt, not_lt_of_gt, not_le_of_gt]
      · have result : compare.result unordered a b = unordered := by
          unfold FloatCompare.result
          rcases none_ with none_ | none_ <;> rw [none_]
          cases order (decode a) <;> rfl
        have some_ : (!F32.isNaN a && !F32.isNaN b) = false := by
          cases x : F32.isNaN a <;> cases y : F32.isNaN b <;> simp_all
        rw [result]
        cases compare <;> cases unordered <;>
          simp only [FloatCompare.code, FloatCompare.masks, FloatCompare.opposite] <;> evaluate <;>
          simp only [VCmp.eval, greater, less, equal, nan, some_] <;> rfl
    change ((compare.code unordered).eval [a, b] bits).2 = [compare.result unordered (BitVec.ofNat 32 a.toNat)
      (BitVec.ofNat 32 b.toNat), !compare.result unordered (BitVec.ofNat 32 a.toNat) (BitVec.ofNat 32 b.toNat)]
    rw [value, back, back]

/-! ### Integer conversions -/

/-- The sign word of a word. -/
theorem sign_word (signed : Bool) (a : Word) :
    readingWide signed a (if signed then VOp2.ashrrev.eval 31 a else 0) = reading signed a := by
  cases signed
  · simp [readingWide, reading]
  · have := (Ops.shr_signed_expected)
    simp only [readingWide, reading, ite_true]
    have sign : (VOp2.ashrrev.eval 31 a).toInt = a.toInt / 2 ^ 31 := by
      change (a.sshiftRight 31).toInt = _
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
      rfl
    have := a.isLt
    rw [sign, toInt_cases]
    split_ifs <;> omega

theorem convert_integer_expected : ConvertIntegerExpected := by
  rintro ⟨signed, width⟩ result
  have smaller : ∀ z : ℤ, Width.wrap .w16 (Width.wrap .w32 z : ℕ) = Width.wrap .w16 z := by
    intro z
    simp only [Width.wrap, Width.bits]
    omega
  have half : ∀ z : ℤ, Width.wrap .w32 z % 2 ^ 16 = Width.wrap .w16 z := by
    intro z
    simp only [Width.wrap, Width.bits]
    omega
  refine implements_word (result := fun operands => match operands with
    | [a] => some ([result.wrap (IntType.read ⟨signed, width⟩ a)], [])
    | _ => none) (by cases signed <;> cases width <;> cases result <;> decide)
    (by cases width <;> cases result <;> rfl) (by cases signed <;> cases width <;> cases result <;> decide)
    (by cases width <;> cases result <;> rfl) ?_
  intro sources count
  have narrowed : ∀ a : Word, (if signed then VOp3.bfeI32.eval a 0 16 else VOp2.and.eval 0xffff a) = extended signed a :=
    fun a => by cases signed <;> rfl
  cases width with
  | w16 =>
    match sources, count with
    | [a], _ =>
      have value := extended_reading signed a
      change some ([result.wrap (IntType.read ⟨signed, .w16⟩ (a.toNat % 2 ^ 16))], []) = _
      rw [← value]
      have low := wrap_reading signed (extended signed a)
      have wide := sign_word signed (extended signed a)
      cases result with
      | w16 =>
        rw [← half, low]
        cases signed <;> rfl
      | w32 =>
        rw [low]
        cases signed <;> rfl
      | w64 =>
        rw [← wide, wrap_readingWide]
        cases signed <;> rfl
  | w32 =>
    match sources, count with
    | [a], _ =>
      change some ([result.wrap (IntType.read ⟨signed, .w32⟩ a.toNat)], []) = _
      rw [reading_word]
      have low := wrap_reading signed a
      have wide := sign_word signed a
      cases result with
      | w16 =>
        rw [← half, low]
        cases signed <;> rfl
      | w32 =>
        rw [low]
        cases signed <;> rfl
      | w64 =>
        rw [← wide, wrap_readingWide]
        cases signed <;> rfl
  | w64 =>
    match sources, count with
    | [a, b], _ =>
      change some ([result.wrap (IntType.read ⟨signed, .w64⟩ (a.toNat + 2 ^ 32 * b.toNat))], []) = _
      rw [read_wide]
      have low : Width.wrap .w32 (readingWide signed a b) = a.toNat := by
        have := a.isLt
        simp only [Width.wrap, Width.bits, readingWide]
        omega
      cases result with
      | w16 =>
        rw [← half, low]
        cases signed <;> rfl
      | w32 =>
        rw [low]
        cases signed <;> rfl
      | w64 =>
        rw [wrap_readingWide]
        cases signed <;> rfl

end AMDGPU.Lowering
