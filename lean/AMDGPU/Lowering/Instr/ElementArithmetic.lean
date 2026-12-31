import AMDGPU.Lowering.Instr.ElementArithmeticSpec
import AMDGPU.Lowering.Instr.FloatRows
import AMDGPU.Lowering.Instr.MixedFma

/-! Proofs for the arithmetic of every float type. -/

namespace AMDGPU.Lowering.Rows

/-! ### Operations as an `fma` -/

theorem fused_exact (op : ElementOp) (a b c : Value) :
    let parts := op.fused FusedConstant.value a b c
    Exact.fma parts.1 parts.2.1 parts.2.2 = op.exact a b c := by
  cases op with
  | fma => rfl
  | add =>
    rcases a with _ | s | ⟨s, x⟩ <;> rcases b with _ | t | ⟨t, y⟩ <;>
      simp [ElementOp.fused, ElementOp.exact, FusedConstant.value, Exact.fma, Exact.fma.infPlus, Exact.add, F32.signed]
    cases s <;> cases t <;> rfl
  | sub =>
    rcases a with _ | s | ⟨s, x⟩ <;> rcases b with _ | t | ⟨t, y⟩ <;>
      simp [ElementOp.fused, ElementOp.exact, FusedConstant.value, Exact.fma, Exact.fma.infPlus, Exact.add, F32.signed,
        F32.opposite]
    all_goals cases s <;> cases t <;> simp [add_comm]
  | mul =>
    rcases a with _ | s | ⟨s, x⟩ <;> rcases b with _ | t | ⟨t, y⟩ <;>
      simp [ElementOp.fused, ElementOp.exact, FusedConstant.value, Exact.fma, Exact.fma.infPlus, Exact.mul, F32.signed]

theorem constant_value (element : Element) (constant : FusedConstant) :
    element.value (element.constant constant).1 (element.constant constant).2 = constant.value := by
  cases element <;> cases constant <;>
    simp [Element.value, Element.constant, FusedConstant.value, F32.decode, F16.decode, F32.decodeBf16, F64.decode,
      F64.exponent, half] <;> norm_num

theorem constant_upper (element : Element) (constant : FusedConstant) (short : element = .f16 ∨ element = .bf16) :
    (element.constant constant).1 >>> 16 = (element.constant constant).1 &&& 0xffff := by
  rcases short with rfl | rfl <;> cases constant <;> decide

theorem element_arithmetic_expected : ElementArithmeticExpected := by
  intro target op element sat dst a b c temp p r free dstApart vector scalar
  let constant (value : FusedConstant) : VSrc × VSrc :=
    (.scalar (.lit (element.constant value).1), .scalar (.lit (element.constant value).2))
  let parts := op.fused constant a b c
  let mixed : MixedFma := { t := element, s := element, sat, dst, a := parts.1, b := parts.2.1, c := parts.2.2 }
  have inside : ∀ source ∈ mixed.operands, source ∈ [a.1, a.2, b.1, b.2, c.1, c.2] ∨ ∃ word, source = .scalar (.lit word) := by
    intro source member
    cases op <;> simp only [mixed, parts, ElementOp.fused, constant, MixedFma.operands, List.mem_cons, List.not_mem_nil,
      or_false] at member ⊢ <;> rcases member with h | h | h | h | h | h <;> simp [h]
  obtain ⟨r', low, high, run, writesLow, writesHigh, values, keeps⟩ := mixed_fma_expected target mixed temp p r free dstApart
    (fun index member => by
      rcases inside _ member with found | ⟨_, same⟩
      · exact vector index found
      · cases same)
    (fun index member => by
      rcases inside _ member with found | ⟨_, same⟩
      · exact scalar index found
      · cases same)
  refine ⟨r', low, high, run, writesLow, writesHigh, fun lane on => ?_, keeps⟩
  obtain ⟨value, clamped, holds⟩ := values lane on
  refine ⟨value, ?_, holds⟩
  let read (source : VSrc × VSrc) := element.value (r.vsrc lane source.1) (r.vsrc lane source.2)
  have same : Exact.fma (read parts.1) (read parts.2.1) (read parts.2.2) = op.exact (read a) (read b) (read c) := by
    rw [← fused_exact op (read a) (read b) (read c)]
    have constants : ∀ value, read (constant value) = value.value := constant_value element
    cases op <;> simp only [parts, ElementOp.fused, constants]
  change (if sat = true then Clamped ((Exact.fma (read parts.1) (read parts.2.1) (read parts.2.2)).round F64.rounded) value
    else value = (Exact.fma (read parts.1) (read parts.2.1) (read parts.2.2)).round F64.rounded) at clamped
  rw [same] at clamped
  exact clamped

/-! ### Two halves -/

/-- The value of an element of 16 bits is in the low half. -/
theorem short_value (element : Element) (short : element = .f16 ∨ element = .bf16) (a b c d : Word)
    (same : half a false = half b false) : element.value a c = element.value b d := by
  rcases short with rfl | rfl <;> simp only [Element.value, same]

theorem short_holds (element : Element) (short : element = .f16 ∨ element = .bf16) (wide : Value) (a b c d : Word)
    (same : half a false = half b false) (holds : element.Holds wide a c) : element.Holds wide b d := by
  rcases short with rfl | rfl <;> simpa only [Element.Holds, same] using holds

/-- Joining the low halves of two words. -/
theorem joined_halves (low high : Word) :
    let word := VOp3.lshlOr.eval high 16 (VOp2.and.eval 0xffff low)
    half word false = half low false ∧ half (word >>> 16) false = half high false := by
  have bits : ∀ i < 16, (0xffff : Word).getLsbD i = true := by decide
  have none_ : ∀ i, 16 ≤ i → (0xffff : Word).getLsbD i = false := fun i large => by
    rcases Nat.lt_or_ge i 32 with small | out
    · have : ∀ k < 32, 16 ≤ k → (0xffff : Word).getLsbD k = false := by decide
      exact this i small large
    · exact BitVec.getLsbD_of_ge _ _ out
  change half ((high <<< 16) ||| (0xffff &&& low)) false = _ ∧ half (((high <<< 16) ||| (0xffff &&& low)) >>> 16) false = _
  have zero : ∀ i, (if false = true then 16 else 0) + i = i := fun i => by simp
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i small
  · simp only [half, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
    rw [zero, bits i small, Bool.true_and]
    simp [small]
  · simp only [half, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_and]
    rw [zero, none_ (16 + i) (by omega), Bool.false_and, Bool.or_false]
    simp [small, show 16 + i < 32 by omega]

theorem packed_arithmetic_expected : PackedArithmeticExpected := by
  intro target op element sat dst a b c temp p r short free dstApart vector scalar
  have wide : element ≠ .f64 := by rcases short with rfl | rfl <;> nofun
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r) (instr := .vop2 .lshrrev (temp + 8) (.scalar (.lit 16)) a)
    (value := fun lane => r.vsrc lane a >>> 16) fun _ => rfl
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁) (instr := .vop2 .lshrrev (temp + 9) (.scalar (.lit 16)) b)
    (value := fun lane => r₁.vsrc lane b >>> 16) fun _ => rfl
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂) (instr := .vop2 .lshrrev (temp + 10) (.scalar (.lit 16)) c)
    (value := fun lane => r₂.vsrc lane c >>> 16) fun _ => rfl
  have away : ∀ source ∈ [a, b, c], ∀ index : Nat, temp ≤ index → index < temp + 13 → source ≠ .vgpr index := by
    rintro _ member index low high rfl
    have := vector index member
    omega
  have kept₁ : ∀ source ∈ [a, b, c], ∀ lane, r₁.vsrc lane source = r.vsrc lane source := fun source member lane =>
    keeps₁.sameSource source (fun index same inside => by
      rw [List.mem_singleton] at inside
      exact away source member index (by omega) (by omega) same) (by simp) lane
  have kept₂ : ∀ source ∈ [a, b, c], ∀ lane, r₂.vsrc lane source = r.vsrc lane source := fun source member lane =>
    (keeps₂.sameSource source (fun index same inside => by
      rw [List.mem_singleton] at inside
      exact away source member index (by omega) (by omega) same) (by simp) lane).trans (kept₁ source member lane)
  have kept₃ : ∀ source ∈ [a, b, c], ∀ lane, r₃.vsrc lane source = r.vsrc lane source := fun source member lane =>
    (keeps₃.sameSource source (fun index same inside => by
      rw [List.mem_singleton] at inside
      exact away source member index (by omega) (by omega) same) (by simp) lane).trans (kept₂ source member lane)
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  obtain ⟨r₄, low, low', run₄, writes₄, -, values₄, keeps₄⟩ := element_arithmetic_expected target op element sat (temp + 11)
    (a, .scalar (.lit 0)) (b, .scalar (.lit 0)) (c, .scalar (.lit 0)) temp p r₃ free (by omega)
    (fun index member => by have := vector index (by simpa using member); omega)
    (fun index member => scalar index (by simpa using member))
  rw [ite_eq_right wide] at keeps₄
  have exec_low : ∀ index ∈ (List.range 4).map (p + ·), index < execReg := fun index member => by
    simp only [List.mem_map, List.mem_range] at member
    omega
  have e₄ : r₄.exec = r.exec := (keeps₄.sameExec exec_low).trans e₃
  obtain ⟨r₅, high, high', run₅, writes₅, -, values₅, keeps₅⟩ := element_arithmetic_expected target op element sat (temp + 12)
    (.vgpr (temp + 8), .scalar (.lit 0)) (.vgpr (temp + 9), .scalar (.lit 0)) (.vgpr (temp + 10), .scalar (.lit 0)) temp p r₄
    free (by omega) (fun index member => by
      simp only [List.mem_cons, VSrc.vgpr.injEq, reduceCtorEq, List.not_mem_nil, or_false, false_or] at member
      rcases member with rfl | rfl | rfl <;> exact .inr (Nat.add_le_add_left (by decide) temp)) (fun index member => by simp at member)
  rw [ite_eq_right wide] at keeps₅
  have e₅ : r₅.exec = r.exec := (keeps₅.sameExec exec_low).trans e₄
  obtain ⟨r₆, run₆, writes₆, keeps₆⟩ := vector_step (r := r₅)
    (instr := .vop2 .and (temp + 11) (.scalar (.lit 0xffff)) (.vgpr (temp + 11)))
    (value := fun lane => VOp2.and.eval 0xffff (r₅.vgpr (temp + 11))[lane]) fun _ => rfl
  have e₆ : r₆.exec = r.exec := (keeps₆.sameExec (by simp)).trans e₅
  obtain ⟨r₇, run₇, writes₇, keeps₇⟩ := vector_step (r := r₆)
    (instr := .vop3 .lshlOr dst (.vgpr (temp + 12)) (.scalar (.lit 16)) (.vgpr (temp + 11)))
    (value := fun lane => VOp3.lshlOr.eval (r₆.vgpr (temp + 12))[lane] 16 (r₆.vgpr (temp + 11))[lane]) fun _ => rfl
  have outside : temp + 11 ∉ [temp + 12] ++ (List.range 8).map (temp + ·) := by simp
  have before := ((((keeps₁.append keeps₂).append keeps₃).append keeps₄).append keeps₅).append keeps₆
  have result : ∀ lane : Fin 64, r.exec[lane] = true → (r₇.vgpr dst)[lane] = VOp3.lshlOr.eval (high lane) 16 (VOp2.and.eval 0xffff (low lane)) := by
    intro lane on
    rw [writes₇.active lane (by rw [e₆]; exact on), keeps₆.1 (temp + 12) (by simp), writes₅.active lane (by rw [e₄]; exact on),
      writes₆.active lane (by rw [e₅]; exact on), keeps₅.1 (temp + 11) outside,
      writes₄.active lane (by rw [e₃]; exact on)]
  refine ⟨r₇, fun lane => (r₇.vgpr dst)[lane], ((run₁.append run₂).append run₃).append (run₄.append (run₅.append (run₆.append run₇))),
    fun lane => ?_, fun lane on upper => ?_, (before.append keeps₇).mono ?_ ?_⟩
  · cases on : r.exec[lane] with
    | true => rfl
    | false =>
      have := writes₇ lane
      rw [e₆, on, before.1 dst fun member => by
        simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at member
        rcases member with ((((h | h) | h) | h | ⟨k, small, h⟩) | h | ⟨k, small, h⟩) | h <;> omega] at this
      exact this
  · obtain ⟨joinedLow, joinedHigh⟩ := joined_halves (low lane) (high lane)
    simp only [result lane on]
    cases upper with
    | false =>
      obtain ⟨value, clamped, holds⟩ := values₄ lane (by rw [e₃]; exact on)
      simp only [kept₃ a (by simp) lane, kept₃ b (by simp) lane, kept₃ c (by simp) lane] at clamped
      exact ⟨value, clamped, short_holds element short value _ _ _ _ joinedLow.symm holds⟩
    | true =>
      obtain ⟨value, clamped, holds⟩ := values₅ lane (by rw [e₄]; exact on)
      have firstShift : (r₄.vgpr (temp + 8))[lane] = r.vsrc lane a >>> 16 := by
        rw [keeps₄.1 (temp + 8) (by simp), keeps₃.1 (temp + 8) (by simp), keeps₂.1 (temp + 8) (by simp),
          writes₁.active lane on]
      have secondShift : (r₄.vgpr (temp + 9))[lane] = r.vsrc lane b >>> 16 := by
        rw [keeps₄.1 (temp + 9) (by simp), keeps₃.1 (temp + 9) (by simp), writes₂.active lane (by rw [e₁]; exact on),
          kept₁ b (by simp)]
      have thirdShift : (r₄.vgpr (temp + 10))[lane] = r.vsrc lane c >>> 16 := by
        rw [keeps₄.1 (temp + 10) (by simp), writes₃.active lane (by rw [e₂]; exact on), kept₂ c (by simp)]
      have read₁ : r₄.vsrc lane (.vgpr (temp + 8)) = r.vsrc lane a >>> 16 := firstShift
      have read₂ : r₄.vsrc lane (.vgpr (temp + 9)) = r.vsrc lane b >>> 16 := secondShift
      have read₃ : r₄.vsrc lane (.vgpr (temp + 10)) = r.vsrc lane c >>> 16 := thirdShift
      simp only [read₁, read₂, read₃] at clamped
      exact ⟨value, clamped, short_holds element short value _ _ _ _ joinedHigh.symm holds⟩
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member ⊢
    have within : ∀ k < 13, temp + k = index → index = dst ∨ ∃ a < 13, temp + a = index := fun k small same => .inr ⟨k, small, same⟩
    rcases member with ((((((h | h) | h) | h | ⟨k, small, h⟩) | h | ⟨k, small, h⟩) | h) | h)
    · exact within 8 (by omega) h.symm
    · exact within 9 (by omega) h.symm
    · exact within 10 (by omega) h.symm
    · exact within 11 (by omega) h.symm
    · exact within k (by omega) h
    · exact within 12 (by omega) h.symm
    · exact within k (by omega) h
    · exact within 11 (by omega) h.symm
    · exact .inl h
  · intro index member
    simpa using member

/-! ### `.f32x2` -/

/-- Two words written by one instruction. -/
theorem two_step {instr : Instr} {r : Regs} {dst : Nat} {low high : Fin 64 → Word}
    (effect : ∀ next, instr.effect r next = .regs [.v dst r.exec (Vector.ofFn low), .v (dst + 1) r.exec (Vector.ofFn high)] next) :
    ∃ r', Run [instr] r r' ∧ Writes r r' dst low ∧ Writes r r' (dst + 1) high ∧ Keeps r r' [dst, dst + 1] [] := by
  refine ⟨_, run_single effect, fun lane => ?_, fun lane => ?_, fun index outside => ?_, fun _ _ => rfl⟩
  · simp [Regs.setAll]
  · simp [Regs.setAll]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    simp [Regs.setAll, outside.1, outside.2]

theorem pair_arithmetic_expected : PairArithmeticExpected := by
  intro target op sat dst a b c r
  obtain ⟨add, mul, fma⟩ := F64.exact_word_expected
  -- The result of one lane for one half, as in the rows of `.f32`.
  let single (lane : Fin 64) (upper : Bool) : Word :=
    let read (source : VSrc × VSrc) (negative : Bool) := r.fsrc target lane ⟨if upper then source.2 else source.1, negative⟩
    match op with
    | .fma => F32.fma target (read a false) (read b false) (read c false)
    | .add => F32.add target (read a false) (read b false)
    | .sub => F32.add target (read a false) (read b true)
    | .mul => F32.mul target (read a false) (read b false)
  have value : ∀ lane upper, F32.decode (single lane upper) =
      (op.exact (F32.decode (r.vsrc lane (if upper then a.2 else a.1))) (F32.decode (r.vsrc lane (if upper then b.2 else b.1)))
        (F32.decode (r.vsrc lane (if upper then c.2 else c.1)))).round F32.rounded := by
    intro lane upper
    cases op with
    | fma => exact (F32.fma_expected target _ _ _).trans (fma _ _ _)
    | add => exact (F32.add_expected target _ _).trans (add _ _)
    | mul => exact (F32.mul_expected target _ _).trans (mul _ _)
    | sub =>
      refine (F32.add_expected target _ _).trans ((add _ _).trans ?_)
      simp only [Regs.fsrc, ite_true, F32.decode_negate]
      rfl
  obtain ⟨r₁, run₁, low₁, high₁, keeps₁⟩ : ∃ r₁, Run (pairCodeOf target op false dst a b c) r r₁ ∧
      Writes r r₁ dst (single · false) ∧ Writes r r₁ (dst + 1) (single · true) ∧ Keeps r r₁ [dst, dst + 1] [] := by
    cases op <;> exact two_step fun _ => rfl
  cases sat with
  | false =>
    refine ⟨r₁, _, _, run₁, low₁, high₁, fun lane on upper => ?_, keeps₁⟩
    cases upper <;> exact value lane _
  | true =>
    obtain ⟨r₂, low₂, run₂, writes₂, clamp₂, keeps₂⟩ := float_saturate_expected target dst (.vgpr dst) r₁
    obtain ⟨r₃, high₃, run₃, writes₃, clamp₃, keeps₃⟩ := float_saturate_expected target (dst + 1) (.vgpr (dst + 1)) r₂
    have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
    have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
    have run : Run (pairCodeOf target op true dst a b c) r r₃ := by
      have := run₁.append (run₂.append run₃)
      cases op <;> exact this
    refine ⟨r₃, low₂, high₃, run, fun lane => ?_, fun lane => ?_, fun lane on upper => ?_,
      ((keeps₁.append keeps₂).append keeps₃).mono (by simp) (by simp)⟩
    · rw [keeps₃.1 dst (by simp), writes₂ lane, e₁]
      cases on : r.exec[lane] with
      | true => rfl
      | false =>
        have := low₁ lane
        rw [on] at this
        exact this
    · rw [writes₃ lane, e₂]
      cases on : r.exec[lane] with
      | true => rfl
      | false =>
        have := high₁ lane
        rw [on] at this
        rw [keeps₂.1 (dst + 1) (by simp)]
        exact this
    · cases upper with
      | false =>
        intro _ _ _ x order
        refine clamp₂ lane x ?_
        change F32.order (F32.decode (r₁.vgpr dst)[lane]) = _
        rw [low₁.active lane on, value lane false]
        exact order
      | true =>
        intro _ _ _ x order
        refine clamp₃ lane x ?_
        change F32.order (F32.decode (r₂.vgpr (dst + 1))[lane]) = _
        rw [keeps₂.1 (dst + 1) (by simp), high₁.active lane on, value lane true]
        exact order

end AMDGPU.Lowering.Rows
