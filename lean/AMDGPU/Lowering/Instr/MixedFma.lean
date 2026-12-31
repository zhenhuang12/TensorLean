import AMDGPU.Lowering.Instr.DoubleRows
import AMDGPU.Lowering.Instr.ElementRows
import AMDGPU.Lowering.Instr.MixedFmaSpec

/-! Proof of `fma.t.s` for every pair of float types. -/

namespace AMDGPU.Lowering.Rows

/-- The number in a register pair. -/
def pairValue (r : Regs) (first : Nat) (lane : Fin 64) : Value :=
  F64.decode ((r.vgpr (first + 1))[lane] ++ (r.vgpr first)[lane])

theorem pairValue_keeps {r r' : Regs} {vregs sregs : List Nat} (keeps : Keeps r r' vregs sregs) (first : Nat)
    (low : first ∉ vregs) (high : first + 1 ∉ vregs) (lane : Fin 64) : pairValue r' first lane = pairValue r first lane := by
  rw [pairValue, pairValue, keeps.1 first low, keeps.1 (first + 1) high]

theorem pairValue_written {r r' : Regs} {first : Nat} {value : Fin 64 → Double} {lane : Fin 64}
    (low : Writes r r' first fun lane => (value lane).extractLsb' 0 32)
    (high : Writes r r' (first + 1) fun lane => (value lane).extractLsb' 32 32) (on : r.exec[lane] = true) :
    pairValue r' first lane = F64.decode (value lane) := by
  rw [pairValue, low.active lane on, high.active lane on, pair_code]

theorem widen_element (target : Target) (element : Element) (temp : Nat) (low high : VSrc) (r : Regs)
    (away : high ≠ .vgpr temp) :
    ∃ r', Run (widenElement target element temp low high) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        pairValue r' temp lane = element.value (r.vsrc lane low) (r.vsrc lane high)) ∧
      Keeps r r' [temp, temp + 1] [] := by
  obtain ⟨-, -, -, widen, -⟩ := F64.double_expected
  have fromWord : ∀ (q : Regs) (source : VSrc), ∃ q', Run [.cvtF64F32 target false temp source] q q' ∧
      (∀ lane : Fin 64, q.exec[lane] = true → pairValue q' temp lane = F32.decode (q.vsrc lane source)) ∧
      Keeps q q' [temp, temp + 1] [] := fun q source => by
    obtain ⟨q', run, first, second, keeps⟩ := pair_step (r := q) (instr := .cvtF64F32 target false temp source)
      (value := fun lane => F64.ofF32 target (q.vsrc lane source)) fun _ => rfl
    exact ⟨q', run, fun lane on => (pairValue_written first second on).trans (widen target _), keeps⟩
  -- The types of 16 bits go through binary32.
  have twice : ∀ (instr : Instr) (value : Fin 64 → Word),
      (∀ next, instr.effect r next = .regs [.v temp r.exec (Vector.ofFn value)] next) →
      ∃ r', Run ([instr] ++ [.cvtF64F32 target false temp (.vgpr temp)]) r r' ∧
        (∀ lane : Fin 64, r.exec[lane] = true → pairValue r' temp lane = F32.decode (value lane)) ∧
        Keeps r r' [temp, temp + 1] [] := fun instr value effect => by
    obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step effect
    obtain ⟨r₂, run₂, wide, keeps₂⟩ := fromWord r₁ (.vgpr temp)
    refine ⟨r₂, run₁.append run₂, fun lane on => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
    rw [wide lane (by rw [keeps₁.sameExec (by simp)]; exact on)]
    exact congrArg _ (writes₁.active lane on)
  cases element with
  | f32 => exact fromWord r low
  | f16 =>
    obtain ⟨r', run, value, keeps⟩ := twice (.fop1 target .cvtF32F16 temp ⟨low, false⟩)
      (fun lane => F16.toF32 target (r.vsrc lane low)) fun _ => rfl
    exact ⟨r', run, fun lane on => (value lane on).trans (F16.decode_toF32 target _), keeps⟩
  | bf16 =>
    obtain ⟨r', run, value, keeps⟩ := twice (.vop2 .lshlrev temp (.scalar (.lit 16)) low)
      (fun lane => VOp2.lshlrev.eval 16 (r.vsrc lane low)) fun _ => rfl
    exact ⟨r', run, fun lane on => (value lane on).trans (widen_bf16 _), keeps⟩
  | f64 =>
    obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r) (instr := .vop1 .mov temp low)
      (value := fun lane => r.vsrc lane low) fun _ => rfl
    obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁) (instr := .vop1 .mov (temp + 1) high)
      (value := fun lane => r₁.vsrc lane high) fun _ => rfl
    refine ⟨r₂, run₁.append run₂, fun lane on => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
    rw [pairValue, writes₂.active lane (by rw [keeps₁.sameExec (by simp)]; exact on), keeps₂.1 temp (by simp),
      writes₁.active lane on, keeps₁.sameSource high (fun index same member =>
        away (by rw [same, List.mem_singleton.mp member])) (by simp)]
    rfl

/-! ### Clamping -/

theorem less_order (a b : Double) (p q : WithBot (WithTop ℚ)) (first : F32.order (F64.decode a) = some p)
    (second : F32.order (F64.decode b) = some q) : F64.less a b = decide (p < q) := by
  unfold F64.less
  generalize F64.decode a = a at first
  generalize F64.decode b = b at second
  rcases a with _ | (_ | _) | ⟨s, x⟩ <;> rcases b with _ | (_ | _) | ⟨t, y⟩ <;>
    simp only [F32.order, Option.some.injEq, reduceCtorEq] at first second <;> subst first second <;>
    simp [WithBot.coe_lt_coe, ← WithBot.coe_top]

theorem zero_double : F32.order (F64.decode 0) = some (((0 : ℚ) : WithTop ℚ) : WithBot (WithTop ℚ)) := by
  simp [F64.decode, F64.exponent, F32.order, F32.signed]

theorem one_double : F32.order (F64.decode 0x3ff0000000000000) =
    some (((1 : ℚ) : WithTop ℚ) : WithBot (WithTop ℚ)) := by
  simp only [F64.decode, F64.exponent, F32.order, F32.signed]
  norm_num

/-- Replace the pair `temp` by a constant in the lanes of the mask `p`. -/
theorem select_pair (temp p : Nat) (low high : Word) (r : Regs) :
    ∃ r', Run [.vcndmask temp (.vgpr temp) (.scalar (.lit low)) p,
        .vcndmask (temp + 1) (.vgpr (temp + 1)) (.scalar (.lit high)) p] r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → pairValue r' temp lane =
        if r.mask p lane then F64.decode (high ++ low) else pairValue r temp lane) ∧
      Keeps r r' [temp, temp + 1] [] := by
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r) (instr := .vcndmask temp (.vgpr temp) (.scalar (.lit low)) p)
    (value := fun lane => if r.mask p lane then low else (r.vgpr temp)[lane]) fun _ => rfl
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
    (instr := .vcndmask (temp + 1) (.vgpr (temp + 1)) (.scalar (.lit high)) p)
    (value := fun lane => if r₁.mask p lane then high else (r₁.vgpr (temp + 1))[lane]) fun _ => rfl
  refine ⟨r₂, run₁.append run₂, fun lane on => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
  rw [pairValue, writes₂.active lane (by rw [keeps₁.sameExec (by simp)]; exact on), keeps₂.1 temp (by simp),
    writes₁.active lane on, keeps₁.sameMask p (by simp) (by simp), keeps₁.1 (temp + 1) (by simp)]
  split_ifs <;> rfl

theorem compare_doubles (r : Regs) (p : Nat) (a b : FSrc64) :
    ∃ r', Run [.vcmpLtF64 p a b] r r' ∧
      (∀ lane, r'.mask p lane = (r.exec[lane] && F64.less (r.fsrc64 lane a) (r.fsrc64 lane b))) ∧
      Keeps r r' [] [p, p + 1] := by
  refine ⟨_, run_single fun _ => rfl, fun lane => ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · rw [mask_writeS64, getLsbD_ofFnLE]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2

theorem saturate_double (temp p : Nat) (r : Regs) (free : p + 2 ≤ execReg) :
    ∃ r', Run (saturateDouble temp p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → Clamped (pairValue r temp lane) (pairValue r' temp lane)) ∧
      Keeps r r' [temp, temp + 1] [p, p + 1] := by
  obtain ⟨r₁, run₁, below, keeps₁⟩ := compare_doubles r p ⟨.vgpr temp, false⟩ ⟨.scalar (.lit 0), false⟩
  obtain ⟨r₂, run₂, first, keeps₂⟩ := select_pair temp p 0 0 r₁
  obtain ⟨r₃, run₃, above, keeps₃⟩ := compare_doubles r₂ p ⟨.scalar (.lit 0x3ff0000000000000), false⟩ ⟨.vgpr temp, false⟩
  obtain ⟨r₄, run₄, second, keeps₄⟩ := select_pair temp p 0 0x3ff00000 r₃
  have low : ∀ index ∈ [p, p + 1], index < execReg := fun index member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    omega
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec low
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec low).trans e₂
  refine ⟨r₄, ((run₁.append run₂).append run₃).append run₄, fun lane on x order => ?_,
    (((keeps₁.append keeps₂).append keeps₃).append keeps₄).mono (by simp) (by simp)⟩
  have less₁ : r₁.mask p lane = decide (x < ((0 : ℚ) : WithTop ℚ)) := by
    rw [below, on, Bool.true_and]
    exact less_order _ _ _ _ order zero_double
  have middle : F32.order (pairValue r₂ temp lane) = some (x ⊔ ((0 : ℚ) : WithTop ℚ)) := by
    rw [first lane (by rw [e₁]; exact on), less₁, pairValue_keeps keeps₁ temp (by simp) (by simp)]
    by_cases small : x < ((0 : ℚ) : WithTop ℚ)
    · rw [decide_eq_true small, ite_eq_left rfl, sup_eq_right.mpr small.le]
      exact zero_double
    · rw [decide_eq_false small, ite_eq_right Bool.false_ne_true, sup_eq_left.mpr (not_lt.mp small), order]
  have less₂ : r₃.mask p lane = decide (((1 : ℚ) : WithTop ℚ) < x ⊔ ((0 : ℚ) : WithTop ℚ)) := by
    rw [above, e₂, on, Bool.true_and]
    exact less_order _ _ _ _ one_double middle
  rw [second lane (by rw [e₃]; exact on), less₂, pairValue_keeps keeps₃ temp (by simp) (by simp)]
  by_cases large : ((1 : ℚ) : WithTop ℚ) < x ⊔ ((0 : ℚ) : WithTop ℚ)
  · rw [decide_eq_true large, ite_eq_left rfl, inf_eq_right.mpr large.le]
    exact one_double
  · rw [decide_eq_false large, ite_eq_right Bool.false_ne_true, inf_eq_left.mpr (not_lt.mp large), middle]

/-! ### The result type -/

theorem word_step (target : Target) (dst temp : Nat) (r : Regs) :
    ∃ (r' : Regs) (word : Fin 64 → Word), Run [.cvtF32F64 target false dst ⟨.vgpr temp, false⟩] r r' ∧
      Writes r r' dst word ∧
      (∀ lane, F32.decode (word lane) = (Exact.of (pairValue r temp lane)).round F32.rounded) ∧
      Keeps r r' [dst] [] := by
  obtain ⟨-, -, -, -, narrow⟩ := F64.double_expected
  obtain ⟨r', run, writes, keeps⟩ := vector_step (r := r) (instr := .cvtF32F64 target false dst ⟨.vgpr temp, false⟩)
    (value := fun lane => F64.toF32 target ((r.vgpr (temp + 1))[lane] ++ (r.vgpr temp)[lane])) fun _ => rfl
  exact ⟨r', _, run, writes, fun lane => narrow target _, keeps⟩

/-- Rounding to bf16 on both targets. -/
theorem round_step (dst source temp p : Nat) (r : Regs) (free : p + 4 ≤ execReg)
    (sourceApart : source < temp ∨ temp + 5 ≤ source) (dstApart : dst < temp ∨ temp + 5 ≤ dst) :
    ∃ (r' : Regs) (word : Fin 64 → Word), Run ((roundPlacement dst source temp p).instrs roundCode) r r' ∧
      Writes r r' dst word ∧ (∀ lane, RoundsToBf16 (r.vgpr source)[lane] (half (word lane) false)) ∧
      Keeps r r' (dst :: (List.range 5).map (temp + ·)) ((List.range 4).map (p + ·)) := by
  obtain ⟨round, rounds, ⟨-, -, one⟩, -⟩ := round_bf16_expected
  have fits : (roundPlacement dst source temp p).Fits roundCode := by
    refine ⟨fun index member => ?_, fun index member => ?_, fun _ member => ?_, ?_, fun _ member => ?_, ?_, ?_⟩
    · simp only [roundPlacement, List.mem_singleton, VSrc.vgpr.injEq] at member
      subst member
      exact sourceApart
    · simp [roundPlacement] at member
    · simp [roundPlacement] at member
    · change dst + 1 ≤ temp ∨ temp + 5 ≤ dst
      omega
    · simp [roundPlacement] at member
    · exact List.Pairwise.nil
    · exact free
  obtain ⟨r', words, masks, run, values, writes, -, keeps⟩ := one (roundPlacement dst source temp p) r fits rfl rfl rfl
  refine ⟨r', _, run, writes 0 (by decide), fun lane => ?_, keeps.mono ?_ ?_⟩
  · have value := (values lane _ rfl).1
    have code : half ((words lane).getD 0 0) false = round (r.vgpr source)[lane] := by
      apply BitVec.eq_of_toNat_eq
      have here := (List.cons.inj value).1
      change ((words lane).getD 0 0).toNat % 2 ^ 16 = (round (BitVec.ofNat 32 (r.vgpr source)[lane].toNat)).toNat at here
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at here
      rw [half, BitVec.extractLsb'_toNat]
      simpa using here
    rw [code]
    exact rounds _
  · intro index member
    simpa [Placement.vregs, roundPlacement, roundCode, roundBf16, Code.temps, Step.words] using member
  · intro index member
    simpa [Placement.sregs, roundPlacement, roundCode, roundBf16, Code.maskTemps, Step.masks] using member

/-- The registers that a result of the type takes. -/
def elementRegs (element : Element) (dst : Nat) : List Nat := if element = .f64 then [dst, dst + 1] else [dst]

theorem narrow_element (target : Target) (element : Element) (dst temp p : Nat) (r : Regs) (free : p + 4 ≤ execReg)
    (apart : dst + 1 < temp ∨ temp + 8 ≤ dst) :
    ∃ (r' : Regs) (low high : Fin 64 → Word), Run (narrowElement target element dst temp p) r r' ∧
      Writes r r' dst low ∧ (element = .f64 → Writes r r' (dst + 1) high) ∧
      (∀ lane : Fin 64, r.exec[lane] = true → element.Holds (pairValue r temp lane) (low lane) (high lane)) ∧
      Keeps r r' (elementRegs element dst ++ (List.range 8).map (temp + ·)) ((List.range 4).map (p + ·)) := by
  cases element with
  | f32 =>
    obtain ⟨r', word, run, writes, value, keeps⟩ := word_step target dst temp r
    exact ⟨r', word, word, run, writes, nofun, fun lane _ => value lane,
      keeps.mono (by simp [elementRegs]) (by simp)⟩
  | f16 =>
    obtain ⟨r₁, word, run₁, writes₁, value, keeps₁⟩ := word_step target temp temp r
    obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁) (instr := .fop1 target .cvtF16F32 dst ⟨.vgpr temp, false⟩)
      (value := fun lane => (0 : Half) ++ F16.ofF32 target (r₁.vgpr temp)[lane]) fun _ => rfl
    have exec : r₁.exec = r.exec := keeps₁.sameExec (by simp)
    refine ⟨r₂, fun lane => (0 : Half) ++ F16.ofF32 target (r₁.vgpr temp)[lane], fun _ => 0, run₁.append run₂, fun lane => ?_, nofun, fun lane on => ?_,
      (keeps₁.append keeps₂).mono ?_ (by simp)⟩
    · rw [writes₂ lane, exec, keeps₁.1 dst (by simp; omega)]
    · change F16.decode (half _ false) = _
      rw [half_low, decode_narrow, writes₁.active lane on, value]
    · intro index member
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, elementRegs, reduceCtorEq, ite_false,
        List.mem_map, List.mem_range] at member ⊢
      rcases member with rfl | rfl
      · exact .inr ⟨0, by omega, rfl⟩
      · exact .inl rfl
  | bf16 =>
    obtain ⟨r₁, word, run₁, writes₁, value, keeps₁⟩ := word_step target temp temp r
    obtain ⟨r₂, code, run₂, writes₂, rounds, keeps₂⟩ := round_step dst temp (temp + 1) p r₁ free (by omega) (by omega)
    have exec : r₁.exec = r.exec := keeps₁.sameExec (by simp)
    refine ⟨r₂, code, fun _ => 0, run₁.append run₂, fun lane => ?_, nofun, fun lane on => ?_,
      (keeps₁.append keeps₂).mono ?_ (by simp)⟩
    · rw [writes₂ lane, exec, keeps₁.1 dst (by simp; omega)]
    · refine ⟨word lane, value lane, ?_⟩
      have := rounds lane
      rwa [writes₁.active lane on] at this
    · intro index member
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, elementRegs, reduceCtorEq, ite_false,
        List.mem_map, List.mem_range] at member ⊢
      rcases member with rfl | rfl | ⟨k, small, rfl⟩
      · exact .inr ⟨0, by omega, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨k + 1, by omega, by omega⟩
  | f64 =>
    obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r) (instr := .vop1 .mov dst (.vgpr temp))
      (value := fun lane => (r.vgpr temp)[lane]) fun _ => rfl
    obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁) (instr := .vop1 .mov (dst + 1) (.vgpr (temp + 1)))
      (value := fun lane => (r₁.vgpr (temp + 1))[lane]) fun _ => rfl
    have exec : r₁.exec = r.exec := keeps₁.sameExec (by simp)
    refine ⟨r₂, fun lane => (r.vgpr temp)[lane], fun lane => (r.vgpr (temp + 1))[lane], run₁.append run₂, fun lane => ?_, fun _ lane => ?_, fun lane _ => rfl,
      (keeps₁.append keeps₂).mono (by simp [elementRegs]) (by simp)⟩
    · rw [keeps₂.1 dst (by simp), writes₁ lane]
    · rw [writes₂ lane, exec, keeps₁.1 (dst + 1) (by simp), keeps₁.1 (temp + 1) (by simp; omega)]

theorem mixed_fma_expected : MixedFmaExpected := by
  intro target op temp p r free dstApart vector scalar
  have away : ∀ source ∈ op.operands, ∀ index : Nat, temp ≤ index → index < temp + 8 → source ≠ .vgpr index := by
    rintro _ member index low high rfl
    have := vector index member
    omega
  obtain ⟨r₁, run₁, first, keeps₁⟩ := widen_element target op.s temp op.a.1 op.a.2 r
    (away _ (by simp [MixedFma.operands]) temp (by omega) (by omega))
  obtain ⟨r₂, run₂, second, keeps₂⟩ := widen_element target op.s (temp + 2) op.b.1 op.b.2 r₁
    (away _ (by simp [MixedFma.operands]) (temp + 2) (by omega) (by omega))
  obtain ⟨r₃, run₃, third, keeps₃⟩ := widen_element target op.t (temp + 4) op.c.1 op.c.2 r₂
    (away _ (by simp [MixedFma.operands]) (temp + 4) (by omega) (by omega))
  have same₁ : ∀ source ∈ op.operands, ∀ lane, r₁.vsrc lane source = r.vsrc lane source := fun source member lane =>
    keeps₁.sameSource source (fun index here inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      exact away source member index (by omega) (by omega) here) (by simp) lane
  have same₂ : ∀ source ∈ op.operands, ∀ lane, r₂.vsrc lane source = r.vsrc lane source := fun source member lane =>
    (keeps₂.sameSource source (fun index here inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      exact away source member index (by omega) (by omega) here) (by simp) lane).trans (same₁ source member lane)
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  obtain ⟨-, -, fused, -, -⟩ := F64.double_expected
  obtain ⟨r₄, run₄, low₄, high₄, keeps₄⟩ := pair_step (r := r₃)
    (instr := .f64 target .fma temp ⟨.vgpr temp, false⟩ ⟨.vgpr (temp + 2), false⟩ ⟨.vgpr (temp + 4), false⟩)
    (value := fun lane => F64Op.fma.eval target ((r₃.vgpr (temp + 1))[lane] ++ (r₃.vgpr temp)[lane])
      ((r₃.vgpr (temp + 2 + 1))[lane] ++ (r₃.vgpr (temp + 2))[lane])
      ((r₃.vgpr (temp + 4 + 1))[lane] ++ (r₃.vgpr (temp + 4))[lane])) fun _ => rfl
  have e₄ : r₄.exec = r.exec := (keeps₄.sameExec (by simp)).trans e₃
  have sum : ∀ lane : Fin 64, r.exec[lane] = true → pairValue r₄ temp lane =
      (Exact.fma (op.s.value (r.vsrc lane op.a.1) (r.vsrc lane op.a.2))
        (op.s.value (r.vsrc lane op.b.1) (r.vsrc lane op.b.2))
        (op.t.value (r.vsrc lane op.c.1) (r.vsrc lane op.c.2))).round F64.rounded := fun lane on => by
    rw [pairValue_written low₄ high₄ (by rw [e₃]; exact on), fused]
    change (Exact.fma (pairValue r₃ temp lane) (pairValue r₃ (temp + 2) lane) (pairValue r₃ (temp + 4) lane)).round _ = _
    rw [third lane (by rw [e₂]; exact on), pairValue_keeps keeps₃ (temp + 2) (by simp) (by simp),
      second lane (by rw [e₁]; exact on), pairValue_keeps keeps₃ temp (by simp; omega) (by simp),
      pairValue_keeps keeps₂ temp (by simp; omega) (by simp), first lane on, same₁ op.b.1 (by simp [MixedFma.operands]),
      same₁ op.b.2 (by simp [MixedFma.operands]), same₂ op.c.1 (by simp [MixedFma.operands]),
      same₂ op.c.2 (by simp [MixedFma.operands])]
  obtain ⟨r₅, run₅, clamped, keeps₅⟩ : ∃ r₅, Run (if op.sat then saturateDouble temp p else []) r₄ r₅ ∧
      (∀ lane : Fin 64, r₄.exec[lane] = true → if op.sat then Clamped (pairValue r₄ temp lane) (pairValue r₅ temp lane)
        else pairValue r₅ temp lane = pairValue r₄ temp lane) ∧ Keeps r₄ r₅ [temp, temp + 1] [p, p + 1] := by
    cases op.sat with
    | true => exact saturate_double temp p r₄ (by omega)
    | false => exact ⟨r₄, .nil _, fun _ _ => rfl, (Keeps.refl r₄).mono (by simp) (by simp)⟩
  have e₅ : r₅.exec = r.exec := (keeps₅.sameExec (fun index member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    omega)).trans e₄
  obtain ⟨r₆, low, high, run₆, writesLow, writesHigh, holds, keeps₆⟩ := narrow_element target op.t op.dst temp p r₅ free
    dstApart
  have before := (((keeps₁.append keeps₂).append keeps₃).append keeps₄).append keeps₅
  have fresh : ∀ index : Nat, index = op.dst ∨ index = op.dst + 1 → r₅.vgpr index = r.vgpr index := fun index here =>
    before.1 index (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      omega)
  refine ⟨r₆, low, high, run₁.append (run₂.append (run₃.append (run₄.append (run₅.append run₆)))), fun lane => ?_,
    fun wide lane => ?_, fun lane on => ⟨pairValue r₅ temp lane, ?_, holds lane (by rw [e₅]; exact on)⟩,
    (before.append keeps₆).mono ?_ ?_⟩
  · rw [writesLow lane, e₅, fresh _ (.inl rfl)]
  · rw [writesHigh wide lane, e₅, fresh _ (.inr rfl)]
  · have := clamped lane (by rw [e₄]; exact on)
    rw [sum lane on] at this
    exact this
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range, elementRegs]
      at member ⊢
    rcases member with small | inside
    · exact .inr ⟨index - temp, by omega, by omega⟩
    · exact inside
  · intro index member
    simp only [List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at member ⊢
    rcases member with small | inside
    · exact ⟨index - p, by omega, by omega⟩
    · exact inside

end AMDGPU.Lowering.Rows
