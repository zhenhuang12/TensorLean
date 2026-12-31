import AMDGPU.Lowering.Instr.DivideFloatSpec
import AMDGPU.Lowering.Instr.UnaryRows
import AMDGPU.Reconstruct.Numerics.Division

/-! Proofs for float division. -/

namespace AMDGPU.Lowering.Rows

open F32 (decode)
open Reconstruct.Numerics (divisionSequence divisionUnit)

theorem scale_step (target : Target) (dst mask : Nat) (value denominator numerator : VSrc) (r : Regs) :
    let scaled (lane : Fin 64) := F32.divScale target (r.vsrc lane value) (r.vsrc lane denominator) (r.vsrc lane numerator)
    ∃ r', Run [.divScale target dst mask value denominator numerator] r r' ∧ Writes r r' dst (fun lane => (scaled lane).1) ∧
      (∀ lane, r'.mask mask lane = (r.exec[lane] && (scaled lane).2)) ∧ Keeps r r' [dst] [mask, mask + 1] := by
  intro scaled
  let first := r.setAll [.v dst r.exec (Vector.ofFn fun lane => (scaled lane).1)]
  let bits : BitVec 64 := BitVec.ofFnLE fun lane : Fin 64 => r.exec[lane] && (scaled lane).2
  have run : Run [.divScale target dst mask value denominator numerator] r (first.setAll (writeS64 mask bits)) :=
    run_single (writes := .v dst r.exec (Vector.ofFn fun lane => (scaled lane).1) :: writeS64 mask bits) fun _ => rfl
  refine ⟨_, run, fun lane => ?_, fun lane => ?_, fun index outside => ?_, fun index outside => ?_⟩
  · change (first.vgpr dst)[lane] = _
    simp [first, Regs.setAll]
  · exact (mask_writeS64 _ _ _ _).trans (getLsbD_ofFnLE _ _)
  · change first.vgpr index = _
    simp only [List.mem_singleton] at outside
    simp [first, Regs.setAll, outside]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2

set_option maxHeartbeats 1600000 in
/-- The registers of the sequence, in the lanes that run. -/
theorem divide_words (target : Target) (n d temp p : Nat) (r : Regs) (first : n < temp ∨ temp + 5 ≤ n)
    (second : d < temp ∨ temp + 5 ≤ d) (free : p + 2 ≤ vccReg) :
    ∃ r', Run (divideWords target n d temp p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        (r'.vgpr n)[lane] = divisionSequence target (r.vgpr n)[lane] (r.vgpr d)[lane]) ∧
      Keeps r r' (n :: (List.range 5).map (temp + ·)) [p, p + 1, vccReg, vccReg + 1] := by
  have vcc : @Eq ℕ vccReg 106 := rfl
  have exec : @Eq ℕ execReg 126 := rfl
  obtain ⟨r₁, run₁, w₁, -, k₁⟩ := scale_step target temp p (.vgpr d) (.vgpr d) (.vgpr n) r
  obtain ⟨r₂, run₂, w₂, k₂⟩ := vector_step (r := r₁) (instr := .approx target .rcp (temp + 1) (.vgpr temp))
    (value := fun lane => (device target).recip (r₁.vgpr temp)[lane]) fun _ => rfl
  obtain ⟨r₃, run₃, w₃, m₃, k₃⟩ := scale_step target (temp + 2) vccReg (.vgpr n) (.vgpr d) (.vgpr n) r₂
  obtain ⟨r₄, run₄, w₄, k₄⟩ := vector_step (r := r₃)
    (instr := .fop3 target .fma (temp + 3) ⟨.vgpr temp, true⟩ ⟨.vgpr (temp + 1), false⟩ ⟨.scalar (.lit 0x3f800000), false⟩)
    (value := fun lane => F32.fma target (F32.negate target (r₃.vgpr temp)[lane]) (r₃.vgpr (temp + 1))[lane] 0x3f800000) fun _ => rfl
  obtain ⟨r₅, run₅, w₅, k₅⟩ := vector_step (r := r₄)
    (instr := .fop3 target .fma (temp + 1) ⟨.vgpr (temp + 3), false⟩ ⟨.vgpr (temp + 1), false⟩ ⟨.vgpr (temp + 1), false⟩)
    (value := fun lane => F32.fma target (r₄.vgpr (temp + 3))[lane] (r₄.vgpr (temp + 1))[lane] (r₄.vgpr (temp + 1))[lane]) fun _ => rfl
  obtain ⟨r₆, run₆, w₆, k₆⟩ := vector_step (r := r₅)
    (instr := .fop2 target .mul (temp + 3) ⟨.vgpr (temp + 2), false⟩ ⟨.vgpr (temp + 1), false⟩)
    (value := fun lane => F32.mul target (r₅.vgpr (temp + 2))[lane] (r₅.vgpr (temp + 1))[lane]) fun _ => rfl
  obtain ⟨r₇, run₇, w₇, k₇⟩ := vector_step (r := r₆)
    (instr := .fop3 target .fma (temp + 4) ⟨.vgpr temp, true⟩ ⟨.vgpr (temp + 3), false⟩ ⟨.vgpr (temp + 2), false⟩)
    (value := fun lane => F32.fma target (F32.negate target (r₆.vgpr temp)[lane]) (r₆.vgpr (temp + 3))[lane] (r₆.vgpr (temp + 2))[lane])
    fun _ => rfl
  obtain ⟨r₈, run₈, w₈, k₈⟩ := vector_step (r := r₇)
    (instr := .fop3 target .fma (temp + 3) ⟨.vgpr (temp + 4), false⟩ ⟨.vgpr (temp + 1), false⟩ ⟨.vgpr (temp + 3), false⟩)
    (value := fun lane => F32.fma target (r₇.vgpr (temp + 4))[lane] (r₇.vgpr (temp + 1))[lane] (r₇.vgpr (temp + 3))[lane]) fun _ => rfl
  obtain ⟨r₉, run₉, w₉, k₉⟩ := vector_step (r := r₈)
    (instr := .fop3 target .fma (temp + 4) ⟨.vgpr temp, true⟩ ⟨.vgpr (temp + 3), false⟩ ⟨.vgpr (temp + 2), false⟩)
    (value := fun lane => F32.fma target (F32.negate target (r₈.vgpr temp)[lane]) (r₈.vgpr (temp + 3))[lane] (r₈.vgpr (temp + 2))[lane])
    fun _ => rfl
  obtain ⟨r₁₀, run₁₀, w₁₀, k₁₀⟩ := vector_step (r := r₉)
    (instr := .divFmas target (temp + 4) (.vgpr (temp + 4)) (.vgpr (temp + 1)) (.vgpr (temp + 3)))
    (value := fun lane => F32.divFmas target (r₉.mask vccReg lane) (r₉.vgpr (temp + 4))[lane] (r₉.vgpr (temp + 1))[lane]
      (r₉.vgpr (temp + 3))[lane]) fun _ => rfl
  obtain ⟨r₁₁, run₁₁, w₁₁, k₁₁⟩ := vector_step (r := r₁₀)
    (instr := .divFixup target n (.vgpr (temp + 4)) (.vgpr d) (.vgpr n))
    (value := fun lane => F32.divFixup target (r₁₀.vgpr (temp + 4))[lane] (r₁₀.vgpr d)[lane] (r₁₀.vgpr n)[lane]) fun _ => rfl
  have e₁ : r₁.exec = r.exec := k₁.sameExec (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have e₂ : r₂.exec = r.exec := (k₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (k₃.sameExec (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans e₂
  have e₄ : r₄.exec = r.exec := (k₄.sameExec (by simp)).trans e₃
  have e₅ : r₅.exec = r.exec := (k₅.sameExec (by simp)).trans e₄
  have e₆ : r₆.exec = r.exec := (k₆.sameExec (by simp)).trans e₅
  have e₇ : r₇.exec = r.exec := (k₇.sameExec (by simp)).trans e₆
  have e₈ : r₈.exec = r.exec := (k₈.sameExec (by simp)).trans e₇
  have e₉ : r₉.exec = r.exec := (k₉.sameExec (by simp)).trans e₈
  have e₁₀ : r₁₀.exec = r.exec := (k₁₀.sameExec (by simp)).trans e₉
  have t₀ : temp ∉ [temp + 1] ∧ temp ∉ [temp + 2] ∧ temp ∉ [temp + 3] ∧ temp ∉ [temp + 4] := by simp
  have t₁ : temp + 1 ∉ [temp + 2] ∧ temp + 1 ∉ [temp + 3] ∧ temp + 1 ∉ [temp + 4] := by simp
  have t₂ : temp + 2 ∉ [temp + 3] ∧ temp + 2 ∉ [temp + 1] ∧ temp + 2 ∉ [temp + 4] := by simp
  have t₃ : temp + 3 ∉ [temp + 4] ∧ temp + 3 ∉ [temp + 1] := by simp
  have out : ∀ index : Nat, index < temp ∨ temp + 5 ≤ index → index ∉ [temp] ∧ index ∉ [temp + 1] ∧ index ∉ [temp + 2] ∧
      index ∉ [temp + 3] ∧ index ∉ [temp + 4] := fun index away => by simp only [List.mem_singleton]; omega
  have kept : ∀ index : Nat, index < temp ∨ temp + 5 ≤ index → r₂.vgpr index = r.vgpr index ∧ r₁₀.vgpr index = r.vgpr index :=
    fun index away => by
      obtain ⟨o₀, o₁, o₂, o₃, o₄⟩ := out index away
      have two : r₂.vgpr index = r.vgpr index := (k₂.1 _ o₁).trans (k₁.1 _ o₀)
      exact ⟨two, by rw [k₁₀.1 _ o₄, k₉.1 _ o₄, k₈.1 _ o₃, k₇.1 _ o₄, k₆.1 _ o₃, k₅.1 _ o₁, k₄.1 _ o₃, k₃.1 _ o₂, two]⟩
  refine ⟨r₁₁, run₁.append (run₂.append (run₃.append (run₄.append (run₅.append (run₆.append (run₇.append (run₈.append
    (run₉.append (run₁₀.append run₁₁))))))))), fun lane on => ?_,
    ((((((((((k₁.append k₂).append k₃).append k₄).append k₅).append k₆).append k₇).append k₈).append k₉).append k₁₀).append k₁₁).mono
      ?_ ?_⟩
  · have a (q : Regs) (same : q.exec = r.exec) : q.exec[lane] = true := by rw [same]; exact on
    -- The value of each register where it is read.
    have d₁ : (r₁.vgpr temp)[lane] = _ := w₁.active lane on
    have d₃ : (r₃.vgpr temp)[lane] = (r₁.vgpr temp)[lane] := by rw [k₃.1 _ t₀.2.1, k₂.1 _ t₀.1]
    have d₆ : (r₆.vgpr temp)[lane] = (r₁.vgpr temp)[lane] := by rw [k₆.1 _ t₀.2.2.1, k₅.1 _ t₀.1, k₄.1 _ t₀.2.2.1, d₃]
    have d₈ : (r₈.vgpr temp)[lane] = (r₁.vgpr temp)[lane] := by rw [k₈.1 _ t₀.2.2.1, k₇.1 _ t₀.2.2.2, d₆]
    have estimate : (r₃.vgpr (temp + 1))[lane] = (device target).recip (r₁.vgpr temp)[lane] := by
      rw [k₃.1 _ t₁.1, w₂.active lane (a r₁ e₁)]
    have scaled : (r₃.vgpr (temp + 2))[lane] = _ := w₃.active lane (a r₂ e₂)
    have error : (r₄.vgpr (temp + 3))[lane] = _ := w₄.active lane (a r₃ e₃)
    have estimate₄ : (r₄.vgpr (temp + 1))[lane] = (r₃.vgpr (temp + 1))[lane] := by rw [k₄.1 _ t₁.2.1]
    have reciprocal : (r₅.vgpr (temp + 1))[lane] = _ := w₅.active lane (a r₄ e₄)
    have scaled₅ : (r₅.vgpr (temp + 2))[lane] = (r₃.vgpr (temp + 2))[lane] := by rw [k₅.1 _ t₂.2.1, k₄.1 _ t₂.1]
    have quotient : (r₆.vgpr (temp + 3))[lane] = _ := w₆.active lane (a r₅ e₅)
    have scaled₆ : (r₆.vgpr (temp + 2))[lane] = (r₃.vgpr (temp + 2))[lane] := by rw [k₆.1 _ t₂.1, scaled₅]
    have remainder : (r₇.vgpr (temp + 4))[lane] = _ := w₇.active lane (a r₆ e₆)
    have reciprocal₇ : (r₇.vgpr (temp + 1))[lane] = (r₅.vgpr (temp + 1))[lane] := by rw [k₇.1 _ t₁.2.2, k₆.1 _ t₁.2.1]
    have quotient₇ : (r₇.vgpr (temp + 3))[lane] = (r₆.vgpr (temp + 3))[lane] := by rw [k₇.1 _ t₃.1]
    have refined : (r₈.vgpr (temp + 3))[lane] = _ := w₈.active lane (a r₇ e₇)
    have scaled₈ : (r₈.vgpr (temp + 2))[lane] = (r₃.vgpr (temp + 2))[lane] := by rw [k₈.1 _ t₂.1, k₇.1 _ t₂.2.2, scaled₆]
    have last : (r₉.vgpr (temp + 4))[lane] = _ := w₉.active lane (a r₈ e₈)
    have reciprocal₉ : (r₉.vgpr (temp + 1))[lane] = (r₅.vgpr (temp + 1))[lane] := by rw [k₉.1 _ t₁.2.2, k₈.1 _ t₁.2.1, reciprocal₇]
    have refined₉ : (r₉.vgpr (temp + 3))[lane] = (r₈.vgpr (temp + 3))[lane] := by rw [k₉.1 _ t₃.1]
    have mask : r₉.mask vccReg lane = (F32.divScale target (r.vgpr n)[lane] (r.vgpr d)[lane] (r.vgpr n)[lane]).2 := by
      rw [k₉.sameMask vccReg List.not_mem_nil List.not_mem_nil, k₈.sameMask vccReg List.not_mem_nil List.not_mem_nil, k₇.sameMask vccReg List.not_mem_nil List.not_mem_nil,
        k₆.sameMask vccReg List.not_mem_nil List.not_mem_nil, k₅.sameMask vccReg List.not_mem_nil List.not_mem_nil, k₄.sameMask vccReg List.not_mem_nil List.not_mem_nil, m₃,
        a r₂ e₂, Bool.true_and]
      simp only [Regs.vsrc, (kept n first).1, (kept d second).1]
    rw [w₁₁.active lane (a r₁₀ e₁₀), (kept n first).2, (kept d second).2, w₁₀.active lane (a r₉ e₉), mask, last, reciprocal₉, refined₉,
      d₈, scaled₈, refined, remainder, reciprocal₇, quotient₇, d₆, scaled₆, quotient, scaled₅, reciprocal, error, estimate₄, d₃,
      estimate, scaled, d₁]
    simp only [Regs.vsrc, (kept n first).1, (kept d second).1]
    rfl
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member ⊢
    have within : ∀ k < 5, index = temp + k → index = n ∨ ∃ a < 5, temp + a = index := fun k small same => .inr ⟨k, small, same.symm⟩
    rcases member with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact within 0 (by omega) h
    · exact within 1 (by omega) h
    · exact within 2 (by omega) h
    · exact within 3 (by omega) h
    · exact within 1 (by omega) h
    · exact within 3 (by omega) h
    · exact within 4 (by omega) h
    · exact within 3 (by omega) h
    · exact within 4 (by omega) h
    · exact within 4 (by omega) h
    · exact .inl h
  · intro index member
    simpa using member

theorem divide_element_expected : DivideElementExpected := by
  intro target element high dst a b temp p r wide single free apart bSafe
  have vcc : @Eq ℕ vccReg 106 := rfl
  have exec : @Eq ℕ execReg 126 := rfl
  obtain ⟨r₁, run₁, value₁, k₁⟩ := load_element target element wide temp a high single r
  obtain ⟨r₂, run₂, value₂, k₂⟩ := load_element target element wide (temp + 1) b high single r₁
  obtain ⟨r₃, run₃, value₃, k₃⟩ := divide_words target temp (temp + 1) (temp + 2) p r₂ (by omega) (by omega) (by omega)
  obtain ⟨r₄, value, run₄, w₄, value₄, k₄⟩ := store_element target element wide dst temp (temp + 2) p r₃ (by omega) (by omega) (by omega)
  have e₁ : r₁.exec = r.exec := k₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (k₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (k₃.sameExec (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans e₂
  have other : ∀ lane, r₁.vsrc lane b = r.vsrc lane b := fun lane =>
    k₁.sameSource b (fun index same member => bSafe (by rw [same, List.mem_singleton.mp member])) (by simp) lane
  have before := (k₁.append k₂).append k₃
  refine ⟨r₄, value, run₁.append (run₂.append (run₃.append run₄)), fun lane => ?_, fun lane on => ?_, (before.append k₄).mono ?_ ?_⟩
  · rw [w₄ lane, e₃, before.1 dst fun member => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member
      rcases member with (h | h) | h | ⟨k, small, h⟩ <;> omega]
  · refine ⟨(r₂.vgpr temp)[lane], (r₂.vgpr (temp + 1))[lane], ?_, ?_, ?_⟩
    · rw [k₂.1 temp (by simp)]
      exact value₁ lane on
    · rw [value₂ lane (by rw [e₁]; exact on), other]
    · rw [← value₃ lane (by rw [e₂]; exact on)]
      exact value₄ lane
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member ⊢
    rcases member with ((h | h) | h | ⟨k, small, h⟩) | h | ⟨k, small, h⟩
    · exact .inr ⟨0, by omega, h.symm⟩
    · exact .inr ⟨1, by omega, h.symm⟩
    · exact .inr ⟨0, by omega, h.symm⟩
    · exact .inr ⟨k + 2, by omega, by omega⟩
    · exact .inl h
    · exact .inr ⟨k + 2, by omega, by omega⟩
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, List.mem_map, List.mem_range] at member ⊢
    rcases member with (h | h | h | h) | h
    · exact .inr ⟨0, by omega, h.symm⟩
    · exact .inr ⟨1, by omega, h.symm⟩
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h

theorem packed_divide_expected : PackedDivideExpected := by
  intro target element dst a b temp p r short free apart vector scalar
  have wide : element ≠ .f64 := by rcases short with rfl | rfl <;> nofun
  have single : element ≠ .f32 := by rcases short with rfl | rfl <;> nofun
  have vcc : @Eq ℕ vccReg 106 := rfl
  have exec : @Eq ℕ execReg 126 := rfl
  have bSafe : b ≠ .vgpr temp := fun same => by
    have := vector temp (by simp [same])
    omega
  obtain ⟨r₁, low, run₁, writes₁, value₁, keeps₁⟩ := divide_element_expected target element false (temp + 7) a b temp p r
    wide (fun _ => rfl) free (by omega) bSafe
  obtain ⟨r₂, high, run₂, writes₂, value₂, keeps₂⟩ := divide_element_expected target element true (temp + 8) a b temp p r₁
    wide (fun h => absurd h single) free (by omega) bSafe
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂)
    (instr := .vop2 .and (temp + 7) (.scalar (.lit 0xffff)) (.vgpr (temp + 7)))
    (value := fun lane => VOp2.and.eval 0xffff (r₂.vgpr (temp + 7))[lane]) fun _ => rfl
  obtain ⟨r₄, run₄, writes₄, keeps₄⟩ := vector_step (r := r₃)
    (instr := .vop3 .lshlOr dst (.vgpr (temp + 8)) (.scalar (.lit 16)) (.vgpr (temp + 7)))
    (value := fun lane => VOp3.lshlOr.eval (r₃.vgpr (temp + 8))[lane] 16 (r₃.vgpr (temp + 7))[lane]) fun _ => rfl
  have below : ∀ index ∈ [vccReg, vccReg + 1] ++ (List.range 4).map (p + ·), index < execReg := fun index member => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member
    rcases member with (h | h) | ⟨k, small, h⟩
    · rw [h]; decide
    · rw [h]; decide
    · rw [← h]
      exact (by omega : p + k < 126)
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec below
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec below).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  have operand : ∀ source ∈ [a, b], ∀ lane, r₁.vsrc lane source = r.vsrc lane source := fun source inside lane =>
    keeps₁.sameSource source
      (fun index same member => by
        have := vector index (same ▸ inside)
        simp only [List.mem_cons, List.mem_map, List.mem_range] at member
        rcases member with h | ⟨k, small, h⟩ <;> omega)
      (fun index same member => by
        have := scalar index (same ▸ inside)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member
        omega) lane
  have before := (keeps₁.append keeps₂).append keeps₃
  have joined : ∀ lane : Fin 64, r.exec[lane] = true →
      (r₄.vgpr dst)[lane] = VOp3.lshlOr.eval (high lane) 16 (VOp2.and.eval 0xffff (low lane)) := fun lane on => by
    rw [writes₄.active lane (by rw [e₃]; exact on), keeps₃.1 (temp + 8) (by simp), writes₂.active lane (by rw [e₁]; exact on),
      writes₃.active lane (by rw [e₂]; exact on), keeps₂.1 (temp + 7) (by simp), writes₁.active lane on]
  refine ⟨r₄, fun lane => (r₄.vgpr dst)[lane], run₁.append (run₂.append (run₃.append run₄)), fun lane => ?_, fun lane on upper => ?_,
    (before.append keeps₄).mono ?_ ?_⟩
  · cases on : r.exec[lane] with
    | true => rfl
    | false =>
      have := writes₄ lane
      rw [e₃, on, before.1 dst fun member => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member
        rcases member with ((h | ⟨k, small, h⟩) | h | ⟨k, small, h⟩) | h <;> omega] at this
      exact this
  · obtain ⟨joinedLow, joinedHigh⟩ := joined_halves (low lane) (high lane)
    simp only [joined lane on]
    cases upper with
    | false =>
      obtain ⟨x, y, first, second, third⟩ := value₁ lane on
      exact ⟨x, y, first, second, rounds_half short joinedLow third⟩
    | true =>
      obtain ⟨x, y, first, second, third⟩ := value₂ lane (by rw [e₁]; exact on)
      rw [operand a (by simp)] at first
      rw [operand b (by simp)] at second
      exact ⟨x, y, first, second, rounds_half short joinedHigh third⟩
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member ⊢
    rcases member with (((h | ⟨k, small, h⟩) | h | ⟨k, small, h⟩) | h) | h
    · exact .inr ⟨7, by omega, h.symm⟩
    · exact .inr ⟨k, by omega, h⟩
    · exact .inr ⟨8, by omega, h.symm⟩
    · exact .inr ⟨k, by omega, h⟩
    · exact .inr ⟨7, by omega, h.symm⟩
    · exact .inl h
  · intro index member
    simp only [List.mem_append, List.not_mem_nil, or_false] at member ⊢
    tauto

/-! ### The range of `.f16` -/

theorem half_range {code : Half} {s : Bool} {m : ℚ} (value : F16.decode code = .finite s m) (nonzero : m ≠ 0) :
    2 ^ (-24 : ℤ) ≤ |F32.signed s m| ∧ |F32.signed s m| ≤ 2 ^ (16 : ℤ) := by
  have magnitude : |F32.signed s m| = |m| := by cases s <;> simp [F32.signed]
  rw [magnitude]
  have exponent : (code.extractLsb' 10 5).toNat < 2 ^ 5 := (code.extractLsb' 10 5).isLt
  have mantissa : (code.extractLsb' 0 10).toNat < 2 ^ 10 := (code.extractLsb' 0 10).isLt
  unfold F16.decode at value
  dsimp only at value
  generalize (code.extractLsb' 10 5).toNat = e at *
  generalize (code.extractLsb' 0 10).toNat = f at *
  have small : (f : ℚ) ≤ 2 ^ 10 := by exact_mod_cast mantissa.le
  split_ifs at value with top zero bottom
  · obtain ⟨-, rfl⟩ := Value.finite.inj value
    have : f ≠ 0 := fun h => nonzero (by simp [h])
    have one : (1 : ℚ) ≤ f := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    rw [abs_of_nonneg (by positivity)]
    constructor
    · nlinarith [show (0 : ℚ) < 2 ^ (-24 : ℤ) by positivity]
    · calc (f : ℚ) * 2 ^ (-24 : ℤ) ≤ 2 ^ 10 * 2 ^ (-24 : ℤ) := by gcongr
        _ ≤ _ := by norm_num
  · obtain ⟨-, rfl⟩ := Value.finite.inj value
    rw [abs_of_nonneg (by positivity)]
    constructor
    · calc (2 : ℚ) ^ (-24 : ℤ) = 1 * 2 ^ (-24 : ℤ) := (one_mul _).symm
        _ ≤ ((f : ℚ) + 2 ^ 10) * 2 ^ ((e : ℤ) - 25) := by
          refine mul_le_mul ?_ (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
          linarith [show (0 : ℚ) ≤ f by positivity]
    · calc ((f : ℚ) + 2 ^ 10) * 2 ^ ((e : ℤ) - 25) ≤ (2 ^ 10 + 2 ^ 10) * 2 ^ (5 : ℤ) := by
            refine mul_le_mul (by linarith) (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
        _ = _ := by norm_num

theorem half_quotient_expected : HalfQuotientExpected := by
  intro target accurate a b x y high s t m n first second mNonzero nNonzero hx hy exact
  obtain ⟨xLow, xHigh⟩ := half_range first mNonzero
  obtain ⟨yLow, yHigh⟩ := half_range second nNonzero
  have yPositive : 0 < |F32.signed t n| := lt_of_lt_of_le (by positivity) yLow
  have weaken : ∀ i j : ℤ, i ≤ j → (2 : ℚ) ^ i ≤ 2 ^ j := fun i j le => zpow_le_zpow_right₀ (by norm_num) le
  refine Reconstruct.Numerics.division_error_expected target accurate x y _ _ (by rw [F32.number?, hx, first]) (by rw [F32.number?, hy, second])
    ((weaken _ _ (by norm_num)).trans xLow) ((weaken _ _ (by norm_num)).trans yLow) (yHigh.trans (weaken _ _ (by norm_num))) ?_ ?_
  · rw [abs_div, le_div_iff₀ yPositive]
    calc (2 : ℚ) ^ (-95 : ℤ) * |F32.signed t n| ≤ 2 ^ (-95 : ℤ) * 2 ^ (16 : ℤ) := by gcongr
      _ ≤ 2 ^ (-24 : ℤ) := by norm_num
      _ ≤ _ := xLow
  · rw [abs_div, div_lt_iff₀ yPositive]
    calc |F32.signed s m| ≤ 2 ^ (16 : ℤ) := xHigh
      _ < 2 ^ (95 : ℤ) * 2 ^ (-24 : ℤ) := by norm_num
      _ ≤ _ := by gcongr

end AMDGPU.Lowering.Rows
