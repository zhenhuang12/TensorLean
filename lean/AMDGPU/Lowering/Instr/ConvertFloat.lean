import AMDGPU.Lowering.Instr.ConvertFloatSpec
import AMDGPU.Lowering.Instr.ConvertOnce
import AMDGPU.Lowering.Instr.DivideDouble

/-! Proofs for `cvt` between float types with all modifiers, and for the functions of `.f64`. -/

namespace AMDGPU.Lowering.Rows

theorem integral_value (target : Target) (mode : IntegerRound) (x : Double) :
    IntegralValue mode (F64.decode x) (F64.decode (mode.opcode64.eval target x 0 0)) := by
  have eval := F64.decode_integral target mode x 0 0
  cases h : F64.decode x with
  | nan => rw [h] at eval; exact eval
  | inf negative => rw [h] at eval; exact eval
  | finite s m =>
    have known : F64.number? x = some (F32.signed s m) := by simp only [F64.number?, h]
    have value := F64.integral_number (b := 0) (c := 0) target mode known
    simp only [F64.number?] at value
    split at value
    · rename_i s' m' found
      exact ⟨mode.round (F32.signed s m), s', m', round_takes mode _, found, Option.some_inj.mp value⟩
    · cases value

theorem modify_double (target : Target) (source : Element) (mode : Option IntegerRound) (sat : Bool) (low high : VSrc)
    (temp p : Nat) (r : Regs) (free : p + 2 ≤ execReg) (away : high ≠ .vgpr temp) :
    ∃ r', Run (modifyDouble target source mode sat low high temp p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        Modified mode sat (source.value (r.vsrc lane low) (r.vsrc lane high)) (pairValue r' temp lane)) ∧
      Keeps r r' [temp, temp + 1] [p, p + 1] := by
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := widen_element target source temp low high r away
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ : ∃ r₂, Run (match mode with
      | none => []
      | some mode => [.f64 target mode.opcode64 temp (doubleRegister temp) (doubleLiteral 0) (doubleLiteral 0)]) r₁ r₂ ∧
      (∀ lane : Fin 64, r₁.exec[lane] = true → match mode with
        | none => pairValue r₂ temp lane = pairValue r₁ temp lane
        | some mode => IntegralValue mode (pairValue r₁ temp lane) (pairValue r₂ temp lane)) ∧
      Keeps r₁ r₂ [temp, temp + 1] [] := by
    cases mode with
    | none => exact ⟨r₁, .nil _, fun _ _ => rfl, (Keeps.refl r₁).mono (by simp) (by simp)⟩
    | some mode =>
      obtain ⟨r₂, run, first, second, keeps⟩ := pair_step (r := r₁)
        (instr := .f64 target mode.opcode64 temp (doubleRegister temp) (doubleLiteral 0) (doubleLiteral 0))
        (value := fun lane => mode.opcode64.eval target (r₁.vsrc64 lane (.vgpr temp)) 0 0) fun _ => rfl
      refine ⟨r₂, run, fun lane on => ?_, keeps⟩
      dsimp only
      rw [pairValue_written first second on]
      exact integral_value target mode _
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ : ∃ r₃, Run (if sat then saturateDouble temp p else []) r₂ r₃ ∧
      (∀ lane : Fin 64, r₂.exec[lane] = true → if sat then Clamped (pairValue r₂ temp lane) (pairValue r₃ temp lane)
        else pairValue r₃ temp lane = pairValue r₂ temp lane) ∧ Keeps r₂ r₃ [temp, temp + 1] [p, p + 1] := by
    cases sat with
    | true => exact saturate_double temp p r₂ free
    | false => exact ⟨r₂, .nil _, fun _ _ => rfl, (Keeps.refl r₂).mono (by simp) (by simp)⟩
  refine ⟨r₃, run₁.append (run₂.append run₃), fun lane on => ⟨pairValue r₂ temp lane, ?_, value₃ lane (by rw [e₂]; exact on)⟩,
    ((keeps₁.append keeps₂).append keeps₃).mono (by simp) (by simp)⟩
  have second := value₂ lane (by rw [e₁]; exact on)
  rw [value₁ lane on] at second
  cases mode <;> exact second

theorem convert_float_expected : ConvertFloatExpected := by
  intro target source result mode sat dst low high temp p r wide free away apart
  obtain ⟨r₁, run₁, value, keeps₁⟩ := modify_double target source mode sat low high temp p r (by omega) away
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec fun index member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    omega
  obtain ⟨r₂, word, run₂, writes, holds, keeps₂⟩ := narrow_once_expected target result dst temp p r₁ wide free apart
  refine ⟨r₂, word, run₁.append run₂, fun lane => ?_, fun lane on => ?_, (keeps₁.append keeps₂).mono ?_ ?_⟩
  · rw [writes lane, e₁, keeps₁.1 dst (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
  · exact ⟨_, value lane on, holds lane (by rw [e₁]; exact on)⟩
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member ⊢
    omega
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member ⊢
    omega

theorem convert_to_double_expected : ConvertToDoubleExpected :=
  fun target source mode sat low high temp p r free away => modify_double target source mode sat low high temp p r free away

theorem double_root_expected : DoubleRootExpected := by
  intro target dst a r code operand near accurate
  exact ⟨double_result (fun _ => rfl) fun lane => accurate.rcp _, double_result (fun _ => rfl) fun lane => accurate.sqrt _,
    double_result (fun _ => rfl) fun lane => accurate.rsq _⟩

theorem reciprocal_double_expected : ReciprocalDoubleExpected := by
  intro target dst a temp p r free left apart
  obtain ⟨r₁, run₁⟩ := lanes_plain (loadDoubleSteps temp 0x3ff0000000000000) (by
    simp only [loadDoubleSteps, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩) rfl r
  obtain ⟨load, active, -, keeps₁⟩ := run₁
  have keeps₁ : Keeps r r₁ [temp, temp + 1] [] := keeps₁
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have same (index : Nat) (h : index < temp ∨ temp + 2 ≤ index) : r₁.vgpr index = r.vgpr index :=
    keeps₁.1 index (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  obtain ⟨r₂, run₂, on₂, off₂, keeps₂⟩ := divide_double_expected target dst temp a (temp + 2) p r₁ free (by omega) (by omega) (by omega)
  refine ⟨r₂, load.append run₂, fun lane on => ?_, fun lane off => ?_, (keeps₁.append keeps₂).mono ?_ (by simp)⟩
  · rw [on₂ lane (by rw [e₁]; exact on)]
    have one : r₁.vsrc64 lane (.vgpr temp) = 0x3ff0000000000000 := by
      refine (congrArg (fun view => view.pair temp) (active lane on)).trans ?_
      simp only [loadDoubleSteps, runLanes, List.foldl, LaneStep.apply, LaneView.pair, ite_true, ite_false, Nat.left_eq_add,
        one_ne_zero, pair_code]
    have operand : r₁.vsrc64 lane (.vgpr a) = r.vsrc64 lane (.vgpr a) := by
      simp only [Regs.vsrc64, same a (by omega), same (a + 1) (by omega)]
    rw [one, operand]
  · rw [off₂ lane (by rw [e₁]; exact off)]
    simp only [Regs.vsrc64, same dst (by omega), same (dst + 1) (by omega)]
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member ⊢
    omega

end AMDGPU.Lowering.Rows
