import AMDGPU.Reconstruct.CertifiedSpec
import AMDGPU.Reconstruct.Sound

/-! The wait states of every execution follow from one check of the program. -/

namespace AMDGPU.Machine

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program}

/-- An instruction that does not end the wave continues at one of its successors. -/
theorem Issue.successor {w w' : Wave} (issue : Issue program w w') {instr : Instr} {size : Nat}
    (fetch : program w.pc = some (instr, size)) :
    w'.status = .done ∨ w'.pc ∈ instr.successors (w.pc + size) := by
  have falls : ∀ {effect}, instr.effect w.regs (w.pc + size) = effect →
      (∀ writes pc, effect ≠ .regs writes pc) → effect ≠ .exit →
      w.pc + size ∈ instr.successors (w.pc + size) := by
    rintro _ rfl jumps ends
    cases instr with
    | endpgm => exact absurd rfl ends
    | branch | cbranch => exact absurd rfl (jumps _ _)
    | _ => exact List.mem_singleton.mpr rfl
  cases issue with
  | regs _ fetch' effect =>
    cases fetch.symm.trans fetch'
    exact .inr (Instr.effect_successor effect)
  | @memory _ _ queue _ _ fetch' effect =>
    cases fetch.symm.trans fetch'
    exact .inr (by cases queue <;> exact falls effect (by simp) (by simp))
  | wait _ fetch' effect | barrier _ fetch' effect =>
    cases fetch.symm.trans fetch'
    exact .inr (falls effect (by simp) (by simp))
  | exit => exact .inl rfl

/-- A step that another agent takes leaves a wave's program counter and whether it has ended. -/
theorem Agent.keeps_pc {m m' : Machine Group waves} {agent : Agent Group waves}
    (acts : agent.Acts program m m') {g : Group} {i : Fin waves} (other : agent ≠ .issue g i) :
    (m'.wave g i).pc = (m.wave g i).pc ∧
      ((m'.wave g i).status = .done ↔ (m.wave g i).status = .done) := by
  cases agent with
  | issue h j =>
    obtain ⟨w, -, rfl⟩ := acts
    rw [setWave_other _ _ fun same => other (by cases same; rfl)]
    exact ⟨rfl, .rfl⟩
  | vm h j =>
    obtain ⟨op, rest, result, -, -, rfl⟩ := acts
    by_cases same : (g, i) = (h, j)
    · cases same; rw [complete_self]; exact ⟨rfl, .rfl⟩
    · rw [complete_other _ _ _ _ same]; exact ⟨rfl, .rfl⟩
  | lgkm h j position =>
    obtain ⟨before, op, after, result, -, -, -, -, rfl⟩ := acts
    by_cases same : (g, i) = (h, j)
    · cases same; rw [complete_self]; exact ⟨rfl, .rfl⟩
    · rw [complete_other _ _ _ _ same]; exact ⟨rfl, .rfl⟩
  | flat h j position =>
    obtain ⟨before, op, after, result, -, -, -, rfl⟩ := acts
    by_cases same : (g, i) = (h, j)
    · cases same; rw [complete_self]; exact ⟨rfl, .rfl⟩
    · rw [complete_other _ _ _ _ same]; exact ⟨rfl, .rfl⟩
  | barrier h =>
    obtain ⟨-, -, rfl⟩ := acts
    by_cases same : g = h
    · subst same
      rw [openBarrier_self]
      split
      · rename_i waiting; simp [waiting]
      · exact ⟨rfl, .rfl⟩
    · rw [openBarrier_other _ same]; exact ⟨rfl, .rfl⟩

theorem issued_path_expected : IssuedPathExpected := by
  intro Group _ waves program start m g i list issued
  suffices Instr.Path program (start.wave g i).pc list ∧ ((m.wave g i).status ≠ .done →
      ∀ rest, Instr.Path program (m.wave g i).pc rest →
        Instr.Path program (start.wave g i).pc (list ++ rest)) from this.1
  induction issued with
  | start => exact ⟨.nil _, fun _ _ path => path⟩
  | other _ acts different ih =>
    obtain ⟨pc, done⟩ := Agent.keeps_pc acts different
    rw [pc, ne_eq, done]
    exact ih
  | @issue list m m' instr size _ fetch acts ih =>
    obtain ⟨w, step, rfl⟩ := acts
    have alive : (m.wave g i).status ≠ .done := by rw [step.running]; simp
    refine ⟨ih.2 alive _ (.last fetch), fun running rest path => ?_⟩
    rw [setWave_self] at running path
    rw [List.append_assoc]
    exact ih.2 alive _ (.step fetch ((step.successor fetch).resolve_left running) path)

theorem spaced_expected : SpacedExpected := by
  intro Group _ waves target program length start inside checked g i list m issued
  refine Instr.wellSpaced_of_spacedAt (fun pc => ?_) (issued_path_expected _ _ _ _ _ _ _ _ issued)
  rcases Nat.lt_or_ge pc length with small | large
  · have := List.filter_eq_nil_iff.mp checked pc (List.mem_range.mpr small)
    simpa using this
  · simp [Instr.spacedAt, inside pc large]

theorem certified_expected : CertifiedExpected :=
  fun _ _ _ _ _ _ _ _ _ _ _ inside checked valid =>
    ⟨_, spaced_expected _ _ _ _ _ _ inside checked, valid.correct⟩

theorem correct_certified_expected : CorrectCertifiedExpected :=
  fun _ _ _ _ _ _ _ _ _ inside checked ⟨final, bound, correct, holds⟩ =>
    ⟨final, bound, ⟨spaced_expected _ _ _ _ _ _ inside checked, correct⟩, holds⟩

theorem shared_certified_expected : SharedCertifiedExpected :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ inside checked single sole valid =>
    ⟨_, spaced_expected _ _ _ _ _ _ inside checked, valid.correct single sole⟩

/-- A test program whose DPP move follows the write of its source too soon. Its position is
reported, and the program passes with the wait states. -/
example :
    let code (list : List Instr) : Program := fun pc => list[pc]?.map (·, 1)
    let write : Instr := .pk2 .gfx950 .add 2 2 4
    let use : Instr := .movDpp 4 2 .rowHalfMirror
    Instr.unspaced .gfx950 (code [write, use, .endpgm]) 3 = [0] ∧
      Instr.unspaced .gfx950 (code [write, .nop 2, use, .endpgm]) 4 = [] := by
  decide

end AMDGPU.Machine
