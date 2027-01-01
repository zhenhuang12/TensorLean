import AMDGPU.Lowering.Instr.MatrixOrderSpec
import AMDGPU.Lowering.Instr.Sequence

/-! Proofs that matrix instructions complete in the order of issue. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem product_effect {instr : Instr} {r : Regs} (product : instr.Product) :
    (r.full = true ∧ ∃ writes, ∀ next, instr.effect r next = .regs writes next) ∨ ∀ next, instr.effect r next = .fault := by
  by_cases full : r.full = true
  · refine .inl ⟨full, ?_⟩
    cases product <;> exact ⟨_, fun next => ite_eq_left full⟩
  · refine .inr fun next => ?_
    cases product <;> exact ite_eq_right full

theorem matrix_order_expected : MatrixOrderExpected Group waves := by
  refine ⟨fun instr r next product full => ?_, fun program g i m instr size writes product running fetch effect w => ⟨fun issue => ?_, ?_⟩,
    fun program g i start m done run => ?_⟩
  · rcases product_effect (r := r) product with ⟨-, writes, same⟩ | fault
    · exact ⟨writes, same next⟩
    · cases product <;> · have := fault next
                          simp [Instr.effect, full] at this
  · have only {other : Instr} {size' : Nat} (fetch' : program (m.wave g i).pc = some (other, size')) :
        other.effect (m.wave g i).regs ((m.wave g i).pc + size') = .regs writes ((m.wave g i).pc + size) := by
      cases fetch.symm.trans fetch'
      exact effect
    cases issue with
    | regs _ fetch' effect' => cases (only fetch').symm.trans effect'; rfl
    | memory _ fetch' effect' => cases (only fetch').symm.trans effect'
    | wait _ fetch' effect' => cases (only fetch').symm.trans effect'
    | barrier _ fetch' effect' => cases (only fetch').symm.trans effect'
    | exit _ fetch' effect' => cases (only fetch').symm.trans effect'
  · rintro rfl
    exact .regs running fetch effect
  · induction run with
    | start => exact ⟨.nil _, rfl, .start⟩
    | @issue done m instr size writes before product running fetch effect ih =>
      obtain ⟨run, idle, reachable⟩ := ih
      refine ⟨?_, ?_, reachable.step (.issue g i (.regs running fetch effect))⟩
      · rw [setWave_wave]
        rcases product_effect (r := (m.wave g i).regs) product with ⟨-, writes', same⟩ | fault
        · have := (same _).symm.trans effect
          cases this
          exact run.append (run_single same)
        · rw [fault] at effect
          cases effect
      · rw [setWave_wave]
        exact idle
    | other before step wave ih =>
      obtain ⟨run, idle, reachable⟩ := ih
      exact ⟨by rwa [wave], by rwa [wave], reachable.step step⟩

end AMDGPU.Lowering.Rows
