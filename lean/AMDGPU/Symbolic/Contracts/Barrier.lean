import AMDGPU.Symbolic.Contracts.BarrierSpec

/-! Proofs of `BarrierSpec`. -/

namespace AMDGPU.Symbolic.Contracts

theorem barrier_issues_expected : BarrierIssuesExpected :=
  fun _ _ _ running fetch => .barrier running fetch rfl

theorem unfinished_use_faults_expected : UnfinishedUseFaultsExpected := by
  intro program access w op instr size running fetch member hazard
  refine ⟨running, ?_⟩
  rw [fetch]
  exact .inl ⟨op, member, hazard⟩

theorem unfinished_use_refused_expected : UnfinishedUseRefusedExpected := by
  intro code readbacks decisions p dest instr size fetch member hazard
  have found : (p.vm.any (·.hazard instr) || p.lgkm.any (·.hazard instr)) = true := by
    rw [← List.any_append]
    exact List.any_eq_true.mpr ⟨dest, member, hazard⟩
  simp only [step, force_eq, fetch, found, cond_true]

theorem barrier_passed_expected : BarrierPassedExpected := by
  intro code readbacks decisions p size fetch
  have quiet (dests : List Dest) : dests.any (·.hazard .barrier) = false := by
    refine List.any_eq_false.mpr fun dest _ => ?_
    cases vector : dest.vector <;> simp [Dest.hazard, force_eq, vector, Instr.vregs, Instr.sregs,
      Instr.vwrites, Instr.vreads, Instr.swrites, Instr.soperands, Instr.smasks]
  have same : effect .barrier (p.pc + size) p.regs = (p.regs, .barrier) := rfl
  simp only [step, force_eq, fetch, quiet, same, Bool.or_false, Bool.cond_false]
  cases p.lgkm <;> cases p.olderLgkm <;> simp

theorem unwaited_expected : UnwaitedExpected := fun _ _ _ _ _ _ _ _ _ holds => holds

theorem barrier_runs_expected : BarrierRunsExpected := by
  intro target
  cases target <;> decide +kernel

end AMDGPU.Symbolic.Contracts
