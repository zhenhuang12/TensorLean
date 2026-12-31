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

theorem barrier_runs_expected : BarrierRunsExpected := by
  intro target
  cases target <;> decide +kernel

end AMDGPU.Symbolic.Contracts
