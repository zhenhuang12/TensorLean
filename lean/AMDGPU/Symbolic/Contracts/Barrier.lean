import AMDGPU.Symbolic.Contracts.BarrierSpec
import AMDGPU.Symbolic.MetaTheory.GridSoundVal
import AMDGPU.Symbolic.MetaTheory.StoredRuns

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
  generalize p.lgkm.filterMap (·.known) = ops
  generalize (p.olderLgkm || p.lgkm.any (·.isForgotten)) = older
  cases ops <;> cases older <;> simp

theorem lds_kept_expected : LdsKeptExpected := by
  intro op
  cases op <;> simp only [SymOp.dest, Bool.cond_eq_ite]

theorem unwaited_expected : UnwaitedExpected := by
  intro _ _ P access g i env G pc interval older ops
  refine and_congr_right fun _ => forall₂_congr fun op _ => ⟨fun h => ⟨?_, fun entry member shared k lt => ?_⟩,
    fun h => ⟨?_, fun entry member shared k lt => .inl (h.2 entry member shared k lt), fun late byte stores => ?_⟩⟩
  · rw [← SymOp.denote_puts op env G P.globalEnd]; exact h.stores
  · exact (h.reads entry member shared k lt).elim id fun handed => handed.2.1.elim
  · rw [SymOp.denote_puts]; exact h.1
  · obtain ⟨entry, listed, _⟩ := stores
    cases op <;> first | (cases late; done) | (simp only [SymOp.denote, Pending.placed, Pending.stores] at listed; cases listed)

theorem load_crosses_expected : LoadCrossesExpected := fun _ _ _ _ _ _ _ _ _ _ reads load plain =>
  Stores.carries reads load plain

theorem barrier_runs_expected : BarrierRunsExpected := by
  intro target
  cases target <;> decide +kernel

end AMDGPU.Symbolic.Contracts
