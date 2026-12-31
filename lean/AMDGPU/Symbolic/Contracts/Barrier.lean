import AMDGPU.Symbolic.Contracts.BarrierSpec
import AMDGPU.Symbolic.MetaTheory.GridSoundVal

/-! Proofs of `BarrierSpec`. -/

namespace AMDGPU.Symbolic.Contracts

theorem barrier_issues_expected : BarrierIssuesExpected :=
  fun _ _ _ running fetch => .barrier running fetch rfl

theorem unfinished_use_faults_expected : UnfinishedUseFaultsExpected := by
  intro program access w op instr size running fetch member hazard blocks
  refine ⟨running, ?_⟩
  rw [fetch]
  rw [Wave.outstanding, List.append_assoc] at member
  exact .inl ((List.mem_append.mp member).imp (fun member => ⟨op, member, blocks member⟩) fun member =>
    ⟨op, member, hazard⟩)

theorem unfinished_use_refused_expected : UnfinishedUseRefusedExpected := by
  intro code readbacks decisions p dest instr size fetch member hazard blocks
  have found : (p.vm.any (·.blocks instr) || p.lgkm.any (·.hazard instr)) = true := by
    rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
    exact (List.mem_append.mp member).imp (fun member => ⟨dest, member, blocks member⟩) fun member =>
      ⟨dest, member, hazard⟩
  simp only [step, force_eq, fetch, found, cond_true]

theorem barrier_passed_expected : BarrierPassedExpected := by
  intro code readbacks decisions p size fetch
  have quiet (dests : List Dest) : dests.any (·.hazard .barrier) = false := by
    refine List.any_eq_false.mpr fun dest _ => ?_
    cases vector : dest.vector <;> simp [Dest.hazard, force_eq, vector, Instr.vregs, Instr.sregs,
      Instr.vwrites, Instr.vreads, Instr.swrites, Instr.soperands, Instr.smasks]
  have free (dests : List Dest) : dests.any (·.blocks .barrier) = false := quiet dests
  have same : effect .barrier (p.pc + size) p.regs = (p.regs, .barrier) := rfl
  simp only [step, force_eq, fetch, quiet, free, same, Bool.or_false, Bool.cond_false]
  generalize p.lgkm.filterMap (·.known) = ops
  generalize (p.olderLgkm || p.lgkm.any (·.isForgotten)) = older
  cases ops <;> cases older <;> simp

theorem lds_kept_expected : LdsKeptExpected := by
  intro op
  cases op <;> simp only [SymOp.dest, Bool.cond_eq_ite]

theorem unwaited_expected : UnwaitedExpected := by
  intro _ _ P access g i env G pc interval older ops
  refine and_congr_right fun _ => forall₂_congr fun op _ => ?_
  have same := op.puts_eq env G P.globalEnd .lds
  refine ⟨fun h => ⟨same ▸ h.stores, fun entry member inside k lt => ?_⟩,
    fun h => ⟨same.symm ▸ h.1, fun entry member inside k lt => .inl (h.2 entry member inside k lt),
      fun late _ stores => absurd stores (SymOp.late_stores late)⟩⟩
  exact (h.reads entry member inside k lt).elim id fun handed => handed.2.1.elim

theorem load_crosses_expected : LoadCrossesExpected := fun _ _ _ _ _ _ _ _ _ _ reads load =>
  Stores.carries reads load

theorem barrier_runs_expected : BarrierRunsExpected := by
  intro target
  cases target <;> decide +kernel

end AMDGPU.Symbolic.Contracts
