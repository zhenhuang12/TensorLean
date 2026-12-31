import AMDGPU.Reconstruct.ReloadSpec
import AMDGPU.Reconstruct.Schedule
import AMDGPU.Semantics.MachineScratch

/-! Proofs of `ReloadSpec`. -/

namespace AMDGPU

namespace Plan

theorem reload_expected : ReloadExpected := by
  intro Group waves P program access g i x count dst slot size fits active fetch older apart
  refine ⟨_, .reload active fetch (fun op member => ?_) apart rfl, rfl, rfl, ⟨_, rfl⟩, ?_⟩
  · obtain ⟨first, mask, values, rfl, scratch⟩ := older op member
    exact Pending.scratch_blocks fits scratch
  · simp only [push, Pending.writes_deliver]
    obtain ⟨scalars, -, lanes⟩ := Machine.setAll_block dst x.regs.exec
      (x.regs.block (scratchReg + slot) count) count x.regs
    refine ⟨scalars, fun reg lane => (lanes reg lane).trans ?_⟩
    by_cases inside : dst ≤ reg ∧ reg < dst + count
    · have short : reg - dst < count := by omega
      simp only [Regs.block, short, ite_true, Nat.add_assoc]
    · rw [ite_eq_right fun h => inside h.2, ite_eq_right fun h => inside h.2]

theorem reload_limits_expected : ReloadLimitsExpected := by
  rintro Group waves P program access g i x y count dst slot size fetch ⟨op, member, hazard⟩ next
  have quiet : ∀ {instr size'}, program x.pc = some (instr, size') → x.Quiet instr → False :=
    fun fetch' quiet => by
      cases fetch.symm.trans fetch'
      have := quiet.lgkm op member
      rw [hazard] at this
      cases this
  cases next.moves_none with
  | memory _ fetch' free => exact quiet fetch' free
  | regs _ fetch' clear | wait _ fetch' clear | exit _ fetch' clear => exact quiet fetch' (.of_clear clear)
  | barrier _ fetch' effect => exact quiet fetch' (.of_clear fun op _ => barrier_no_hazard effect op)

end Plan

end AMDGPU
