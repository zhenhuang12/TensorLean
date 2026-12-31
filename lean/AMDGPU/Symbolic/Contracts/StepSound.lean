import AMDGPU.Symbolic.Contracts.StepSoundSpec
import AMDGPU.Symbolic.MetaTheory.StepSoundVal

namespace AMDGPU.Symbolic.Contracts

theorem effect_expected : EffectExpected := fun env r S instr next h =>
  have outcome := effect_sound (env := env) (r := r) (G := S.graph) instr next S h (.refl _)
  ⟨outcome.describes, outcome.le, outcome.post⟩

theorem effect_writes_expected : EffectWritesExpected := by
  intro env r S instr next writes target checks h found holds
  obtain ⟨describes, _, is⟩ := effect_expected env r S instr next h
  rw [found] at is
  cases is with
  | regs concrete jump _ eq => exact ⟨_, _, eq holds, jump, (applyAll_sound describes concrete).1⟩

theorem effect_memory_expected : EffectMemoryExpected := by
  intro env r S instr next queue op checks h found holds
  obtain ⟨_, _, is⟩ := effect_expected env r S instr next h
  rw [found] at is
  cases is with
  | memory op _ eq => rw [eq holds, op.eq]

end AMDGPU.Symbolic.Contracts
