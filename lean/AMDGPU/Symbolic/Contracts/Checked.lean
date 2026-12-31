import AMDGPU.Symbolic.Contracts.CheckedSpec
import AMDGPU.Symbolic.MetaTheory.Checked

/-! Proofs of `CheckedSpec`. -/

namespace AMDGPU.Symbolic.Checked

theorem sound_expected : SoundExpected := fun _ _ _ _ => checkWords_sound

theorem accepts : Accepts := by intro target; cases target <;> decide +kernel

theorem refuses : Refuses := by intro target; cases target <;> decide +kernel

end AMDGPU.Symbolic.Checked
