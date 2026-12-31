import AMDGPU.Symbolic.Contracts.SimplifyEngineSpec
import AMDGPU.Symbolic.MetaTheory.StepSound
import AMDGPU.Symbolic.Contracts.TermEval
import AMDGPU.Symbolic.Evaluate

namespace AMDGPU.Symbolic.Contracts

theorem rules_expected : RulesExpected := rules_sound

theorem first_match_expected : FirstMatchExpected := fun _ sound => firstMatch_sound sound

theorem simplify_expected : SimplifyExpected := build_expected rules rules_sound

theorem folding_accepted : FoldingAccepted := by
  unfold FoldingAccepted
  exact ⟨by kernel_rfl, by kernel_rfl⟩

end AMDGPU.Symbolic.Contracts
