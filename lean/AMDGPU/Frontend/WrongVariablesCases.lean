import AMDGPU.Frontend.AnchorsSpec
import AMDGPU.Frontend.Stages

/-! Wrong locations, and claims about variables without a register, are rejected. -/

namespace AMDGPU.Frontend

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem wrong_variables_expected : WrongVariablesExpected := by
  unfold WrongVariablesExpected
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  decide_parts

theorem unplaced_variable_rejected : UnplacedVariableRejected := by
  unfold UnplacedVariableRejected; decide_parts

end AMDGPU.Frontend
