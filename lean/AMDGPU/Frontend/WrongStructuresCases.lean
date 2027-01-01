import AMDGPU.Frontend.Programs.BwdNoncausal942
import AMDGPU.Frontend.WrongStructures950Cases

/-! A changed branch into a loop is rejected. -/

namespace AMDGPU.Frontend

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem wrong_structures_expected : WrongStructuresExpected := by
  refine ⟨wrong_structures950.1, wrong_structures950.2, ?_, ?_⟩
  · exact wrong_structure (program := Captures.bwdNoncausal942Program) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (accept_of_stages (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  · exact wrong_structure (program := Captures.bwdNoncausal942Program) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (accept_of_stages (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

end AMDGPU.Frontend
