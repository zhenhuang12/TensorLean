import AMDGPU.Frontend.TranslateCapturedSpec

/-! Every captured kernel has a structured program, and wrong ones are rejected. -/

namespace AMDGPU.Frontend

-- Decoding recurses once for each word, and the longest kernel has 5392.
set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem captured_structures_expected : CapturedStructuresExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 8000000 in
theorem wrong_statements_expected : WrongStatementsExpected := by
  unfold WrongStatementsExpected
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem wrong_structures_expected : WrongStructuresExpected := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end AMDGPU.Frontend
