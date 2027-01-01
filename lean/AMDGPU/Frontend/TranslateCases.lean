import AMDGPU.Frontend.TranslateCapturedSpec
import AMDGPU.Frontend.Programs.AttnFwd942
import AMDGPU.Frontend.Programs.AttnFwd950
import AMDGPU.Frontend.Programs.BwdNoncausal942
import AMDGPU.Frontend.Programs.BwdNoncausal950
import AMDGPU.Frontend.Programs.BwdPreprocess942
import AMDGPU.Frontend.Programs.BwdPreprocess950

/-! Every captured kernel has a structured program, and no other statement matches its code. -/

namespace AMDGPU.Frontend

set_option Elab.async false
set_option maxHeartbeats 8000000

-- Decoding recurses once for each word, and the longest kernel has 5392.
set_option maxRecDepth 100000

theorem captured_structures_expected : CapturedStructuresExpected :=
  ⟨(loaded_heads Captures.attnFwd950_loaded).trans (by decide +kernel),
    (loaded_heads Captures.bwdPreprocess950_loaded).trans (by decide +kernel),
    (loaded_heads Captures.bwdNoncausal950_loaded).trans (by decide +kernel),
    (loaded_heads Captures.attnFwd942_loaded).trans (by decide +kernel),
    (loaded_heads Captures.bwdPreprocess942_loaded).trans (by decide +kernel),
    (loaded_heads Captures.bwdNoncausal942_loaded).trans (by decide +kernel)⟩

theorem wrong_statements_expected : WrongStatementsExpected := by
  unfold WrongStatementsExpected
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [loaded_structured Captures.attnFwd950_loaded
      (statement := (Captures.attnFwd950Program.structured.headD (0, .skip)).2) (by decide +kernel)]
    decide +kernel
  · rw [loaded_structured Captures.bwdPreprocess950_loaded
      (statement := (Captures.bwdPreprocess950Program.structured.headD (0, .skip)).2) (by decide +kernel)]
    decide +kernel
  · rw [loaded_structured Captures.bwdNoncausal950_loaded
      (statement := (Captures.bwdNoncausal950Program.structured.headD (0, .skip)).2) (by decide +kernel)]
    decide +kernel
  · rw [loaded_structured Captures.attnFwd942_loaded
      (statement := (Captures.attnFwd942Program.structured.headD (0, .skip)).2) (by decide +kernel)]
    decide +kernel
  · rw [loaded_structured Captures.bwdPreprocess942_loaded
      (statement := (Captures.bwdPreprocess942Program.structured.headD (0, .skip)).2) (by decide +kernel)]
    decide +kernel
  · rw [loaded_structured Captures.bwdNoncausal942_loaded
      (statement := (Captures.bwdNoncausal942Program.structured.headD (0, .skip)).2) (by decide +kernel)]
    decide +kernel

end AMDGPU.Frontend
