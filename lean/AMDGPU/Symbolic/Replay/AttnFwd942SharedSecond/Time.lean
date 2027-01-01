import AMDGPU.Symbolic.MetaTheory.TermEval
import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Run

/-! When the values of the run are known. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second

set_option maxRecDepth 1000000

theorem finished : result.1.finished = true := by kernel_rfl

theorem wf : graph.Wf := Graph.check_sound (by kernel_rfl)

evaluate_def bounds := (.ok (Contracts.LdsUse.bounds result.2 28) : Except Unit (List Nat))

theorem time : timely graph bounds result.2 = true := by
  unfold timely
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨all_of_chunks 4 7 (by kernel_rfl) fun k small => ?_, by kernel_rfl, by kernel_rfl⟩
  match k, small with
  | 0, _ => show _ = true; kernel_rfl
  | 1, _ => show _ = true; kernel_rfl
  | 2, _ => show _ = true; kernel_rfl
  | 3, _ => show _ = true; kernel_rfl
  | 4, _ => show _ = true; kernel_rfl
  | 5, _ => show _ = true; kernel_rfl
  | 6, _ => show _ = true; kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second
