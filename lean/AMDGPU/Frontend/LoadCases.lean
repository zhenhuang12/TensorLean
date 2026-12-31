import AMDGPU.Frontend.LoadSpec
import AMDGPU.Frontend.Stages
import AMDGPU.Frontend.Programs.AttnFwd942
import AMDGPU.Frontend.Programs.AttnFwd950
import AMDGPU.Frontend.Programs.BwdNoncausal942
import AMDGPU.Frontend.Programs.BwdNoncausal950
import AMDGPU.Frontend.Programs.BwdPreprocess942
import AMDGPU.Frontend.Programs.BwdPreprocess950

/-! What a certificate loads is what the file holds. -/

namespace AMDGPU.Frontend

theorem get_ok {α : Type} : ∀ {result : Result α} (accepted : result.isOk = true),
    result = .ok (result.get accepted)
  | .ok _, _ => rfl

theorem load_kernel_expected : LoadKernelExpected := by
  intro file name accepted
  obtain ⟨kernel, read, made⟩ := Result.bind_ok (get_ok accepted)
  obtain ⟨same, checked⟩ := kernel_load made
  dsimp only
  rw [same]
  exact ⟨read, checked⟩

theorem load_expected : LoadExpected := by
  intro file accepted
  obtain ⟨kernel, only, made⟩ := Result.bind_ok (get_ok accepted)
  obtain ⟨same, checked⟩ := kernel_load made
  dsimp only
  rw [same]
  refine ⟨?_, checked⟩
  unfold File.onlyKernel at only
  obtain ⟨names, found, only⟩ := Result.bind_ok only
  split at only
  · exact ⟨_, found, only⟩
  · cases only

theorem isOk_of_eq {α : Type} {result : Result α} {value : α} (same : result = .ok value) :
    result.isOk = true := by rw [same]; rfl

theorem captured_loads_expected : CapturedLoadsExpected :=
  ⟨isOk_of_eq Captures.attnFwd950_loaded, isOk_of_eq Captures.bwdPreprocess950_loaded,
    isOk_of_eq Captures.bwdNoncausal950_loaded, isOk_of_eq Captures.attnFwd942_loaded,
    isOk_of_eq Captures.bwdPreprocess942_loaded, isOk_of_eq Captures.bwdNoncausal942_loaded⟩

set_option maxRecDepth 100000 in
theorem wrong_loads_expected : WrongLoadsExpected := by
  unfold WrongLoadsExpected; decide +kernel

end AMDGPU.Frontend
