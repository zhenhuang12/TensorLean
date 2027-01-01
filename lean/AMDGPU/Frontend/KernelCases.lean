import AMDGPU.Frontend.KernelSpec
import AMDGPU.Frontend.Stages

/-! The kernels of the captures are read as expected, and wrong files are rejected. `kernel_expected`,
about every file, is not used here. -/

namespace AMDGPU.Frontend

set_option Elab.async false
set_option maxHeartbeats 8000000

theorem captured_kernels_expected : CapturedKernelsExpected := by
  unfold CapturedKernelsExpected; decide_parts

theorem wrong_kernels_expected : WrongKernelsExpected := by
  decide_each [WrongKernelsExpected, capturedPlaces]

theorem kernel_names_expected : KernelNamesExpected := by
  unfold KernelNamesExpected; decide +kernel

theorem wrong_names_expected : WrongNamesExpected := by
  have names := kernel_names_expected
  simp only [KernelNamesExpected, capturedPlaces, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at names
  obtain ⟨first, second, third, fourth, fifth, sixth⟩ := names
  unfold WrongNamesExpected
  decide_each [capturedPlaces, first, second, third, fourth, fifth, sixth, Except.toOption,
    Option.getD_some]

theorem wrong_descriptors_expected : WrongDescriptorsExpected := by
  unfold WrongDescriptorsExpected
  refine ⟨?_, by decide +kernel⟩
  decide_each [preprocessPlaces]

theorem wrong_metadata_expected : WrongMetadataExpected := by
  unfold WrongMetadataExpected; decide +kernel

theorem unspecified_kernarg_expected : UnspecifiedKernargExpected := by
  unfold UnspecifiedKernargExpected; decide_parts

set_option maxRecDepth 100000 in
theorem subarch_target_expected : SubarchTargetExpected := by
  unfold SubarchTargetExpected; decide_parts

end AMDGPU.Frontend
