import AMDGPU.Frontend.KernelSpec

/-! The kernels of the captures are read as expected, and wrong files are rejected. `kernel_expected`,
about every file, is not used here. -/

namespace AMDGPU.Frontend

theorem captured_kernels_expected : CapturedKernelsExpected := by
  unfold CapturedKernelsExpected; decide +kernel

set_option maxHeartbeats 4000000 in
theorem wrong_kernels_expected : WrongKernelsExpected := by
  unfold WrongKernelsExpected; decide +kernel

set_option maxHeartbeats 4000000 in
theorem wrong_names_expected : WrongNamesExpected := by
  unfold WrongNamesExpected; decide +kernel

theorem wrong_descriptors_expected : WrongDescriptorsExpected := by
  unfold WrongDescriptorsExpected; decide +kernel

theorem wrong_metadata_expected : WrongMetadataExpected := by
  unfold WrongMetadataExpected; decide +kernel

theorem kernel_names_expected : KernelNamesExpected := by
  unfold KernelNamesExpected; decide +kernel

end AMDGPU.Frontend
