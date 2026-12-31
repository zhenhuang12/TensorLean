import AMDGPU.Frontend.ContainerSpec

/-!
The containers of real files are read as expected, and wrong ones are rejected. Names of 376 characters make
the two files with two kernels slow to check, so each statement reads them at most once.
-/

namespace AMDGPU.Frontend

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem two_kernel_containers_expected : TwoKernelContainersExpected := by
  unfold TwoKernelContainersExpected; decide +kernel

theorem two_kernel_metadata_expected : TwoKernelMetadataExpected := by
  unfold TwoKernelMetadataExpected; decide +kernel

theorem two_kernel_reads_expected : TwoKernelReadsExpected := by
  unfold TwoKernelReadsExpected; decide +kernel

theorem wrong_sections_expected : WrongSectionsExpected := by
  unfold WrongSectionsExpected; decide +kernel

theorem unsupported_sections_expected : UnsupportedSectionsExpected := by
  unfold UnsupportedSectionsExpected; decide +kernel

theorem wrong_segments_expected : WrongSegmentsExpected := by
  unfold WrongSegmentsExpected; decide +kernel

theorem wrong_dynamic_expected : WrongDynamicExpected := by
  unfold WrongDynamicExpected; decide +kernel

theorem wrong_symbols_expected : WrongSymbolsExpected := by
  unfold WrongSymbolsExpected; decide +kernel

theorem wrong_static_expected : WrongStaticExpected := by
  unfold WrongStaticExpected; decide +kernel

theorem wrong_variables_expected : WrongVariablesExpected := by
  unfold WrongVariablesExpected; decide +kernel

theorem wrong_pairs_expected : WrongPairsExpected := by
  unfold WrongPairsExpected; decide +kernel

end AMDGPU.Frontend
