import AMDGPU.Frontend.ContainerSpec
import AMDGPU.Frontend.Stages

/-!
The containers of real files are read as expected. Names of 376 characters make the two files with two kernels
slow to check, so each container is read once, in stages, and the statements use the result.
-/

namespace AMDGPU.Frontend

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

def container942 : Container := loaded_container% "Captures/7f3ed231.hsaco"

def container950 : Container := loaded_container% "Captures/86146a9d.hsaco"

theorem container942_read : Captures.convertQGrad942.container = .ok container942 :=
  container_of_stages (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem container950_read : Captures.convertQGrad950.container = .ok container950 :=
  container_of_stages (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem target942_read : Captures.convertQGrad942.target = .ok ⟨.gfx942, none, none⟩ := by decide +kernel

theorem target950_read : Captures.convertQGrad950.target = .ok ⟨.gfx950, none, none⟩ := by decide +kernel

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem two_kernel_containers_expected : TwoKernelContainersExpected := by
  decide_each [TwoKernelContainersExpected, twoKernels, container942_read, container950_read]

theorem two_kernel_metadata_expected : TwoKernelMetadataExpected := by
  decide_each [TwoKernelMetadataExpected, twoKernels]

theorem two_kernel_reads_expected : TwoKernelReadsExpected := by
  decide_each [TwoKernelReadsExpected, twoKernels, kernel_of_container target942_read container942_read,
    kernel_of_container target950_read container950_read]

theorem wrong_pairs_expected : WrongPairsExpected := by
  unfold WrongPairsExpected; decide +kernel

end AMDGPU.Frontend
