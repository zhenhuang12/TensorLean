import AMDGPU.Frontend.KernelSpec
import AMDGPU.Frontend.KernelUniqueCases

/-! The kernels of the captures are read as expected, and wrong files are rejected. -/

namespace AMDGPU.Frontend

theorem captured_kernels_expected : CapturedKernelsExpected := by
  unfold CapturedKernelsExpected; decide +kernel

set_option maxHeartbeats 4000000 in
theorem wrong_kernels_expected : WrongKernelsExpected := by
  unfold WrongKernelsExpected; decide +kernel

set_option maxHeartbeats 4000000 in
theorem wrong_names_expected : WrongNamesExpected := by
  unfold WrongNamesExpected; decide +kernel

theorem wrong_readers_expected : WrongReadersExpected := by
  have changed : ((Captures.bwdPreprocess950.kernel "_bwd_preprocess").map fun k =>
      wrongKernels.all fun change => decide (change k ≠ k)) = .ok true := by decide +kernel
  intro change member meets
  cases read : Captures.bwdPreprocess950.kernel "_bwd_preprocess" with
  | error => rw [read] at changed; cases changed
  | ok k =>
    rw [read] at changed
    have differs := List.all_eq_true.1 (Except.ok.inj changed) change member
    exact of_decide_eq_true differs (readers_agree_expected _ meets _ _ _ _ read (by rw [read]; rfl))

theorem kernel_names_expected : KernelNamesExpected := by
  unfold KernelNamesExpected; decide +kernel

end AMDGPU.Frontend
