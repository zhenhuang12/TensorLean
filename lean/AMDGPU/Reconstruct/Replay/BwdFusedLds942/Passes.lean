import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Data

/-! Kernel checks for up to two passes of each loop. -/

namespace AMDGPU.Timeline.BwdFused942

theorem brief_checked : brief = true := by kernel_rfl
theorem passes_0_0 : passes 0 0 = true := by kernel_rfl
theorem passes_0_1 : passes 0 1 = true := by kernel_rfl
theorem passes_0_2 : passes 0 2 = true := by kernel_rfl
theorem passes_1_0 : passes 1 0 = true := by kernel_rfl
theorem passes_1_1 : passes 1 1 = true := by kernel_rfl
theorem passes_1_2 : passes 1 2 = true := by kernel_rfl
theorem passes_2_0 : passes 2 0 = true := by kernel_rfl
theorem passes_2_1 : passes 2 1 = true := by kernel_rfl
theorem passes_2_2 : passes 2 2 = true := by kernel_rfl

end AMDGPU.Timeline.BwdFused942
