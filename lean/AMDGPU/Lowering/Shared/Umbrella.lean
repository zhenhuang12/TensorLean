import AMDGPU.Lowering.Shared.UmbrellaSpec

namespace AMDGPU.Shared

theorem umbrella_expected : UmbrellaExpected := by
  unfold UmbrellaExpected
  decide +kernel

theorem umbrella_neutral : UmbrellaNeutral := by
  unfold UmbrellaNeutral
  decide +kernel

end AMDGPU.Shared
