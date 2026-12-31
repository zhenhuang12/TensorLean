import AMDGPU.Reconstruct.Numerics.TargetFormatsSpec
import AMDGPU.Semantics.FloatCode

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics FloatCode

theorem targets_differ_expected : TargetsDifferExpected := by
  unfold TargetsDifferExpected
  decide +kernel

theorem bf8_non_finite_expected : Bf8NonFiniteExpected :=
  FloatCode.non_finite_codes_expected.2.2.2.2.2

end AMDGPU.Reconstruct.Numerics
