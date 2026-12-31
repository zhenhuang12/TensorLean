import AMDGPU.Reconstruct.Numerics.TargetFormatsSpec
import AMDGPU.Semantics.FloatCode

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics FloatCode

theorem targets_differ_expected : TargetsDifferExpected := by
  unfold TargetsDifferExpected
  decide +kernel

theorem bf8_non_finite_expected : Bf8NonFiniteExpected :=
  FloatCode.non_finite_codes_expected.2.2.2.2.2

/-! The format codes, proved in `FloatCode`. This module is the certificate of the whole row. -/

theorem register_formats_checked : FloatCode.RegisterFormatsExpected := FloatCode.register_formats_expected
theorem round_trip_checked : FloatCode.RoundTripExpected := FloatCode.round_trip_expected
theorem rounded_has_code_checked : FloatCode.RoundedHasCodeExpected := FloatCode.rounded_has_code_expected
theorem non_finite_codes_checked : FloatCode.NonFiniteCodesExpected := FloatCode.non_finite_codes_expected

end AMDGPU.Reconstruct.Numerics
