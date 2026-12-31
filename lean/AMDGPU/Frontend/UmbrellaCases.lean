import AMDGPU.Frontend.UmbrellaSpec

namespace AMDGPU.Frontend

theorem frontend_umbrella_expected : FrontendUmbrellaExpected := by
  unfold FrontendUmbrellaExpected; decide +kernel

theorem semantics_umbrella_expected : SemanticsUmbrellaExpected := by
  unfold SemanticsUmbrellaExpected; decide +kernel

theorem proof_core_umbrella_expected : ProofCoreUmbrellaExpected := by
  unfold ProofCoreUmbrellaExpected; decide +kernel

theorem umbrellas_neutral : UmbrellasNeutral := by
  unfold UmbrellasNeutral; decide +kernel

end AMDGPU.Frontend
