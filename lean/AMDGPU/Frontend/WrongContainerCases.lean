import AMDGPU.Frontend.ContainerSpec
import AMDGPU.Frontend.Stages

/-! Containers with a wrong section, segment, dynamic entry, symbol or variable are rejected. -/

namespace AMDGPU.Frontend

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem wrong_sections_expected : WrongSectionsExpected := by
  decide_each [WrongSectionsExpected, oneKernels]

theorem unsupported_sections_expected : UnsupportedSectionsExpected := by
  decide_each [UnsupportedSectionsExpected, oneKernels]

theorem wrong_segments_expected : WrongSegmentsExpected := by
  decide_each [WrongSegmentsExpected, oneKernels]

theorem wrong_dynamic_expected : WrongDynamicExpected := by
  decide_each [WrongDynamicExpected, oneKernels]

theorem wrong_symbols_expected : WrongSymbolsExpected := by
  decide_each [WrongSymbolsExpected, oneKernels]

theorem wrong_static_expected : WrongStaticExpected := by
  decide_each [WrongStaticExpected, oneKernels]

theorem wrong_globals_expected : WrongGlobalsExpected := by
  decide_each [WrongGlobalsExpected, twoKernels]

end AMDGPU.Frontend
