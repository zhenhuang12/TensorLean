import AMDGPU.Frontend.InstrFormsSpec

/-! The decoder gives the instructions that the disassembly names. -/

namespace AMDGPU.Frontend

set_option maxRecDepth 100000

theorem forms_expected : FormsExpected := by
  unfold FormsExpected; decide +kernel

theorem changed_bit_expected : ChangedBitExpected := by
  unfold ChangedBitExpected; decide +kernel

theorem only_gfx950_expected : OnlyGfx950Expected := by
  unfold OnlyGfx950Expected Rejected; decide +kernel

theorem unsupported_forms_expected : UnsupportedFormsExpected := by
  unfold UnsupportedFormsExpected Rejected; decide +kernel

end AMDGPU.Frontend
