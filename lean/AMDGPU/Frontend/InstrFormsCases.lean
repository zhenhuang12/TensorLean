import AMDGPU.Frontend.InstrFormsSpec

/-! The decoder gives the instructions that the disassembly names. -/

namespace AMDGPU.Frontend

set_option maxRecDepth 100000

theorem forms_expected : FormsExpected := by
  unfold FormsExpected; decide +kernel

-- Every bit of every encoding is decoded once, one kernel check for each part of the lists.
set_option maxHeartbeats 4000000 in
theorem changed_bit_expected : ChangedBitExpected := by
  unfold ChangedBitExpected
  simp only [InstrForms.captured, InstrForms.assembled, List.cons_append, List.nil_append,
    List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> decide +kernel

theorem export_count_expected : ExportCountExpected := by
  unfold ExportCountExpected; decide +kernel

theorem only_gfx950_expected : OnlyGfx950Expected := by
  unfold OnlyGfx950Expected Rejected; decide +kernel

theorem unsupported_forms_expected : UnsupportedFormsExpected := by
  unfold UnsupportedFormsExpected Rejected; decide +kernel

end AMDGPU.Frontend
