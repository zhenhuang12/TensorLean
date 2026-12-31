import AMDGPU.Lowering.Shared.AttributeSpec

namespace AMDGPU.Shared

open Spec

theorem endsWith_slash (text : String) :
    text.endsWith "/" = true ↔ ∃ parent, text.toList = parent ++ ['/'] := by
  rw [← String.endsWith_toSlice, String.Slice.endsWith_string_iff]
  simp [List.IsSuffix, eq_comm]

theorem compiled_from_expected : CompiledFromExpected := by
  intro name marked file
  refine ⟨fun _ => rfl, rfl, ?_⟩
  simp only [SrcKernel.compiledFrom, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    endsWith_slash, String.startsWith_string_iff]

theorem src_kernel_text_expected : SrcKernelTextExpected := fun _ _ => ⟨rfl, rfl⟩

theorem kernel_attribute_expected : KernelAttributeExpected := by
  unfold KernelAttributeExpected
  decide +kernel

end AMDGPU.Shared
