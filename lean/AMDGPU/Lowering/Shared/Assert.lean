import AMDGPU.Lowering.Shared.AssertSpec

namespace AMDGPU.Shared

open Spec

theorem assert_values_opaque : AssertValuesOpaque := by
  unfold AssertValuesOpaque
  decide +kernel

theorem assert_value_types_expected : AssertValueTypesExpected := by
  repeat' constructor

theorem source_names_expected : SourceNamesExpected := fun _ => ⟨rfl, rfl⟩

theorem assert_defaults_expected : AssertDefaultsExpected := by
  intro file line claim
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem before_defaults_expected : BeforeDefaultsExpected := fun _ _ _ => ⟨rfl, rfl, rfl⟩

theorem assert_choices_expected : AssertChoicesExpected := by
  refine ⟨rfl, rfl, ?_, ?_, rfl⟩ <;> decide

theorem cover_types_expected : CoverTypesExpected :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cover_defaults_expected : CoverDefaultsExpected := by
  intro file line domain
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cover_writer_set_expected : CoverWriterSetExpected :=
  ⟨fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem buffer_assert_defaults_expected : BufferAssertDefaultsExpected := by
  intro file buffer line base elements coords domain claim
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem asserts_over_spec_expected : AssertsOverSpecExpected := fun _ _ _ _ => ⟨rfl, rfl, rfl⟩

end AMDGPU.Shared
