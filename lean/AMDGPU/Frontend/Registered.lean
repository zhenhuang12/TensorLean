import AMDGPU.Frontend.AssertedSourceCases
import AMDGPU.Frontend.ContainerCases
import AMDGPU.Frontend.DescriptorCases
import AMDGPU.Frontend.EnvCases
import AMDGPU.Frontend.EnvMessagesCases
import AMDGPU.Frontend.LexCases
import AMDGPU.Frontend.LexFormsCases
import AMDGPU.Frontend.LineInfoCases
import AMDGPU.Frontend.LineProgramCases
import AMDGPU.Frontend.WrongContainerCases

/-!
One theorem for each statement of a registered `Frontend` module. Several modules share a
statement, and the sign-off counts a theorem for one row only, so each row states its own.
-/

namespace AMDGPU.Registered

namespace Lex
theorem field_expected : Frontend.FieldExpected := Frontend.field_expected
theorem read_expected : Frontend.ReadExpected := Frontend.read_expected
theorem lists_expected : Frontend.ListsExpected := Frontend.lists_expected
theorem slice_expected : Frontend.SliceExpected := Frontend.slice_expected
theorem patch_expected : Frontend.PatchExpected := Frontend.patch_expected
theorem captured_files_expected : Frontend.CapturedFilesExpected := Frontend.captured_files_expected
theorem wrong_files_expected : Frontend.WrongFilesExpected := Frontend.wrong_files_expected
theorem header_expected : Frontend.HeaderExpected := Frontend.header_expected
theorem section_check_expected : Frontend.SectionCheckExpected := Frontend.section_check_expected
theorem section_forms_expected : Frontend.SectionFormsExpected := Frontend.section_forms_expected
theorem segment_forms_expected : Frontend.SegmentFormsExpected := Frontend.segment_forms_expected
theorem line_program_expected : Frontend.LineProgramExpected := Frontend.line_program_expected
theorem line_table_expected : Frontend.LineTableExpected := Frontend.line_table_expected
theorem attribute_forms_expected : Frontend.AttributeFormsExpected := Frontend.attribute_forms_expected
theorem unit_expected : Frontend.UnitExpected := Frontend.unit_expected
theorem ranges_expected : Frontend.RangesExpected := Frontend.ranges_expected
theorem location_expected : Frontend.LocationExpected := Frontend.location_expected
theorem sites_expected : Frontend.SitesExpected := Frontend.sites_expected
theorem words_at_line_expected : Frontend.WordsAtLineExpected := Frontend.words_at_line_expected
theorem captured_lines_expected : Frontend.CapturedLinesExpected := Frontend.captured_lines_expected
theorem captured_calls_expected : Frontend.CapturedCallsExpected := Frontend.captured_calls_expected
theorem wrong_lines_expected : Frontend.WrongLinesExpected := Frontend.wrong_lines_expected
theorem wrong_sections_expected : Frontend.WrongSectionsExpected := Frontend.wrong_sections_expected
theorem unsupported_sections_expected : Frontend.UnsupportedSectionsExpected :=
  Frontend.unsupported_sections_expected
theorem wrong_segments_expected : Frontend.WrongSegmentsExpected := Frontend.wrong_segments_expected
theorem wrong_dynamic_expected : Frontend.WrongDynamicExpected := Frontend.wrong_dynamic_expected
theorem wrong_symbols_expected : Frontend.WrongSymbolsExpected := Frontend.wrong_symbols_expected
theorem wrong_static_expected : Frontend.WrongStaticExpected := Frontend.wrong_static_expected
end Lex

namespace Env
theorem symbol_expected : Frontend.SymbolExpected := Frontend.symbol_expected
theorem symbol_messages_expected : Frontend.SymbolMessagesExpected := Frontend.symbol_messages_expected
theorem targets_expected : Frontend.TargetsExpected := Frontend.targets_expected
theorem target_messages_expected : Frontend.TargetMessagesExpected := Frontend.target_messages_expected
theorem entry_messages_expected : Frontend.EntryMessagesExpected := Frontend.entry_messages_expected
theorem register_messages_expected : Frontend.RegisterMessagesExpected := Frontend.register_messages_expected
theorem named_reads_expected : Frontend.NamedReadsExpected := Frontend.named_reads_expected
theorem named_writes_expected : Frontend.NamedWritesExpected := Frontend.named_writes_expected
theorem named_memory_expected : Frontend.NamedMemoryExpected := Frontend.named_memory_expected
theorem argument_expected : Frontend.ArgumentExpected := Frontend.argument_expected
theorem argument_messages_expected : Frontend.ArgumentMessagesExpected := Frontend.argument_messages_expected
theorem captured_branches_expected : Frontend.CapturedBranchesExpected := Frontend.captured_branches_expected
theorem wrong_branches_expected : Frontend.WrongBranchesExpected := Frontend.wrong_branches_expected
theorem wrong_arguments_expected : Frontend.WrongArgumentsExpected := Frontend.wrong_arguments_expected
theorem registers_expected : Frontend.RegistersExpected := Frontend.registers_expected
theorem special_registers_expected : Frontend.SpecialRegistersExpected := Frontend.special_registers_expected
theorem wrong_registers_expected : Frontend.WrongRegistersExpected := Frontend.wrong_registers_expected
theorem two_kernel_containers_expected : Frontend.TwoKernelContainersExpected :=
  Frontend.two_kernel_containers_expected
theorem wrong_pairs_expected : Frontend.WrongPairsExpected := Frontend.wrong_pairs_expected
end Env

namespace AssertedPtx
theorem recover_expected : Frontend.RecoverExpected := Frontend.recover_expected
theorem marks_expected : Frontend.MarksExpected := Frontend.marks_expected
theorem recover_complete_expected : Frontend.RecoverCompleteExpected := Frontend.recover_complete_expected
theorem plain_expected : Frontend.PlainExpected := Frontend.plain_expected
theorem source_line_expected : Frontend.SourceLineExpected := Frontend.source_line_expected
theorem example_lines_expected : Frontend.ExampleLinesExpected := Frontend.example_lines_expected
theorem wrong_recovers_expected : Frontend.WrongRecoversExpected := Frontend.wrong_recovers_expected
theorem wrong_copies_expected : Frontend.WrongCopiesExpected := Frontend.wrong_copies_expected
end AssertedPtx

end AMDGPU.Registered
