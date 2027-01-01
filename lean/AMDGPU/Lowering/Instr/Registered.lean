import AMDGPU.Lowering.Instr.Access
import AMDGPU.Lowering.Instr.AnnouncedRun
import AMDGPU.Lowering.Instr.AsyncCopy
import AMDGPU.Lowering.Instr.BarRow
import AMDGPU.Lowering.Instr.BitRows
import AMDGPU.Lowering.Instr.Bulk
import AMDGPU.Lowering.Instr.ByteFloat
import AMDGPU.Lowering.Instr.ClusterRows
import AMDGPU.Lowering.Instr.ControlRows
import AMDGPU.Lowering.Instr.ConversionRows
import AMDGPU.Lowering.Instr.ConvertCell
import AMDGPU.Lowering.Instr.ConvertFloat
import AMDGPU.Lowering.Instr.ConvertOnce
import AMDGPU.Lowering.Instr.ConvertSat
import AMDGPU.Lowering.Instr.Copy
import AMDGPU.Lowering.Instr.CopyGroups
import AMDGPU.Lowering.Instr.CountRun
import AMDGPU.Lowering.Instr.CrossGroup
import AMDGPU.Lowering.Instr.Diverge
import AMDGPU.Lowering.Instr.Divide
import AMDGPU.Lowering.Instr.DoubleIntegers
import AMDGPU.Lowering.Instr.DoubleOrder
import AMDGPU.Lowering.Instr.DoubleRows
import AMDGPU.Lowering.Instr.ElementArithmetic
import AMDGPU.Lowering.Instr.ElementRows
import AMDGPU.Lowering.Instr.ExactDivideRow
import AMDGPU.Lowering.Instr.ExactValue
import AMDGPU.Lowering.Instr.FieldRows
import AMDGPU.Lowering.Instr.FloatRows
import AMDGPU.Lowering.Instr.GroupProduct
import AMDGPU.Lowering.Instr.GroupValue
import AMDGPU.Lowering.Instr.Groups
import AMDGPU.Lowering.Instr.GuardLoop
import AMDGPU.Lowering.Instr.Half
import AMDGPU.Lowering.Instr.HalfOrder
import AMDGPU.Lowering.Instr.Ideal
import AMDGPU.Lowering.Instr.LaunchRows
import AMDGPU.Lowering.Instr.Layout
import AMDGPU.Lowering.Instr.MagnitudeRows
import AMDGPU.Lowering.Instr.MatrixOrder
import AMDGPU.Lowering.Instr.MatrixRows
import AMDGPU.Lowering.Instr.Max3Rows
import AMDGPU.Lowering.Instr.Memory
import AMDGPU.Lowering.Instr.MemoryRows
import AMDGPU.Lowering.Instr.Move
import AMDGPU.Lowering.Instr.NamedBarrier
import AMDGPU.Lowering.Instr.Narrow
import AMDGPU.Lowering.Instr.OcpBytes
import AMDGPU.Lowering.Instr.OnceRows
import AMDGPU.Lowering.Instr.PairRows
import AMDGPU.Lowering.Instr.PredicateRows
import AMDGPU.Lowering.Instr.ProductRows
import AMDGPU.Lowering.Instr.Quad
import AMDGPU.Lowering.Instr.QuadBitRows
import AMDGPU.Lowering.Instr.QuadFloat
import AMDGPU.Lowering.Instr.QuadHigh
import AMDGPU.Lowering.Instr.QuadInteger
import AMDGPU.Lowering.Instr.ReduceFloatRows
import AMDGPU.Lowering.Instr.RegisteredSpec
import AMDGPU.Lowering.Instr.ReturnRow
import AMDGPU.Lowering.Instr.RoundOnce
import AMDGPU.Lowering.Instr.ScanRows
import AMDGPU.Lowering.Instr.SharedPoll
import AMDGPU.Lowering.Instr.ShiftRows
import AMDGPU.Lowering.Instr.ShuffleRows
import AMDGPU.Lowering.Instr.SiteRows
import AMDGPU.Lowering.Instr.Sites
import AMDGPU.Lowering.Instr.SpacedMemory
import AMDGPU.Lowering.Instr.Sync
import AMDGPU.Lowering.Instr.SyncRow
import AMDGPU.Lowering.Instr.UnaryRows
import AMDGPU.Lowering.Instr.VoteRows
import AMDGPU.Lowering.Instr.Walk
import AMDGPU.Lowering.Instr.WarpBarrier
import AMDGPU.Lowering.Instr.WarpProduct
import AMDGPU.Lowering.Instr.WarpProductHalf
import AMDGPU.Reconstruct.BarrierMemory
import AMDGPU.Reconstruct.CountRunEnds
import AMDGPU.Reconstruct.NoincArriveEnds
import AMDGPU.Reconstruct.NumberedRunEnds

/-!
One theorem for each statement of a registered PTX instruction. Several instructions share a statement, and
the sign-off counts a theorem for one row only, so each row states its own.
-/

namespace AMDGPU.Lowering.Rows

namespace CvtaToGlobal
theorem mov_expected : MovExpected := Rows.mov_expected
end CvtaToGlobal

namespace CvtaParam
theorem mov_expected : MovExpected := Rows.mov_expected
end CvtaParam

namespace CvtaToShared
theorem cvta_to_shared_expected : CvtaToSharedExpected := Rows.cvta_to_shared_expected
end CvtaToShared

namespace Mov
theorem mov_expected : MovExpected := Rows.mov_expected
theorem predicate_expected : PredicateExpected := Rows.predicate_expected
theorem predicate_constant_expected : PredicateConstantExpected := Rows.predicate_constant_expected
end Mov

namespace Pack
theorem pack_expected : PackExpected := Rows.pack_expected
theorem mov_expected : MovExpected := Rows.mov_expected
end Pack

namespace Unpack
theorem unpack_expected : UnpackExpected := Rows.unpack_expected
theorem mov_expected : MovExpected := Rows.mov_expected
end Unpack

namespace Lop3
theorem table_expected : TableExpected := Rows.table_expected
end Lop3

namespace Prmt
theorem permute_bytes_expected : PermuteBytesExpected := Rows.permute_bytes_expected
end Prmt

namespace Addx2
theorem half_sums_expected : HalfSumsExpected := Rows.half_sums_expected
end Addx2

namespace Shf
theorem funnel_shift_expected : FunnelShiftExpected := Rows.funnel_shift_expected
end Shf

namespace Pbin
theorem predicate_expected : PredicateExpected := Rows.predicate_expected
end Pbin

namespace Pnot
theorem predicate_expected : PredicateExpected := Rows.predicate_expected
end Pnot

namespace Ld
theorem locate_expected : LocateExpected := Rows.locate_expected
theorem load_words_everywhere_expected : LoadWordsEverywhereExpected := fun _ _ _ => Rows.load_words_expected
theorem load_narrow_everywhere_expected : LoadNarrowEverywhereExpected := fun _ _ _ => Rows.load_narrow_expected
theorem load_param_everywhere_expected : LoadParamEverywhereExpected := fun _ _ _ => Rows.load_param_expected
theorem load_converted_everywhere_expected : LoadConvertedEverywhereExpected :=
  fun _ _ _ => Rows.load_converted_expected
theorem load_narrow_converted_everywhere_expected : LoadNarrowConvertedEverywhereExpected :=
  fun _ _ _ => Rows.load_narrow_converted_expected
theorem convert_integer_expected : ConvertIntegerExpected := Rows.convert_integer_expected
theorem load_words_handed_expected : LoadWordsHandedExpected := Rows.load_words_handed_expected
theorem load_narrow_handed_expected : LoadNarrowHandedExpected := Rows.load_narrow_handed_expected
theorem acquire_code_expected : AcquireCodeExpected := Rows.acquire_code_expected
theorem sample_shared_expected : Machine.SampleSharedExpected := Machine.sample_shared_expected
end Ld

namespace Ldv
theorem load_words_everywhere_expected : LoadWordsEverywhereExpected := fun _ _ _ => Rows.load_words_expected
theorem load_converted_everywhere_expected : LoadConvertedEverywhereExpected :=
  fun _ _ _ => Rows.load_converted_expected
theorem load_narrow_converted_everywhere_expected : LoadNarrowConvertedEverywhereExpected :=
  fun _ _ _ => Rows.load_narrow_converted_expected
theorem split_elements_expected : SplitElementsExpected := Rows.split_elements_expected
theorem load_words_handed_expected : LoadWordsHandedExpected := Rows.load_words_handed_expected
theorem load_narrow_handed_expected : LoadNarrowHandedExpected := Rows.load_narrow_handed_expected
theorem acquire_code_expected : AcquireCodeExpected := Rows.acquire_code_expected
end Ldv

namespace St
theorem locate_expected : LocateExpected := Rows.locate_expected
theorem store_words_everywhere_expected : StoreWordsEverywhereExpected := fun _ _ _ => Rows.store_words_expected
theorem store_narrow_everywhere_expected : StoreNarrowEverywhereExpected := fun _ _ _ => Rows.store_narrow_expected
theorem store_converted_everywhere_expected : StoreConvertedEverywhereExpected :=
  fun _ _ _ => Rows.store_converted_expected
theorem store_words_for_all_expected : StoreWordsForAllExpected := Rows.store_words_for_all_expected
theorem store_narrow_for_all_expected : StoreNarrowForAllExpected := Rows.store_narrow_for_all_expected
theorem release_code_expected : ReleaseCodeExpected := Rows.release_code_expected
theorem one_group_expected : Machine.OneGroupExpected := Machine.one_group_expected
theorem sample_shared_expected : Machine.SampleSharedExpected := Machine.sample_shared_expected
end St

namespace Stv
theorem join_elements_expected : JoinElementsExpected := Rows.join_elements_expected
theorem store_converted_everywhere_expected : StoreConvertedEverywhereExpected :=
  fun _ _ _ => Rows.store_converted_expected
theorem store_words_everywhere_expected : StoreWordsEverywhereExpected := fun _ _ _ => Rows.store_words_expected
theorem store_words_for_all_expected : StoreWordsForAllExpected := Rows.store_words_for_all_expected
theorem store_narrow_for_all_expected : StoreNarrowForAllExpected := Rows.store_narrow_for_all_expected
theorem release_code_expected : ReleaseCodeExpected := Rows.release_code_expected
end Stv

namespace StBulk
theorem store_bulk_expected : StoreBulkExpected := Rows.store_bulk_expected
end StBulk

namespace CvtaShared
theorem cvta_shared_expected : CvtaSharedExpected := Rows.cvta_shared_expected
end CvtaShared

namespace Selp
theorem select_expected : SelectExpected := Rows.select_expected
theorem selp_expected : SelpExpected := Rows.selp_expected
theorem selp_wide_expected : SelpWideExpected := Rows.selp_wide_expected
theorem quad_select_expected : QuadSelectExpected := Rows.quad_select_expected
end Selp

namespace Brev
theorem brev_expected : BrevExpected := Rows.brev_expected
theorem brev_wide_expected : BrevWideExpected := Rows.brev_wide_expected
theorem quad_reverse_expected : QuadReverseExpected := Rows.quad_reverse_expected
end Brev

namespace Iun
theorem unary_expected : UnaryExpected := Rows.unary_expected
theorem narrow_code_expected : NarrowCodeExpected := Rows.narrow_code_expected
theorem narrow_value_expected : NarrowValueExpected := Rows.narrow_value_expected
theorem quad_unary_expected : QuadUnaryExpected := Rows.quad_unary_expected
end Iun

namespace Shl
theorem shift_left_expected : ShiftLeftExpected := Rows.shift_left_expected
theorem narrow_code_expected : NarrowCodeExpected := Rows.narrow_code_expected
theorem narrow_value_expected : NarrowValueExpected := Rows.narrow_value_expected
theorem quad_shift_expected : QuadShiftExpected := Rows.quad_shift_expected
end Shl

namespace Shr
theorem shift_right_expected : ShiftRightExpected := Rows.shift_right_expected
theorem narrow_code_expected : NarrowCodeExpected := Rows.narrow_code_expected
theorem narrow_value_expected : NarrowValueExpected := Rows.narrow_value_expected
theorem quad_shift_expected : QuadShiftExpected := Rows.quad_shift_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end Shr

namespace Bfe
theorem field_extract_expected : FieldExtractExpected := Rows.field_extract_expected
theorem narrow_code_expected : NarrowCodeExpected := Rows.narrow_code_expected
theorem narrow_value_expected : NarrowValueExpected := Rows.narrow_value_expected
theorem quad_field_expected : QuadFieldExpected := Rows.quad_field_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end Bfe

namespace Bfi
theorem field_insert_expected : FieldInsertExpected := Rows.field_insert_expected
theorem quad_field_expected : QuadFieldExpected := Rows.quad_field_expected
end Bfi

namespace Popc
theorem population_expected : PopulationExpected := Rows.population_expected
theorem narrow_code_expected : NarrowCodeExpected := Rows.narrow_code_expected
theorem narrow_value_expected : NarrowValueExpected := Rows.narrow_value_expected
theorem quad_count_expected : QuadCountExpected := Rows.quad_count_expected
end Popc

namespace Clz
theorem count_zeros_expected : CountZerosExpected := Rows.count_zeros_expected
theorem quad_count_expected : QuadCountExpected := Rows.quad_count_expected
end Clz

namespace Bfind
theorem find_bit_expected : FindBitExpected := Rows.find_bit_expected
theorem quad_count_expected : QuadCountExpected := Rows.quad_count_expected
end Bfind

namespace MulWide
theorem mul_wide_expected : MulWideExpected := Rows.mul_wide_expected
theorem narrow_code_expected : NarrowCodeExpected := Rows.narrow_code_expected
theorem narrow_product_expected : NarrowProductExpected := Rows.narrow_product_expected
theorem quad_sign_free_expected : QuadSignFreeExpected := Rows.quad_sign_free_expected
end MulWide

namespace MadLo
theorem mad_low_expected : MadLowExpected := Rows.mad_low_expected
theorem narrow_code_expected : NarrowCodeExpected := Rows.narrow_code_expected
theorem narrow_value_expected : NarrowValueExpected := Rows.narrow_value_expected
theorem quad_mad_expected : QuadMadExpected := Rows.quad_mad_expected
end MadLo

namespace MadWide
theorem mad_wide_expected : MadWideExpected := Rows.mad_wide_expected
theorem narrow_code_expected : NarrowCodeExpected := Rows.narrow_code_expected
theorem narrow_product_expected : NarrowProductExpected := Rows.narrow_product_expected
theorem quad_mad_expected : QuadMadExpected := Rows.quad_mad_expected
end MadWide

namespace Addc
theorem add_carry_expected : AddCarryExpected := Rows.add_carry_expected
theorem quad_carry_expected : QuadCarryExpected := Rows.quad_carry_expected
end Addc

namespace Setp
theorem set_predicate_expected : SetPredicateExpected := Rows.set_predicate_expected
theorem narrow_code_expected : NarrowCodeExpected := Rows.narrow_code_expected
theorem narrow_value_expected : NarrowValueExpected := Rows.narrow_value_expected
theorem quad_predicate_expected : QuadPredicateExpected := Rows.quad_predicate_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end Setp

namespace Fsetp
theorem float_predicate_expected : FloatPredicateExpected := Rows.float_predicate_expected
theorem compare_half_expected : CompareHalfExpected := Rows.compare_half_expected
theorem half_predicate_expected : HalfPredicateExpected := Rows.half_predicate_expected
theorem double_predicate_expected : DoublePredicateExpected := Rows.double_predicate_expected
theorem pair_predicate_expected : PairPredicateExpected := Rows.pair_predicate_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end Fsetp

namespace FfmaMix
theorem float_fma_mix_expected : FloatFmaMixExpected := Rows.float_fma_mix_expected
theorem fma_half_expected : FmaHalfExpected := Rows.fma_half_expected
theorem float_clamp_expected : FloatClampExpected := Rows.float_clamp_expected
theorem float_saturate_expected : FloatSaturateExpected := Rows.float_saturate_expected
theorem ideal_mixed_expected : IdealMixedExpected := Rows.ideal_mixed_expected
theorem rounded_held_expected : RoundedHeldExpected := Rows.rounded_held_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end FfmaMix

namespace Fmax3
theorem float_max3_expected : FloatMax3Expected := Rows.float_max3_expected
theorem double_max3_expected : DoubleMax3Expected := Rows.double_max3_expected
theorem half_max3_expected : HalfMax3Expected := Rows.half_max3_expected
theorem pair_max3_expected : PairMax3Expected := Rows.pair_max3_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end Fmax3

namespace CvtPack
theorem round_bf16_expected : RoundBf16Expected := Rows.round_bf16_expected
theorem pack_half_expected : PackHalfExpected := Rows.pack_half_expected
theorem pack_words_expected : PackWordsExpected := Rows.pack_words_expected
theorem float_pack_bf16_expected : FloatPackBf16Expected := Rows.float_pack_bf16_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end CvtPack

namespace CvtFromF8x2
theorem unpack_ocp_expected : UnpackOcpExpected := Rows.unpack_ocp_expected
theorem unpack_short_floats_expected : UnpackShortFloatsExpected := Rows.unpack_short_floats_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end CvtFromF8x2

namespace CvtToF8x2
theorem pack_ocp_expected : PackOcpExpected := Rows.pack_ocp_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end CvtToF8x2

namespace WarpSync
theorem warp_sync_everywhere_expected : WarpSyncEverywhereExpected := fun _ _ _ => Rows.warp_sync_expected
theorem group_members_expected : GroupMembersExpected := Rows.group_members_expected
theorem sites_expected : SitesExpected := Rows.sites_expected
theorem diverge_expected : DivergeExpected := Rows.diverge_expected
end WarpSync

namespace Shfl
theorem shuffle_row_expected : ShuffleRowExpected := Rows.shuffle_row_expected
theorem shuffle_groups_expected : ShuffleGroupsExpected := Rows.shuffle_groups_expected
theorem group_loop_expected : GroupLoopExpected := Rows.group_loop_expected
theorem site_shuffle_expected : SiteShuffleExpected := Rows.site_shuffle_expected
end Shfl

namespace Elect
theorem elect_row_expected : ElectRowExpected := Rows.elect_row_expected
theorem elect_groups_expected : ElectGroupsExpected := Rows.elect_groups_expected
theorem group_loop_expected : GroupLoopExpected := Rows.group_loop_expected
theorem site_elect_expected : SiteElectExpected := Rows.site_elect_expected
end Elect

namespace Vote
theorem vote_row_expected : VoteRowExpected := Rows.vote_row_expected
theorem vote_groups_expected : VoteGroupsExpected := Rows.vote_groups_expected
theorem group_loop_expected : GroupLoopExpected := Rows.group_loop_expected
theorem site_vote_expected : SiteVoteExpected := Rows.site_vote_expected
end Vote

namespace Ballot
theorem ballot_row_expected : BallotRowExpected := Rows.ballot_row_expected
theorem ballot_groups_expected : BallotGroupsExpected := Rows.ballot_groups_expected
theorem group_loop_expected : GroupLoopExpected := Rows.group_loop_expected
theorem site_ballot_expected : SiteBallotExpected := Rows.site_ballot_expected
end Ballot

namespace Redux
theorem reduce_rows_expected : ReduceRowsExpected := Rows.reduce_rows_expected
theorem reduce_float_rows_expected : ReduceFloatRowsExpected := Rows.reduce_float_rows_expected
theorem reduce_groups_expected : ReduceGroupsExpected := Rows.reduce_groups_expected
theorem group_loop_expected : GroupLoopExpected := Rows.group_loop_expected
theorem reduce_float_groups_expected : ReduceFloatGroupsExpected := Rows.reduce_float_groups_expected
theorem site_reduce_expected : SiteReduceExpected := Rows.site_reduce_expected
theorem site_reduce_float_expected : SiteReduceFloatExpected := Rows.site_reduce_float_expected
theorem redux_everywhere_expected : ReduxEverywhereExpected := fun _ _ _ => Rows.redux_expected
theorem redux_float_everywhere_expected : ReduxFloatEverywhereExpected := fun _ _ _ => Rows.redux_float_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end Redux

namespace Trap
theorem trap_expected : TrapExpected := Rows.trap_expected
theorem guarded_trap_expected : GuardedTrapExpected := Rows.guarded_trap_expected
end Trap

namespace Bra
theorem branch_expected : BranchExpected := Rows.branch_expected
theorem guarded_branch_expected : GuardedBranchExpected := Rows.guarded_branch_expected
theorem guard_lanes_expected : GuardLanesExpected := Rows.guard_lanes_expected
theorem diverge_expected : DivergeExpected := Rows.diverge_expected
theorem loop_expected : LoopExpected := Rows.loop_expected
theorem walk_reachable_everywhere_expected : WalkReachableEverywhereExpected :=
  fun _ _ _ => Rows.walk_reachable_expected
theorem guarded_loop_expected : GuardedLoopExpected := Rows.guarded_loop_expected
end Bra

namespace CpAsync
theorem copy_words_everywhere_expected : CopyWordsEverywhereExpected := fun _ _ _ => Rows.copy_words_expected
theorem fill_byte_everywhere_expected : FillByteEverywhereExpected := fun _ _ _ => Rows.fill_byte_expected
theorem async_copy_everywhere_expected : AsyncCopyEverywhereExpected := fun _ _ _ => Rows.async_copy_expected
theorem async_copy_turns_expected : AsyncCopyTurnsExpected := Rows.async_copy_turns_expected
theorem performs_leaves_expected : PerformsLeavesExpected := Rows.performs_leaves_expected
theorem store_words_for_all_expected : StoreWordsForAllExpected := Rows.store_words_for_all_expected
theorem store_narrow_for_all_expected : StoreNarrowForAllExpected := Rows.store_narrow_for_all_expected
theorem release_code_expected : ReleaseCodeExpected := Rows.release_code_expected
theorem acquire_code_expected : AcquireCodeExpected := Rows.acquire_code_expected
end CpAsync

namespace CpAsyncCommit
theorem grouped_complete_everywhere_expected : GroupedCompleteEverywhereExpected :=
  fun _ _ _ => Rows.grouped_complete_expected
theorem group_wait_everywhere_expected : GroupWaitEverywhereExpected := fun _ _ _ => Rows.group_wait_expected
end CpAsyncCommit

namespace CpAsyncWait
theorem group_wait_everywhere_expected : GroupWaitEverywhereExpected := fun _ _ _ => Rows.group_wait_expected
theorem group_wait_encoding_expected : GroupWaitEncodingExpected := Rows.group_wait_encoding_expected
theorem shared_after_wait_everywhere_expected : SharedAfterWaitEverywhereExpected :=
  fun _ _ => Rows.shared_after_wait_expected
end CpAsyncWait

namespace CpAsyncWaitAll
theorem group_wait_everywhere_expected : GroupWaitEverywhereExpected := fun _ _ _ => Rows.group_wait_expected
theorem shared_after_wait_everywhere_expected : SharedAfterWaitEverywhereExpected :=
  fun _ _ => Rows.shared_after_wait_expected
end CpAsyncWaitAll

namespace BulkCommit
theorem grouped_complete_everywhere_expected : GroupedCompleteEverywhereExpected :=
  fun _ _ _ => Rows.grouped_complete_expected
theorem group_wait_everywhere_expected : GroupWaitEverywhereExpected := fun _ _ _ => Rows.group_wait_expected
end BulkCommit

namespace BulkWait
theorem group_wait_everywhere_expected : GroupWaitEverywhereExpected := fun _ _ _ => Rows.group_wait_expected
theorem group_wait_encoding_expected : GroupWaitEncodingExpected := Rows.group_wait_encoding_expected
theorem shared_after_wait_everywhere_expected : SharedAfterWaitEverywhereExpected :=
  fun _ _ => Rows.shared_after_wait_expected
end BulkWait

namespace Ldmatrix
theorem matrix_layout_expected : MatrixLayoutExpected := Rows.matrix_layout_expected
theorem matrix_load_everywhere_expected : MatrixLoadEverywhereExpected := fun _ _ _ => Rows.matrix_load_expected
theorem shuffle_row_expected : ShuffleRowExpected := Rows.shuffle_row_expected
theorem load_matrix_row_everywhere_expected : LoadMatrixRowEverywhereExpected :=
  fun _ _ _ => Rows.load_matrix_row_expected
end Ldmatrix

namespace Stmatrix
theorem matrix_layout_expected : MatrixLayoutExpected := Rows.matrix_layout_expected
theorem shuffle_row_expected : ShuffleRowExpected := Rows.shuffle_row_expected
theorem store_matrix_row_everywhere_expected : StoreMatrixRowEverywhereExpected :=
  fun _ _ _ => Rows.store_matrix_row_expected
end Stmatrix

namespace MmaSync
theorem warp_mma_layout_expected : WarpMmaLayoutExpected := Rows.warp_mma_layout_expected
theorem warp_mma_result_expected : WarpMmaResultExpected := Rows.warp_mma_result_expected
theorem warp_product_expected : WarpProductExpected := Rows.warp_product_expected
theorem warp_product_half_expected : WarpProductHalfExpected := Rows.warp_product_half_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end MmaSync

namespace WgmmaFence
theorem matrix_order_everywhere_expected : MatrixOrderEverywhereExpected := fun _ _ _ => Rows.matrix_order_expected
theorem padded_spaced_expected : PaddedSpacedExpected := Rows.padded_spaced_expected
end WgmmaFence

namespace WgmmaCommit
theorem matrix_order_everywhere_expected : MatrixOrderEverywhereExpected := fun _ _ _ => Rows.matrix_order_expected
theorem padded_spaced_expected : PaddedSpacedExpected := Rows.padded_spaced_expected
end WgmmaCommit

namespace WgmmaWait
theorem matrix_order_everywhere_expected : MatrixOrderEverywhereExpected := fun _ _ _ => Rows.matrix_order_expected
theorem padded_spaced_expected : PaddedSpacedExpected := Rows.padded_spaced_expected
end WgmmaWait

namespace Ibin
theorem binary_expected : BinaryExpected := Rows.binary_expected
theorem divide_expected : DivideExpected := Rows.divide_expected
theorem narrow_code_expected : NarrowCodeExpected := Rows.narrow_code_expected
theorem narrow_value_expected : NarrowValueExpected := Rows.narrow_value_expected
theorem narrow_binary_expected : NarrowBinaryExpected := Rows.narrow_binary_expected
theorem quad_plain_expected : QuadPlainExpected := Rows.quad_plain_expected
theorem quad_sign_free_expected : QuadSignFreeExpected := Rows.quad_sign_free_expected
theorem quad_choice_expected : QuadChoiceExpected := Rows.quad_choice_expected
theorem quad_high_expected : QuadHighExpected := Rows.quad_high_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end Ibin

namespace Cvt
theorem convert_integer_expected : ConvertIntegerExpected := Rows.convert_integer_expected
theorem float_integral_expected : FloatIntegralExpected := Rows.float_integral_expected
theorem float_to_integer_expected : FloatToIntegerExpected := Rows.float_to_integer_expected
theorem integer_to_float_expected : IntegerToFloatExpected := Rows.integer_to_float_expected
theorem float_widen_bf16_expected : FloatWidenBf16Expected := Rows.float_widen_bf16_expected
theorem round_bf16_expected : RoundBf16Expected := Rows.round_bf16_expected
theorem widen_half_expected : WidenHalfExpected := Rows.widen_half_expected
theorem narrow_half_expected : NarrowHalfExpected := Rows.narrow_half_expected
theorem float_clamp_expected : FloatClampExpected := Rows.float_clamp_expected
theorem unary_element_expected : UnaryElementExpected := Rows.unary_element_expected
theorem packed_unary_expected : PackedUnaryExpected := Rows.packed_unary_expected
theorem to_integer_expected : ToIntegerExpected := Rows.to_integer_expected
theorem convert_byte_expected : ConvertByteExpected := Rows.convert_byte_expected
theorem convert_cell_expected : ConvertCellExpected := Rows.convert_cell_expected
theorem double_convert_expected : DoubleConvertExpected := Rows.double_convert_expected
theorem convert_float_expected : ConvertFloatExpected := Rows.convert_float_expected
theorem convert_to_double_expected : ConvertToDoubleExpected := Rows.convert_to_double_expected
theorem from_double_expected : FromDoubleExpected := Rows.from_double_expected
theorem from_short_expected : FromShortExpected := Rows.from_short_expected
theorem from_wide_expected : FromWideExpected := Rows.from_wide_expected
theorem double_to_short_expected : DoubleToShortExpected := Rows.double_to_short_expected
theorem element_to_wide_expected : ElementToWideExpected := Rows.element_to_wide_expected
theorem double_integral_expected : DoubleIntegralExpected := Rows.double_integral_expected
theorem double_to_word_expected : DoubleToWordExpected := Rows.double_to_word_expected
theorem double_to_pair_expected : DoubleToPairExpected := Rows.double_to_pair_expected
theorem word_to_double_expected : WordToDoubleExpected := Rows.word_to_double_expected
theorem pair_to_double_expected : PairToDoubleExpected := Rows.pair_to_double_expected
theorem narrow_once_expected : NarrowOnceExpected := Rows.narrow_once_expected
theorem convert_sat_expected : ConvertSatExpected := Rows.convert_sat_expected
theorem from_quad_expected : FromQuadExpected := Rows.from_quad_expected
theorem to_quad_expected : ToQuadExpected := Rows.to_quad_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end Cvt

namespace MovSReg
theorem special_register_expected : SpecialRegisterExpected := Rows.special_register_expected
theorem load_param_everywhere_expected : LoadParamEverywhereExpected := fun _ _ _ => Rows.load_param_expected
theorem extent_register_everywhere_expected : ExtentRegisterEverywhereExpected :=
  fun _ _ _ => Rows.extent_register_expected
theorem cluster_register_expected : ClusterRegisterExpected := Rows.cluster_register_expected
theorem cluster_rank_expected : ClusterRankExpected := Rows.cluster_rank_expected
theorem cluster_count_everywhere_expected : ClusterCountEverywhereExpected := fun _ _ _ => Rows.cluster_count_expected
end MovSReg

namespace Ret
theorem return_everywhere_expected : ReturnEverywhereExpected := fun _ _ _ => Rows.return_expected
theorem guard_lanes_expected : GuardLanesExpected := Rows.guard_lanes_expected
theorem end_lanes_expected : EndLanesExpected := Rows.end_lanes_expected
theorem return_row_everywhere_expected : ReturnRowEverywhereExpected := fun _ _ _ => Rows.return_row_expected
theorem return_on_side_everywhere_expected : ReturnOnSideEverywhereExpected := fun _ _ _ => Rows.return_on_side_expected
end Ret

namespace MovSReg64
theorem grid_number_expected : GridNumberExpected := Rows.grid_number_expected
end MovSReg64

namespace Ffma
theorem float_fma_expected : FloatFmaExpected := Rows.float_fma_expected
theorem float_saturate_expected : FloatSaturateExpected := Rows.float_saturate_expected
theorem float_clamp_expected : FloatClampExpected := Rows.float_clamp_expected
theorem element_arithmetic_expected : ElementArithmeticExpected := Rows.element_arithmetic_expected
theorem pair_arithmetic_expected : PairArithmeticExpected := Rows.pair_arithmetic_expected
theorem once_row_expected : OnceRowExpected := Rows.once_row_expected
theorem packed_once_expected : PackedOnceExpected := Rows.packed_once_expected
theorem ideal_word_expected : IdealWordExpected := Rows.ideal_word_expected
theorem ideal_double_expected : IdealDoubleExpected := Rows.ideal_double_expected
theorem ideal_pair_expected : IdealPairExpected := Rows.ideal_pair_expected
theorem ideal_short_expected : IdealShortExpected := Rows.ideal_short_expected
theorem ideal_packed_expected : IdealPackedExpected := Rows.ideal_packed_expected
theorem rounded_held_expected : RoundedHeldExpected := Rows.rounded_held_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end Ffma

namespace Bar
theorem bar_row_everywhere_expected : BarRowEverywhereExpected := fun _ _ _ => Rows.bar_row_expected
theorem bar_row_ends_expected : BarRowEndsExpected := Rows.bar_row_ends_expected
theorem named_barrier_expected : NamedBarrierExpected := Rows.named_barrier_expected
theorem named_arrivals_expected : NamedArrivalsExpected := Rows.named_arrivals_expected
theorem round_total_expected : RoundTotalExpected := Rows.round_total_expected
theorem history_expected : HistoryExpected := Rows.history_expected
theorem count_total_everywhere_expected : CountTotalEverywhereExpected := fun _ _ _ => Rows.count_total_expected
theorem count_row_everywhere_expected : CountRowEverywhereExpected := fun _ _ _ => Rows.count_row_expected
theorem count_run_ends_expected : CountRunEndsExpected := Rows.count_run_ends_expected
theorem warp_barrier_expected : WarpBarrierExpected := Rows.warp_barrier_expected
theorem barrier_levels_expected : BarrierLevelsExpected := Rows.barrier_levels_expected
theorem numbered_run_everywhere_expected : NumberedRunEverywhereExpected := fun _ _ _ => Rows.numbered_run_expected
theorem shared_wave_everywhere_expected : SharedWaveEverywhereExpected := fun _ _ _ => Rows.shared_wave_expected
theorem numbered_run_ends_expected : NumberedRunEndsExpected := Rows.numbered_run_ends_expected
theorem found_later_everywhere_expected : FoundLaterEverywhereExpected := fun _ _ _ => Rows.found_later_expected
theorem one_writer_expected : OneWriterExpected := Rows.one_writer_expected
theorem barrier_hand_off_everywhere_expected : BarrierHandOffEverywhereExpected := fun _ _ _ => Rows.barrier_hand_off_expected
end Bar

namespace CpAsyncArrive
theorem noinc_arrive_everywhere_expected : NoincArriveEverywhereExpected := fun _ _ _ => Rows.noinc_arrive_expected
theorem noinc_arrive_ends_expected : NoincArriveEndsExpected := Rows.noinc_arrive_ends_expected
theorem announced_run_everywhere_expected : AnnouncedRunEverywhereExpected := fun _ _ _ => Rows.announced_run_expected
theorem planned_expected : PlannedExpected := Rows.planned_expected
theorem planned_run_everywhere_expected : PlannedRunEverywhereExpected := fun _ _ _ => Rows.planned_run_expected
theorem announced_run_ends_expected : AnnouncedRunEndsExpected := Rows.announced_run_ends_expected
theorem phase_may_end_expected : PhaseMayEndExpected := Rows.phase_may_end_expected
end CpAsyncArrive

namespace Fbin
theorem float_binary_expected : FloatBinaryExpected := Rows.float_binary_expected
theorem float_saturate_expected : FloatSaturateExpected := Rows.float_saturate_expected
theorem float_clamp_expected : FloatClampExpected := Rows.float_clamp_expected
theorem element_arithmetic_expected : ElementArithmeticExpected := Rows.element_arithmetic_expected
theorem pair_arithmetic_expected : PairArithmeticExpected := Rows.pair_arithmetic_expected
theorem once_row_expected : OnceRowExpected := Rows.once_row_expected
theorem packed_once_expected : PackedOnceExpected := Rows.packed_once_expected
theorem pair_divide_expected : PairDivideExpected := Rows.pair_divide_expected
theorem exact_divide_expected : ExactDivideExpected := Rows.exact_divide_expected
theorem half_extreme_expected : HalfExtremeExpected := Rows.half_extreme_expected
theorem double_extreme_expected : DoubleExtremeExpected := Rows.double_extreme_expected
theorem pair_op_expected : PairOpExpected := Rows.pair_op_expected
theorem pair_extreme_expected : PairExtremeExpected := Rows.pair_extreme_expected
theorem smaller_magnitude_expected : SmallerMagnitudeExpected := Rows.smaller_magnitude_expected
theorem smaller_half_expected : SmallerHalfExpected := Rows.smaller_half_expected
theorem smaller_double_expected : SmallerDoubleExpected := Rows.smaller_double_expected
theorem ideal_word_expected : IdealWordExpected := Rows.ideal_word_expected
theorem ideal_double_expected : IdealDoubleExpected := Rows.ideal_double_expected
theorem ideal_pair_expected : IdealPairExpected := Rows.ideal_pair_expected
theorem ideal_short_expected : IdealShortExpected := Rows.ideal_short_expected
theorem ideal_packed_expected : IdealPackedExpected := Rows.ideal_packed_expected
theorem rounded_held_expected : RoundedHeldExpected := Rows.rounded_held_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end Fbin

namespace Wgmma
theorem group_product_everywhere_expected : GroupProductEverywhereExpected := fun _ _ _ => Rows.group_product_expected
theorem group_value_expected : GroupValueExpected := Rows.group_value_expected
theorem factor_code_expected : FactorCodeExpected := Rows.factor_code_expected
theorem exact_value_expected : ExactValueExpected := Rows.exact_value_expected
end Wgmma

end AMDGPU.Lowering.Rows
