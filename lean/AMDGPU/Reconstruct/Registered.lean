import AMDGPU.Reconstruct.BarrierLoops
import AMDGPU.Reconstruct.Carry
import AMDGPU.Reconstruct.Crossing
import AMDGPU.Reconstruct.FlowGrid
import AMDGPU.Reconstruct.Frame
import AMDGPU.Reconstruct.LoopedGlobal
import AMDGPU.Reconstruct.LoopedGlobalCases
import AMDGPU.Reconstruct.LoopedGridCases
import AMDGPU.Reconstruct.LoopedLds
import AMDGPU.Reconstruct.Pipeline
import AMDGPU.Reconstruct.PipelineBytes
import AMDGPU.Reconstruct.PipelineCheck
import AMDGPU.Reconstruct.PipelineGear
import AMDGPU.Reconstruct.PipelineLoop
import AMDGPU.Reconstruct.PipelinePeriod
import AMDGPU.Reconstruct.PipelineProgram
import AMDGPU.Reconstruct.PipelineRows
import AMDGPU.Reconstruct.Run
import AMDGPU.Reconstruct.Separation
import AMDGPU.Reconstruct.StreamKernels
import AMDGPU.Reconstruct.Summary
import AMDGPU.Reconstruct.TwoGroups
import AMDGPU.Reconstruct.Walk
import AMDGPU.Reconstruct.WalkCases
import AMDGPU.Semantics.MachineBehaviour
import AMDGPU.Symbolic.Contracts.GridSoundVal

/-!
One theorem for each statement of a registered `Reconstruct` or `PtxSem` module. Several modules share a
statement, and the sign-off counts a theorem for one row only, so each row states its own.
-/

namespace AMDGPU.Registered

namespace Syntax
theorem conditional_expected : Plan.ConditionalExpected := AMDGPU.Plan.conditional_expected
theorem loop_expected : Plan.LoopExpected := AMDGPU.Plan.loop_expected
theorem counted_loop_expected : Plan.CountedLoopExpected := AMDGPU.Plan.counted_loop_expected
end Syntax

namespace GridBridge
theorem post_expected : Machine.PostExpected := AMDGPU.Machine.post_expected
theorem frame_expected : Machine.FrameExpected := AMDGPU.Machine.frame_expected
theorem changed_expected : Machine.ChangedExpected := AMDGPU.Machine.changed_expected
theorem final_unique_expected : Machine.FinalUniqueExpected := AMDGPU.Machine.final_unique_expected
theorem grid_expected : Symbolic.Contracts.GridExpected := AMDGPU.Symbolic.Contracts.grid_expected
theorem composed_grid_expected : Symbolic.Contracts.ComposedGridExpected :=
  AMDGPU.Symbolic.Contracts.composed_grid_expected
theorem summary_expected : Summary.SummaryExpected := AMDGPU.Summary.summary_expected
theorem element_expected : Summary.ElementExpected := AMDGPU.Summary.element_expected
theorem paths_grid_expected : Timeline.PathsGridExpected := AMDGPU.Timeline.paths_grid_expected
theorem paths_meets_expected : Timeline.PathsMeetsExpected := AMDGPU.Timeline.paths_meets_expected
theorem flow_grid_expected : Timeline.FlowGridExpected := AMDGPU.Timeline.flow_grid_expected
theorem flow_meets_expected : Timeline.FlowMeetsExpected := AMDGPU.Timeline.flow_meets_expected
theorem content_expected : Timeline.ContentExpected := AMDGPU.Timeline.content_expected
theorem leaves_expected : Timeline.LeavesExpected := AMDGPU.Timeline.leaves_expected
theorem lds_leaves_expected : Timeline.LdsLeavesExpected := AMDGPU.Timeline.lds_leaves_expected
theorem path_stores_expected : Timeline.PathStoresExpected := AMDGPU.Timeline.path_stores_expected
theorem rows_grid_expected : Timeline.Rows.RowsGridExpected := AMDGPU.Timeline.Rows.rows_grid_expected
theorem whole_checked_expected : Timeline.Rows.WholeCheckedExpected := AMDGPU.Timeline.Rows.whole_checked_expected
theorem left_expected : Machine.LeftExpected := AMDGPU.Machine.left_expected
end GridBridge

namespace Summary
theorem summary_expected : Summary.SummaryExpected := AMDGPU.Summary.summary_expected
theorem writes_expected : Summary.WritesExpected := AMDGPU.Summary.writes_expected
theorem final_memory_expected : Summary.FinalMemoryExpected := AMDGPU.Summary.final_memory_expected
theorem element_expected : Summary.ElementExpected := AMDGPU.Summary.element_expected
theorem path_stores_expected : Timeline.PathStoresExpected := AMDGPU.Timeline.path_stores_expected
theorem leaves_expected : Timeline.LeavesExpected := AMDGPU.Timeline.leaves_expected
theorem run_element_expected : Separation.RunElementExpected := AMDGPU.Separation.run_element_expected
theorem paths_meets_expected : Timeline.PathsMeetsExpected := AMDGPU.Timeline.paths_meets_expected
theorem rows_grid_expected : Timeline.Rows.RowsGridExpected := AMDGPU.Timeline.Rows.rows_grid_expected
end Summary

namespace BarSyncLoopDrf
theorem walk_expected : Timeline.WalkExpected := AMDGPU.Timeline.walk_expected
theorem flow_expected : Timeline.FlowExpected := AMDGPU.Timeline.flow_expected
theorem flows_expected : Timeline.FlowsExpected := AMDGPU.Timeline.flows_expected
theorem crossed_expected : Timeline.CrossedExpected := AMDGPU.Timeline.crossed_expected
theorem older_expected : Timeline.OlderExpected := AMDGPU.Timeline.older_expected
theorem carries_expected : Timeline.CarriesExpected := AMDGPU.Timeline.carries_expected
theorem events_expected : Timeline.EventsExpected := AMDGPU.Timeline.events_expected
theorem looped_expected : Timeline.LoopedExpected := AMDGPU.Timeline.looped_expected
theorem loops_expected : Timeline.LoopsExpected := AMDGPU.Timeline.loops_expected
theorem turns_expected : Timeline.Turns.TurnsExpected := AMDGPU.Timeline.Turns.turns_expected
theorem turns_checked_expected : Timeline.Turns.TurnsCheckedExpected := AMDGPU.Timeline.Turns.turns_checked_expected
end BarSyncLoopDrf

namespace MbarSyncReplay
theorem runs_expected : Separation.RunsExpected := AMDGPU.Separation.runs_expected
theorem passes_expected : Timeline.PassesExpected := AMDGPU.Timeline.passes_expected
theorem looped_global_expected : Timeline.LoopedGlobalExpected := AMDGPU.Timeline.looped_global_expected
theorem decision_expected : Separation.DecisionExpected := AMDGPU.Separation.decision_expected
theorem rows_expected : Timeline.Rows.RowsExpected := AMDGPU.Timeline.Rows.rows_expected
theorem rows_checked_expected : Timeline.Rows.RowsCheckedExpected := AMDGPU.Timeline.Rows.rows_checked_expected
end MbarSyncReplay

namespace NestedBarLoopDrf
theorem walk_expected : Timeline.WalkExpected := AMDGPU.Timeline.walk_expected
theorem flow_expected : Timeline.FlowExpected := AMDGPU.Timeline.flow_expected
theorem flows_expected : Timeline.FlowsExpected := AMDGPU.Timeline.flows_expected
theorem crossed_expected : Timeline.CrossedExpected := AMDGPU.Timeline.crossed_expected
theorem older_expected : Timeline.OlderExpected := AMDGPU.Timeline.older_expected
theorem carries_expected : Timeline.CarriesExpected := AMDGPU.Timeline.carries_expected
theorem events_expected : Timeline.EventsExpected := AMDGPU.Timeline.events_expected
theorem inner_expected : Timeline.Inner.InnerExpected := AMDGPU.Timeline.Inner.inner_expected
theorem inner_checked_expected : Timeline.Inner.InnerCheckedExpected := AMDGPU.Timeline.Inner.inner_checked_expected
theorem carry_race_expected : Plan.CarryRaceExpected := AMDGPU.Plan.carry_race_expected
end NestedBarLoopDrf

namespace TileModeDrf
theorem regions_expected : Separation.RegionsExpected := AMDGPU.Separation.regions_expected
theorem check_expected : Separation.CheckExpected := AMDGPU.Separation.check_expected
theorem routes_expected : Separation.RoutesExpected := AMDGPU.Separation.routes_expected
theorem decision_expected : Separation.DecisionExpected := AMDGPU.Separation.decision_expected
theorem launch_uniform_expected : Separation.LaunchUniformExpected := AMDGPU.Separation.launch_uniform_expected
theorem runs_expected : Separation.RunsExpected := AMDGPU.Separation.runs_expected
theorem looped_global_expected : Timeline.LoopedGlobalExpected := AMDGPU.Timeline.looped_global_expected
end TileModeDrf

namespace PipeDlf
theorem train_expected : Pipeline.TrainExpected := AMDGPU.Pipeline.train_expected
theorem train_finishes_expected : Pipeline.TrainFinishesExpected := AMDGPU.Pipeline.train_finishes_expected
theorem train_cases_expected : Pipeline.TrainCasesExpected := AMDGPU.Pipeline.train_cases_expected
theorem geared_expected : Pipeline.GearedExpected := AMDGPU.Pipeline.geared_expected
theorem geared_ends_expected : Pipeline.GearedEndsExpected := AMDGPU.Pipeline.geared_ends_expected
theorem geared_begins_expected : Pipeline.GearedBeginsExpected := AMDGPU.Pipeline.geared_begins_expected
theorem geared_runs_expected : Pipeline.GearedRunsExpected := AMDGPU.Pipeline.geared_runs_expected
theorem sample_runs_expected : Pipeline.SampleRunsExpected := AMDGPU.Pipeline.sample_runs_expected
theorem geared_cases_expected : Pipeline.GearedCasesExpected := AMDGPU.Pipeline.geared_cases_expected
theorem bytes_expected : Pipeline.BytesExpected := AMDGPU.Pipeline.bytes_expected
theorem spread_expected : Pipeline.SpreadExpected := AMDGPU.Pipeline.spread_expected
theorem bytes_cases_expected : Pipeline.BytesCasesExpected := AMDGPU.Pipeline.bytes_cases_expected
theorem period_expected : Pipeline.PeriodExpected := AMDGPU.Pipeline.period_expected
theorem listing_expected : Pipeline.ListingExpected := AMDGPU.Pipeline.listing_expected
theorem numbered_expected : Pipeline.NumberedExpected := AMDGPU.Pipeline.numbered_expected
theorem bounded_expected : Pipeline.BoundedExpected := AMDGPU.Pipeline.bounded_expected
theorem finishes_expected : Pipeline.FinishesExpected := AMDGPU.Pipeline.finishes_expected
theorem no_stuck_expected : Machine.NoStuckExpected := AMDGPU.Machine.no_stuck_expected
theorem termination_expected : Machine.TerminationExpected := AMDGPU.Machine.termination_expected
theorem circular_expected : Pipeline.CircularExpected := AMDGPU.Pipeline.circular_expected
theorem lapping_expected : Pipeline.LappingExpected := AMDGPU.Pipeline.lapping_expected
theorem setup_begins_expected : Pipeline.SetupBeginsExpected := AMDGPU.Pipeline.setup_begins_expected
end PipeDlf

namespace MqaPipe
theorem routine_expected : Pipeline.RoutineExpected := AMDGPU.Pipeline.routine_expected
theorem routine_ends_expected : Pipeline.RoutineEndsExpected := AMDGPU.Pipeline.routine_ends_expected
theorem one_writer_expected : Pipeline.OneWriterExpected := AMDGPU.Pipeline.one_writer_expected
theorem transport_expected : Pipeline.TransportExpected := AMDGPU.Pipeline.transport_expected
theorem ring_loop_expected : Pipeline.RingLoopExpected := AMDGPU.Pipeline.ring_loop_expected
theorem routine_cross_group_expected : Pipeline.RoutineCrossGroupExpected := AMDGPU.Pipeline.routine_cross_group_expected
theorem control_work_expected : Pipeline.ControlWorkExpected := AMDGPU.Pipeline.control_work_expected
theorem two_groups_expected : Pipeline.TwoGroupsExpected := AMDGPU.Pipeline.two_groups_expected
theorem fair_run_expected : Machine.FairRunExpected := AMDGPU.Machine.fair_run_expected
end MqaPipe

namespace FwdPipe2D
theorem fwd_pipe2_d_expected : Pipeline.FwdPipe2DExpected := AMDGPU.Pipeline.fwd_pipe2_d_expected
theorem fwd_pipe2_d_delivers_expected : Pipeline.FwdPipe2DDeliversExpected := AMDGPU.Pipeline.fwd_pipe2_d_delivers_expected
theorem follows_end_expected : Pipeline.FollowsEndExpected := AMDGPU.Pipeline.follows_end_expected
theorem no_count_expected : Pipeline.NoCountExpected := AMDGPU.Pipeline.no_count_expected
theorem overwritten_expected : Pipeline.OverwrittenExpected := AMDGPU.Pipeline.overwritten_expected
theorem misread_expected : Pipeline.MisreadExpected := AMDGPU.Pipeline.misread_expected
theorem shared_slot_expected : Pipeline.SharedSlotExpected := AMDGPU.Pipeline.shared_slot_expected
end FwdPipe2D

namespace MqaPipeModel
theorem mqa_pipe_model_expected : Pipeline.MqaPipeModelExpected := AMDGPU.Pipeline.mqa_pipe_model_expected
theorem mqa_pipe_model_delivers_expected : Pipeline.MqaPipeModelDeliversExpected := AMDGPU.Pipeline.mqa_pipe_model_delivers_expected
theorem follows_end_expected : Pipeline.FollowsEndExpected := AMDGPU.Pipeline.follows_end_expected
theorem no_count_expected : Pipeline.NoCountExpected := AMDGPU.Pipeline.no_count_expected
theorem overwritten_expected : Pipeline.OverwrittenExpected := AMDGPU.Pipeline.overwritten_expected
theorem misread_expected : Pipeline.MisreadExpected := AMDGPU.Pipeline.misread_expected
theorem shared_slot_expected : Pipeline.SharedSlotExpected := AMDGPU.Pipeline.shared_slot_expected
end MqaPipeModel

namespace Mqa2LoopModel
theorem mqa2_loop_model_expected : Pipeline.Mqa2LoopModelExpected := AMDGPU.Pipeline.mqa2_loop_model_expected
theorem nest_expected : Pipeline.NestExpected := AMDGPU.Pipeline.nest_expected
theorem mqa2_loop_model_delivers_expected : Pipeline.Mqa2LoopModelDeliversExpected := AMDGPU.Pipeline.mqa2_loop_model_delivers_expected
theorem follows_end_expected : Pipeline.FollowsEndExpected := AMDGPU.Pipeline.follows_end_expected
theorem no_count_expected : Pipeline.NoCountExpected := AMDGPU.Pipeline.no_count_expected
theorem overwritten_expected : Pipeline.OverwrittenExpected := AMDGPU.Pipeline.overwritten_expected
theorem misread_expected : Pipeline.MisreadExpected := AMDGPU.Pipeline.misread_expected
theorem shared_slot_expected : Pipeline.SharedSlotExpected := AMDGPU.Pipeline.shared_slot_expected
end Mqa2LoopModel

end AMDGPU.Registered
