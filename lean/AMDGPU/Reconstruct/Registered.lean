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
import AMDGPU.Reconstruct.PipelineRows
import AMDGPU.Reconstruct.Run
import AMDGPU.Reconstruct.Separation
import AMDGPU.Reconstruct.StreamKernels
import AMDGPU.Reconstruct.Summary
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
theorem conditional_expected : Plan.ConditionalExpected := Plan.conditional_expected
theorem loop_expected : Plan.LoopExpected := Plan.loop_expected
theorem counted_loop_expected : Plan.CountedLoopExpected := Plan.counted_loop_expected
end Syntax

namespace GridBridge
theorem post_expected : Machine.PostExpected := Machine.post_expected
theorem frame_expected : Machine.FrameExpected := Machine.frame_expected
theorem changed_expected : Machine.ChangedExpected := Machine.changed_expected
theorem final_unique_expected : Machine.FinalUniqueExpected := Machine.final_unique_expected
theorem grid_expected : Symbolic.Contracts.GridExpected := Symbolic.Contracts.grid_expected
theorem composed_grid_expected : Symbolic.Contracts.ComposedGridExpected :=
  Symbolic.Contracts.composed_grid_expected
theorem summary_expected : Summary.SummaryExpected := Summary.summary_expected
theorem element_expected : Summary.ElementExpected := Summary.element_expected
theorem paths_grid_expected : Timeline.PathsGridExpected := Timeline.paths_grid_expected
theorem paths_meets_expected : Timeline.PathsMeetsExpected := Timeline.paths_meets_expected
theorem flow_grid_expected : Timeline.FlowGridExpected := Timeline.flow_grid_expected
theorem flow_meets_expected : Timeline.FlowMeetsExpected := Timeline.flow_meets_expected
theorem content_expected : Timeline.ContentExpected := Timeline.content_expected
theorem leaves_expected : Timeline.LeavesExpected := Timeline.leaves_expected
theorem lds_leaves_expected : Timeline.LdsLeavesExpected := Timeline.lds_leaves_expected
theorem path_stores_expected : Timeline.PathStoresExpected := Timeline.path_stores_expected
theorem rows_grid_expected : Timeline.Rows.RowsGridExpected := Timeline.Rows.rows_grid_expected
theorem whole_checked_expected : Timeline.Rows.WholeCheckedExpected := Timeline.Rows.whole_checked_expected
end GridBridge

namespace Summary
theorem summary_expected : Summary.SummaryExpected := Summary.summary_expected
theorem writes_expected : Summary.WritesExpected := Summary.writes_expected
theorem final_memory_expected : Summary.FinalMemoryExpected := Summary.final_memory_expected
theorem element_expected : Summary.ElementExpected := Summary.element_expected
theorem path_stores_expected : Timeline.PathStoresExpected := Timeline.path_stores_expected
theorem leaves_expected : Timeline.LeavesExpected := Timeline.leaves_expected
theorem run_element_expected : Separation.RunElementExpected := Separation.run_element_expected
theorem paths_meets_expected : Timeline.PathsMeetsExpected := Timeline.paths_meets_expected
theorem rows_grid_expected : Timeline.Rows.RowsGridExpected := Timeline.Rows.rows_grid_expected
end Summary

namespace BarSyncLoopDrf
theorem walk_expected : Timeline.WalkExpected := Timeline.walk_expected
theorem flow_expected : Timeline.FlowExpected := Timeline.flow_expected
theorem flows_expected : Timeline.FlowsExpected := Timeline.flows_expected
theorem crossed_expected : Timeline.CrossedExpected := Timeline.crossed_expected
theorem older_expected : Timeline.OlderExpected := Timeline.older_expected
theorem carries_expected : Timeline.CarriesExpected := Timeline.carries_expected
theorem events_expected : Timeline.EventsExpected := Timeline.events_expected
theorem looped_expected : Timeline.LoopedExpected := Timeline.looped_expected
theorem loops_expected : Timeline.LoopsExpected := Timeline.loops_expected
theorem turns_expected : Timeline.Turns.TurnsExpected := Timeline.Turns.turns_expected
theorem turns_checked_expected : Timeline.Turns.TurnsCheckedExpected := Timeline.Turns.turns_checked_expected
end BarSyncLoopDrf

namespace MbarSyncReplay
theorem runs_expected : Separation.RunsExpected := Separation.runs_expected
theorem passes_expected : Timeline.PassesExpected := Timeline.passes_expected
theorem looped_global_expected : Timeline.LoopedGlobalExpected := Timeline.looped_global_expected
theorem decision_expected : Separation.DecisionExpected := Separation.decision_expected
theorem rows_expected : Timeline.Rows.RowsExpected := Timeline.Rows.rows_expected
theorem rows_checked_expected : Timeline.Rows.RowsCheckedExpected := Timeline.Rows.rows_checked_expected
end MbarSyncReplay

namespace NestedBarLoopDrf
theorem walk_expected : Timeline.WalkExpected := Timeline.walk_expected
theorem flow_expected : Timeline.FlowExpected := Timeline.flow_expected
theorem flows_expected : Timeline.FlowsExpected := Timeline.flows_expected
theorem crossed_expected : Timeline.CrossedExpected := Timeline.crossed_expected
theorem older_expected : Timeline.OlderExpected := Timeline.older_expected
theorem carries_expected : Timeline.CarriesExpected := Timeline.carries_expected
theorem events_expected : Timeline.EventsExpected := Timeline.events_expected
theorem inner_expected : Timeline.Inner.InnerExpected := Timeline.Inner.inner_expected
theorem inner_checked_expected : Timeline.Inner.InnerCheckedExpected := Timeline.Inner.inner_checked_expected
theorem carry_race_expected : Plan.CarryRaceExpected := Plan.carry_race_expected
end NestedBarLoopDrf

namespace TileModeDrf
theorem regions_expected : Separation.RegionsExpected := Separation.regions_expected
theorem check_expected : Separation.CheckExpected := Separation.check_expected
theorem routes_expected : Separation.RoutesExpected := Separation.routes_expected
theorem decision_expected : Separation.DecisionExpected := Separation.decision_expected
theorem launch_uniform_expected : Separation.LaunchUniformExpected := Separation.launch_uniform_expected
theorem runs_expected : Separation.RunsExpected := Separation.runs_expected
theorem looped_global_expected : Timeline.LoopedGlobalExpected := Timeline.looped_global_expected
end TileModeDrf

namespace PipeDlf
theorem train_expected : Pipeline.TrainExpected := Pipeline.train_expected
theorem train_finishes_expected : Pipeline.TrainFinishesExpected := Pipeline.train_finishes_expected
theorem train_cases_expected : Pipeline.TrainCasesExpected := Pipeline.train_cases_expected
theorem geared_expected : Pipeline.GearedExpected := Pipeline.geared_expected
theorem geared_ends_expected : Pipeline.GearedEndsExpected := Pipeline.geared_ends_expected
theorem geared_cases_expected : Pipeline.GearedCasesExpected := Pipeline.geared_cases_expected
theorem bytes_expected : Pipeline.BytesExpected := Pipeline.bytes_expected
theorem spread_expected : Pipeline.SpreadExpected := Pipeline.spread_expected
theorem bytes_cases_expected : Pipeline.BytesCasesExpected := Pipeline.bytes_cases_expected
theorem period_expected : Pipeline.PeriodExpected := Pipeline.period_expected
theorem listing_expected : Pipeline.ListingExpected := Pipeline.listing_expected
theorem finishes_expected : Pipeline.FinishesExpected := Pipeline.finishes_expected
theorem no_stuck_expected : Machine.NoStuckExpected := Machine.no_stuck_expected
theorem termination_expected : Machine.TerminationExpected := Machine.termination_expected
theorem circular_expected : Pipeline.CircularExpected := Pipeline.circular_expected
theorem lapping_expected : Pipeline.LappingExpected := Pipeline.lapping_expected
end PipeDlf

namespace MqaPipe
theorem routine_expected : Pipeline.RoutineExpected := Pipeline.routine_expected
theorem routine_ends_expected : Pipeline.RoutineEndsExpected := Pipeline.routine_ends_expected
theorem one_writer_expected : Pipeline.OneWriterExpected := Pipeline.one_writer_expected
theorem transport_expected : Pipeline.TransportExpected := Pipeline.transport_expected
theorem ring_loop_expected : Pipeline.RingLoopExpected := Pipeline.ring_loop_expected
end MqaPipe

namespace FwdPipe2D
theorem fwd_pipe2_d_expected : Pipeline.FwdPipe2DExpected := Pipeline.fwd_pipe2_d_expected
end FwdPipe2D

namespace MqaPipeModel
theorem mqa_pipe_model_expected : Pipeline.MqaPipeModelExpected := Pipeline.mqa_pipe_model_expected
end MqaPipeModel

namespace Mqa2LoopModel
theorem mqa2_loop_model_expected : Pipeline.Mqa2LoopModelExpected := Pipeline.mqa2_loop_model_expected
theorem nest_expected : Pipeline.NestExpected := Pipeline.nest_expected
end Mqa2LoopModel

end AMDGPU.Registered
