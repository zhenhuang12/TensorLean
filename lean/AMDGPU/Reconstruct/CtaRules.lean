import AMDGPU.Lowering.Instr.ArriveRow
import AMDGPU.Lowering.Instr.AsyncCopy
import AMDGPU.Lowering.Instr.BarRow
import AMDGPU.Lowering.Instr.ClusterRows
import AMDGPU.Lowering.Instr.CopyGroups
import AMDGPU.Lowering.Instr.NamedBarrier
import AMDGPU.Lowering.Instr.Poll
import AMDGPU.Lowering.Instr.TensorReduce
import AMDGPU.Lowering.Instr.TensorRow
import AMDGPU.Lowering.Instr.TileMove
import AMDGPU.Lowering.Instr.WarpBarrier
import AMDGPU.Lowering.Instr.WarpProduct
import AMDGPU.Reconstruct.BarHistory
import AMDGPU.Reconstruct.CtaRulesSpec
import AMDGPU.Reconstruct.Failure
import AMDGPU.Reconstruct.HandOff
import AMDGPU.Reconstruct.NumberedCode
import AMDGPU.Reconstruct.PipelineMixedWork
import AMDGPU.Reconstruct.RemoteCode
import AMDGPU.Reconstruct.StepRules
import AMDGPU.Reconstruct.TensorPair

/-! Proofs of the statements in `CtaRulesSpec`. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

theorem cta_state_expected : CtaStateExpected := fun _ _ _ =>
  { shared := Machine.lds_visible_expected
    global := Machine.stale_expected
    inflight := Machine.vector_order_expected
    groups := grouped_complete_expected
    mbarInit := init_row_expected
    mbar := phase_word_expected
    tx := deferred_arrival_expected
    mbarHistory := bar_history_expected
    excess := excess_expected
    bars := named_barrier_expected
    barsVaried := counted_rounds_expected
    barsMixed := mixed_rounds_expected
    barsAll := barrier_levels_expected
    columns := columns_expected
    closed := alloc_fails_expected
    history := alloc_history_expected
    cluster := rounds_expected
    clusterRank := cluster_rank_expected
    clusterRegister := cluster_register_expected
    clusterCount := cluster_count_expected
    mapa := mapa_expected
    tmem := tile_holder_expected
    exited := Machine.end_expected }

theorem cta_step_expected : CtaStepExpected := fun _ _ _ =>
  { steps := Machine.agent_expected
    own := Machine.locality_expected
    barFire := Machine.barrier_expected
    barRow := bar_row_expected
    barCount := named_arrivals_expected
    barArrive := arrive_code_expected
    barLeave := leave_code_expected
    barWait := wait_code_expected
    barSync := numbered_barrier_expected
    clusterArrive := arrive_expected
    clusterFire := poll_expected
    arrive := arrive_row_expected
    test := test_row_expected
    announced := announced_arrival_expected
    mixed := mixed_passed_expected
    mixedSeparate := mixed_separate_expected
    mixedEnds := mixed_ends_expected
    mixedPolls := mixed_polls_expected
    sections := sections_expected
    sectionsEnd := sections_end_expected
    sectionsReady := sections_ready_expected
    alloc := alloc_expected
    dealloc := dealloc_expected
    paired := paired_expected
    early := early_expected
    collect := collect_expected
    rules := step_rules_expected
    enabled := enabled_expected
    asyncCopy := async_copy_expected
    waitGroup := every_wait_expected
    transfer := tensor_row_expected
    reduce := tensor_reduce_expected
    product := warp_product_expected
    tileLoad := tile_load_expected
    tileStore := tile_store_expected
    handOff := hand_off_expected
    owned := owned_expected
    smemCopy := remote_copy_expected
    lateRequest := late_request_expected
    remote := remote_expected
    addZero := add_zero_expected
    noExcess := no_excess_expected
    separate := separate_expected
    notStuck := Machine.no_stuck_expected
    ends := ends_expected }

end AMDGPU.Pipeline
