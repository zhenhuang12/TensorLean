import AMDGPU.Lowering.Instr.FairRow
import AMDGPU.Reconstruct.Claim
import AMDGPU.Reconstruct.CtaRules
import AMDGPU.Reconstruct.Failure
import AMDGPU.Reconstruct.GridRulesSpec
import AMDGPU.Reconstruct.Multicast
import AMDGPU.Reconstruct.PipelineCode

/-! Proofs of the statements in `GridRulesSpec`. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

theorem grid_step_expected : GridStepExpected := fun _ _ _ =>
  { steps := Machine.agent_expected
    own := Machine.locality_expected
    stale := Machine.stale_expected
    ownStore := Machine.own_store_expected
    early := Machine.early_expected
    atomics := Machine.atomic_order_expected
    claim := atom_row_expected
    request := try_cancel_expected
    answer := answer_expected
    multicast := multicast_expected
    claims := claims_expected
    wrap := claims_wrap_expected
    canceling := canceling_work_expected
    extremes := canceling_extremes_expected
    claimed := claimed_work_expected
    response := cluster_number_expected
    conflict := Machine.conflict_expected
    notStuck := Machine.no_stuck_expected }

theorem deadlock_row_expected (Group : Type) [DecidableEq Group] (waves : Nat) : DeadlockRow Group waves :=
  { stops := Machine.deadlock_expected
    notStuck := Machine.no_stuck_expected
    certified := Machine.termination_expected
    polled := deadlock_free_expected
    ends := ends_expected
    rules := step_rules_expected
    sequence := fair_reaches_expected
    loop := fair_loop_expected
    code := code_expected
    ready := ready_expected }

theorem structured_cta_expected : StructuredCtaExpected := fun Group _ waves =>
  ⟨cta_step_expected Group waves, deadlock_row_expected Group waves⟩

theorem structured_grid_expected : StructuredGridExpected := fun Group _ waves =>
  ⟨grid_step_expected Group waves, deadlock_row_expected Group waves⟩

end AMDGPU.Pipeline
