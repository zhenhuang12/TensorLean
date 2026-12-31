import AMDGPU.Symbolic.Contracts.LoopSoundSpec
import AMDGPU.Symbolic.MetaTheory.LoopSound

namespace AMDGPU.Symbolic.Contracts

theorem loop_expected : LoopExpected := by
  intro Group waves P program access g i head env ops n body
  exact Reaches.loop n body

theorem nested_loop_expected : NestedLoopExpected := by
  intro Group waves P program access g i outer innerHead env inner n m before after within enters body
    leaves
  exact Reaches.nested (enter := fun k => inner k 0) (leave := fun k => inner k (m k)) n enters
    (fun k lt => Reaches.loop (m k) (body k lt)) leaves

theorem tested_loop_expected : TestedLoopExpected := by
  intro Group waves P program access g i env code stops readbacks steps pc pathAgain pathExit entry next
    again exit firstAgain firstExit n of memory active ranAgain ranExit ranFirstAgain ranFirstExit
    sameAgain sameExit ok okFirst nextPlain leaves leavesFirst holdsAgain holdsExit
  exact Reaches.tested of memory active ranAgain ranExit ranFirstAgain ranFirstExit sameAgain sameExit
    ok okFirst nextPlain leaves leavesFirst n holdsAgain holdsExit

theorem counted_loop_expected : CountedLoopExpected := by
  intro Group waves P program access g i env code stops readbacks steps pc entry next again exit
    firstAgain firstExit counter bound of memory plain active ranAgain ranExit ranFirstAgain ranFirstExit
    sameAgain sameExit ok okFirst nextPlain leaves leavesFirst counts testAgain testExit passes
    holdsAgain holdsExit
  exact Reaches.counted of memory plain active ranAgain ranExit ranFirstAgain ranFirstExit sameAgain
    sameExit ok okFirst nextPlain leaves leavesFirst counts testAgain testExit holdsAgain holdsExit

theorem counter_expected : CounterExpected :=
  fun _ _ _ env k wf counts => iterate_counter wf counts env k

open Recurrence

theorem closed_form_expected : ClosedFormExpected :=
  fun _ S a b f N step => semiring_closed_form_upto S a b (f 0) f N rfl step

theorem accumulator_expected : AccumulatorExpected :=
  fun _ O b f N step => unrescaled_closed_form_upto O b (f 0) f N rfl step

theorem guarded_step_expected : GuardedStepExpected :=
  fun _ S p _ a b x => semiring_guarded_step S p a b x

theorem composed_step_expected : ComposedStepExpected :=
  fun _ S a₁ b₁ a₂ b₂ x => semiring_compose_step S a₁ b₁ a₂ b₂ x

theorem first_pass_expected : FirstPassExpected :=
  fun _ S a b f N step => semiring_peel_first S a b f N step

theorem last_write_expected : LastWriteExpected := by
  intro V b f N step
  refine lastWrite_disjoint_hit b (f 0) f N rfl fun k lt => ?_
  rw [step k lt]
  cases b k <;> rfl

theorem stratified_expected : StratifiedExpected :=
  fun _ sys N horizon st initial step i k le => sys.stratified_dag_sound N horizon st initial step i k le

theorem online_softmax_expected : OnlineSoftmaxExpected :=
  fun m block d N shift initial step => online_softmax_closed_form m block d N shift initial step

theorem rescaling_expected : RescalingExpected := by
  intro S sum product m lo hi le
  have one : S.one = (1 : ℝ) := by simpa [product] using S.one_mul 1
  rw [← exp_rescaling_telescope m lo hi le]
  clear le
  induction hi with
  | zero => exact one
  | succ k ih => simp only [prodDown, ih, one, product, realSumProd]

theorem ring_counter_expected : RingCounterExpected :=
  fun S positive step s next => modRing_counter_closed S positive step (s 0) s rfl next

theorem ring_phase_expected : RingPhaseExpected :=
  fun S positive step s phase next flip =>
    ring_phase_closed S positive step (s 0) (phase 0) s phase rfl next rfl flip

theorem alternating_phase_expected : AlternatingPhaseExpected :=
  fun phase flip => append_kv_phase_closed (phase 0) phase rfl flip

theorem semirings_expected : SemiringsExpected :=
  ⟨⟨realSumProd, rfl, rfl⟩, ⟨intSumProd, rfl, rfl⟩, ⟨maxPlus, rfl, rfl⟩, ⟨minPlus, rfl, rfl⟩,
    ⟨boolXorAnd, rfl, rfl⟩, ⟨boolOrAnd, rfl, rfl⟩, ⟨boolAndOr, rfl, rfl⟩,
    fun n positive => ⟨modRing n positive, fun _ _ => rfl, fun _ _ => rfl⟩⟩

theorem loop_closed_form_expected : LoopClosedFormExpected := by
  intro Group waves P program access g i head env ops n r system observe body horizon initial step
  have closed := Reaches.loop_closed n body system horizon observe initial step
  exact ⟨closed.1, fun j => closed.2 j n (Nat.le_refl n)⟩

end AMDGPU.Symbolic.Contracts
