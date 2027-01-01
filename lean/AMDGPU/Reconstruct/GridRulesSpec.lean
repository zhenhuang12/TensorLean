import AMDGPU.Lowering.Instr.FairRowSpec
import AMDGPU.Reconstruct.ClaimSpec
import AMDGPU.Reconstruct.CtaRulesSpec
import AMDGPU.Reconstruct.FailureSpec
import AMDGPU.Reconstruct.MulticastSpec
import AMDGPU.Reconstruct.PipelineCodeSpec

/-! Expected statements for `GridStep`, `Structured/CTAStep` and `Structured/GridStep`.

The machine has all workgroups of a launch in one state with one global memory, as `GridConfig` does. AMD code is decoded from the program,
so there is no structured form of it. What the structured files add are deadlock freedom and its consequences.

gfx942 and gfx950 cannot cancel the launch of a workgroup. The rule `GridStep.clc` gives each cluster that has not started to at most one
request. An atomic counter does the same: the number that it hands out names a cluster, and the program runs the work of a
cluster only for the claim that got its number. `LaunchPhase.canceled` is then a number that was handed out. The canceled workgroup itself does start on AMD, see `ClaimSpec`. With `multicast` one
workgroup asks for its cluster, and the answer goes to all others through global memory. These statements are not those of PTX, see `machine-rows.md`. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

/-- `GridStep`, `GridGoesWrong` and `GridStuck`. -/
structure GridStepRow (Group : Type) [DecidableEq Group] (waves : Nat) : Prop where
  /-- `GridStep.cta`: a step belongs to one workgroup. The LDS and the waves of all others stay. -/
  steps : Machine.AgentExpected
  own : Machine.LocalityExpected
  /-- `GridConfig.global`: which values the workgroups see in the memory that they share. -/
  stale : Machine.StaleExpected
  ownStore : Machine.OwnStoreExpected
  early : Machine.EarlyExpected
  atomics : Machine.AtomicOrderExpected
  /-- `GridStep.clc`: a claim is one atomic step that hands out the old number. No two claims get one cluster, and the claims take all. -/
  claim : AtomRowExpected Group waves
  /-- The code of `try_cancel`, with the answer and the arrival, and what `query_cancel` reads from the answer. -/
  request : TryCancelExpected Group waves
  answer : AnswerExpected
  multicast : MulticastExpected Group waves
  claims : ClaimsExpected Group waves
  /-- After `2 ^ 32` claims the numbers start again, so the bound of `claims` is that of the code. -/
  wrap : ClaimsWrapExpected Group waves
  /-- `LaunchPhase`: whatever PTX cancels, the work of each cluster is done once, and the claims do the same work. -/
  canceling : CancelingWorkExpected
  extremes : CancelingExtremesExpected
  claimed : ClaimedWorkExpected Group waves
  /-- `Launch.clcResponse`: the first workgroup of the cluster with a number. -/
  response : ClusterNumberExpected
  /-- `GridGoesWrong`: without races outstanding operations do not conflict, and neither do the next ones. -/
  conflict : Machine.ConflictExpected
  /-- `GridStuck`: there is always a step before all waves have ended. -/
  notStuck : Machine.NoStuckExpected

/-- `Structured/CTAStep` and `Structured/GridStep`: deadlock freedom. -/
structure DeadlockRow (Group : Type) [DecidableEq Group] (waves : Nat) : Prop where
  /-- `SCTADeadlockFree.not_stuck` -/
  stops : Machine.DeadlockExpected
  notStuck : Machine.NoStuckExpected
  /-- `SCTADeadlockFree` and `SGridDeadlockFree` of a program with a certificate. -/
  certified : Machine.TerminationExpected
  /-- Of a program that waits by polling, with a plan for its counters. The waves may be in several workgroups. -/
  polled : DeadlockFreeExpected
  ends : EndsExpected
  /-- Without a plan a fair execution ends or comes to a deadlock that lasts. -/
  rules : StepRulesExpected
  /-- `Stmt`: an instruction sequence comes to its end, and a loop leaves when its condition says so. -/
  sequence : FairReachesExpected Group waves
  loop : FairLoopExpected Group waves
  /-- Programs that poll exist for all lists of arrivals and waits. -/
  code : CodeExpected
  ready : ReadyExpected

def GridStepExpected : Prop := ∀ (Group : Type) [DecidableEq Group] (waves : Nat), GridStepRow Group waves
def StructuredCtaExpected : Prop := ∀ (Group : Type) [DecidableEq Group] (waves : Nat), CtaStepRow Group waves ∧ DeadlockRow Group waves
def StructuredGridExpected : Prop := ∀ (Group : Type) [DecidableEq Group] (waves : Nat), GridStepRow Group waves ∧ DeadlockRow Group waves

end AMDGPU.Pipeline
