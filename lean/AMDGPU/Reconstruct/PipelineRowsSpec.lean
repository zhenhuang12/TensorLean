import AMDGPU.Reconstruct.PipelineCopySpec

/-! Expected statements for `DlfDrf/FwdPipe2D`, `DlfDrf/MqaPipeModel` and `DlfDrf/Mqa2LoopModel`.

Each PTX file proves for one pipeline, with any number of turns, the six conditions of the schedule, deadlock freedom and termination.
The statements here give the same for the pipeline of that shape, with any number of waves on each side. They go on to the
machine: code that polls the counters and copies tiles with all 64 lanes ends in every fair execution, never has a race, and passes the tiles
on unchanged. Programs of this kind exist. -/

namespace AMDGPU.Pipeline

structure PipelineRow {ι : Type} [Fintype ι] [DecidableEq ι] (S : Streams ι) : Prop where
  /-- `Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`, `NoCircularWait` and `WellNumbered`. -/
  conditions : S.program.model.Scheduled S.program.plan
  /-- `SyncModel.DeadlockFree` -/
  deadlockFree : ∀ s, S.program.model.Reachable s → ¬S.program.model.Finished s → ∃ i, S.program.model.Enabled i s
  /-- `SyncModel.Terminates` -/
  terminates : ∀ run, S.program.model.Run run → S.program.model.Fair run → ∃ n, ∀ k, n ≤ k → S.program.model.Finished (run k)
  /-- No item is taken before it was filled, and no slot is filled again while it is in use. -/
  slots : ∃ rank : ι → Job → Nat, S.program.Ordered rank
  machine : TilesPass S
  exist : TilesRun S

/-- `fwd2D_six_conditions`, `fwd2D_deadlockFree`, `fwd2D_terminates`: `T` tiles of `N` blocks. The rings are used as often as in
`fwd2DPhases`. -/
def FwdPipe2DExpected : Prop :=
  ∀ P C T N, 0 < P → 0 < C → 0 < N → PipelineRow (hopper P C T N) ∧
    (List.range 6).map (hopper P C T N).total = [T, T * N, T * N, T * (N - 1), T * N, T]

/-- `MqaPipeModel`: `T` tasks for `G` groups, with a new query wherever `change` says so. -/
def MqaPipeModelExpected : Prop :=
  ∀ G C T change, 0 < G → 0 < C → PipelineRow (queries G C T change) ∧
    (queries G C T change).total 0 = Nat.count (change ·) T ∧ ∀ g, (queries G C T change).total (g + 1) = T

/-- `Mqa2LoopModel`: `N` queries, and `K i` blocks for query `i`. The turns are those of the two loops. -/
def Mqa2LoopModelExpected : Prop :=
  (∀ C N K, 0 < C → PipelineRow (nested C N K) ∧ (nested C N K).total 0 = N ∧ (nested C N K).total 1 = inner K N) ∧ NestExpected

end AMDGPU.Pipeline
