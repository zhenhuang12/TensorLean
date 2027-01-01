import AMDGPU.Reconstruct.PipelineCopySpec

/-! Expected statements for `DlfDrf/FwdPipe2D`, `DlfDrf/MqaPipeModel` and `DlfDrf/Mqa2LoopModel`.

Each PTX file proves for one pipeline, with any number of turns, the six conditions of the schedule, deadlock freedom and termination.
The statements here give the same for the pipeline of that shape, with any number of waves on each side. They go on to the
machine: code that polls the counters and copies tiles with all 64 lanes ends in every fair execution, never has a race, and passes the tiles
on unchanged. Programs of this kind exist. -/

namespace AMDGPU.Pipeline

structure PipelineRow {ι : Type} [Fintype ι] [DecidableEq ι] (S : Streams ι) : Prop where
  /-- `Exact`, `Enough`, `NoEarlyArrival`, `NoLapping` and `NoCircularWait`. -/
  conditions : S.program.model.Scheduled S.program.plan
  numbered : S.program.model.WellNumbered S.program.plan
  /-- `SyncModel.DeadlockFree` -/
  deadlockFree : ∀ s, S.program.model.Reachable s → ¬S.program.model.Finished s → ∃ i, S.program.model.Enabled i s
  /-- `SyncModel.Terminates`, where every step is an action. -/
  bounded : ∀ (run : Nat → State ι) (n : Nat), run 0 = .start ι → (∀ k < n, ∃ i, S.program.model.StepBy i (run k) (run (k + 1))) → n ≤ ∑ i, (S.program.model.prog i).length
  /-- The same where a wave may also look at a phase in vain. -/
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

/-- The sizes of the PTX kernel: 384 threads are 6 waves, 2 that load and 2 in each of the groups that compute. The tiles of each ring may have any
size up to `P` pieces. With one piece, counters and slots take 18944 bytes of LDS. For every number of tiles that memory has room for, a program
moves all of them. -/
def FwdPipe2DDeliversExpected : Prop :=
  Nonempty (Fin 2 ⊕ Fin 2 × Fin 2 ≃ Unit × Fin 6) ∧ ∀ T N parts P, 0 < N → (∀ r < 6, parts r ≤ P) → P ≤ 2 ^ 17 → T * N * P ≤ 2 ^ 48 → ∀ (site : Fin 2 ⊕ Fin 2 × Fin 2 ≃ Unit × Fin 6) content,
    Delivers (hopper 2 2 T N) site (packed (hopper 2 2 T N) parts 2 (T * N) P 512 0) content

/-- `MqaPipeModel`: `T` tasks for `G` groups, with a new query wherever `change` says so. If one starts at the first task, as in the PTX model, every
task has a query. -/
def MqaPipeModelExpected : Prop :=
  ∀ G C T change, 0 < G → 0 < C → PipelineRow (queries G C T change) ∧
    (queries G C T change).total 0 = Nat.count (change ·) T ∧ (∀ g, (queries G C T change).total (g + 1) = T) ∧
    (change 0 = true → ∀ s < T, 0 < Nat.count (change ·) (s + 1))

/-- Four groups of 2 waves, and a wave that loads for each. With tiles of one piece, counters and slots take 46592 bytes of LDS. -/
def MqaPipeModelDeliversExpected : Prop :=
  Nonempty (Fin 4 ⊕ Fin 4 × Fin 2 ≃ Unit × Fin 12) ∧ ∀ T change parts P, (∀ r < 5, parts r ≤ P) → P ≤ 2 ^ 16 → T * P ≤ 2 ^ 46 → ∀ (site : Fin 4 ⊕ Fin 4 × Fin 2 ≃ Unit × Fin 12) content,
    Delivers (queries 4 2 T change) site (packed (queries 4 2 T change) parts 3 T P 512 0) content

/-- `Mqa2LoopModel`: `N` queries, and `K i` blocks for query `i`. The turns are those of the two loops. -/
def Mqa2LoopModelExpected : Prop :=
  (∀ C N K, 0 < C → PipelineRow (nested C N K) ∧ (nested C N K).total 0 = N ∧ (nested C N K).total 1 = inner K N) ∧ NestExpected

/-- One wave that loads and 2 that compute. With tiles of one piece, counters and slots take 4864 bytes
of LDS. Queries without blocks are included, and so is no
query at all. -/
def Mqa2LoopModelDeliversExpected : Prop :=
  Nonempty (Option (Fin 2) ≃ Unit × Fin 3) ∧ ∀ N K M parts P, N ≤ M → inner K N ≤ M → (∀ r < 2, parts r ≤ P) → P ≤ 2 ^ 19 → M * P ≤ 2 ^ 51 → ∀ (site : Option (Fin 2) ≃ Unit × Fin 3) content,
    Delivers (nested 2 N K) site (packed (nested 2 N K) parts 3 M P 256 0) content

end AMDGPU.Pipeline
