import AMDGPU.Lowering.Instr.WarpBarrierSpec

/-! Expected statements for the work that `clusterlaunchcontrol.try_cancel` hands out.

On NVIDIA, a cluster that has not started can be canceled, and then the workgroup that asked does its work. AMD has no
instruction that cancels a launch. Every workgroup starts, claims numbers from a counter until it gets one that names no
cluster, and does the work of the clusters that it got.

What an observer can tell apart: a canceled cluster of PTX runs no instruction, while the workgroup on AMD in its place starts, takes
at least one number, and has to end before the dispatch ends. What the two have in common: the work of each cluster is done exactly
once. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

inductive LaunchState | waiting | started | canceled
  deriving DecidableEq

/-- The launch of a grid of PTX, after `GridStep.cta` and `GridStep.clc`. `work` has a pair `(runner, cluster)` for each cluster whose
work was taken on. A request that fails changes nothing. -/
inductive CancelingLaunch (clusters : Nat) : (Nat → LaunchState) → List (Nat × Nat) → Prop
  | launch : CancelingLaunch clusters (fun _ => .waiting) []
  | start {state work} (before : CancelingLaunch clusters state work) (cluster : Nat) (inside : cluster < clusters)
      (waiting : state cluster = .waiting) :
      CancelingLaunch clusters (Function.update state cluster .started) (work ++ [(cluster, cluster)])
  | cancel {state work} (before : CancelingLaunch clusters state work) (runner victim : Nat) (inside : victim < clusters)
      (running : state runner = .started) (waiting : state victim = .waiting) :
      CancelingLaunch clusters (Function.update state victim .canceled) (work ++ [(runner, victim)])

/-- `Claims` with the wave that made each claim. The step is the completion of its atomic operation. -/
inductive ClaimsBy (program : Program) (place : Nat) : List ((Group × Fin waves) × Nat) → Machine Group waves → Prop
  | start {m} (zero : counter m place = 0) : ClaimsBy program place [] m
  | other {claims m m'} (before : ClaimsBy program place claims m) (step : m.Step program m') (same : counter m' place = counter m place) :
      ClaimsBy program place claims m'
  | claim {claims m m'} (before : ClaimsBy program place claims m) (wave : Group × Fin waves) (agent : Machine.Agent Group waves)
      (completes : agent = .vm wave.1 wave.2 ∨ ∃ before, agent = .flat wave.1 wave.2 before)
      (acts : agent.Acts program m m') (next : counter m' place = (counter m place + 1) % 2 ^ 32) :
      ClaimsBy program place (claims ++ [(wave, counter m place)]) m'

/-- A wave makes no claim after it got a number that names no cluster. -/
def StopsClaiming (clusters : Nat) (claims : List ((Group × Fin waves) × Nat)) : Prop :=
  claims.Pairwise fun first later => first.1 = later.1 → first.2 < clusters

/-- The clusters whose work the claims took on. -/
def workOf (clusters : Nat) (claims : List ((Group × Fin waves) × Nat)) : List Nat :=
  (claims.map Prod.snd).filter (· < clusters)

/-- In PTX, once no cluster waits, each cluster was taken on once, by itself if it started and by another if it was canceled.
Until then, exactly the clusters that no longer wait were taken on. -/
def CancelingWorkExpected : Prop :=
  ∀ (clusters : Nat) (state : Nat → LaunchState) (work : List (Nat × Nat)), CancelingLaunch clusters state work →
    (work.map Prod.snd).Nodup ∧
      (∀ cluster, cluster ∈ work.map Prod.snd ↔ cluster < clusters ∧ state cluster ≠ .waiting) ∧
      (∀ cluster, state cluster = .started ↔ (cluster, cluster) ∈ work) ∧
      ((∀ cluster < clusters, state cluster ≠ .waiting) → (work.map Prod.snd).Perm (List.range clusters))

/-- At any time, the claims on AMD took on the first clusters, each once, and a number that names no cluster comes only after all of them.
Once each claimer got such a number, the work is that of PTX, whatever PTX cancels, with the same total. Each claimer then made exactly one claim in vain.
The bound keeps the counter from wrapping. -/
def ClaimedWorkExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (place clusters : Nat) (claimers : List (Group × Fin waves)), claimers.Nodup →
    clusters + claimers.length < 2 ^ 32 →
    ∀ (claims : List ((Group × Fin waves) × Nat)) (m : Machine Group waves), ClaimsBy program place claims m →
      StopsClaiming clusters claims → (∀ claim ∈ claims, claim.1 ∈ claimers) →
      Claims program place (claims.map Prod.snd) m ∧
      workOf clusters claims = List.range (min claims.length clusters) ∧
      claims.length ≤ clusters + claimers.length ∧
      (claimers ≠ [] → (∀ wave ∈ claimers, ∃ number, (wave, number) ∈ claims ∧ clusters ≤ number) →
        claims.length = clusters + claimers.length ∧
        (∀ wave ∈ claimers, (claims.filter fun claim => claim.1 = wave ∧ clusters ≤ claim.2).length = 1) ∧
        ∀ (state : Nat → LaunchState) (work : List (Nat × Nat)), CancelingLaunch clusters state work →
          (∀ cluster < clusters, state cluster ≠ .waiting) →
          (workOf clusters claims).Perm (work.map Prod.snd) ∧ (workOf clusters claims).length = work.length)

/-- Both kinds of launch exist for every number of clusters: PTX may let every cluster start, or let the first cancel all others. The
last sees `clusters - 1` launches canceled, which on AMD start and find nothing left. -/
def CancelingExtremesExpected : Prop :=
  ∀ clusters, 0 < clusters →
    (∃ state, CancelingLaunch clusters state ((List.range clusters).map fun cluster => (cluster, cluster))) ∧
      ∃ state, CancelingLaunch clusters state ((List.range clusters).map fun cluster => (0, cluster)) ∧
        ∀ cluster < clusters, state cluster = if cluster = 0 then .started else .canceled

end AMDGPU.Pipeline
