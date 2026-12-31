import AMDGPU.Lowering.Instr.NamedBarrierSpec
import AMDGPU.Lowering.Instr.PollSpec

/-!
`barrier.sync id` and `barrier.arrive id` without a thread count, and the numbers that replace
`clusterlaunchcontrol.try_cancel`.

A barrier without a count waits for every warp that has not ended, and warps may end at any time. Each barrier has one word
of LDS for each warp, which only that warp writes. It is the number of rounds in which the warp has arrived, and all ones once the
warp has ended. A warp that arrives reads the words of all warps with `ds_read_b32`, one for each lane, and compares.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- The barrier of PTX: the number of rounds that have ended, the warps that arrived since, and the warps that have ended. -/
structure WarpRound where
  number : Nat := 0
  arrived : List Nat := []
  ended : List Nat := []

/-- Some warp has arrived, and so has every warp that has not ended, as in `CTAConfig.barDone` without a count. -/
def WarpRound.Done (warps : Nat) (round : WarpRound) : Prop :=
  round.arrived ≠ [] ∧ ∀ warp < warps, warp ∈ round.ended ∨ warp ∈ round.arrived

/-- A complete round is reset, as in `CTAConfig.releaseBar`. -/
noncomputable def WarpRound.settle (warps : Nat) (round : WarpRound) : WarpRound :=
  open Classical in if round.Done warps then { round with number := round.number + 1, arrived := [] } else round

noncomputable def WarpRound.arrive (warps : Nat) (round : WarpRound) (warp : Nat) : WarpRound :=
  WarpRound.settle warps { round with arrived := round.arrived ++ [warp] }

noncomputable def WarpRound.exit (warps : Nat) (round : WarpRound) (warp : Nat) : WarpRound :=
  WarpRound.settle warps { round with ended := round.ended ++ [warp] }

/-- The word of a warp that has ended. -/
def endedWord : Nat := 2 ^ 32 - 1

/-- What a warp writes when it arrives. If the round of its last arrival is still open, it has arrived in this round before, and
arriving twice changes nothing. -/
def arriveWord (warps : Nat) (words : Nat → Nat) (warp : Nat) : Nat :=
  if ∀ other < warps, words warp ≤ words other then words warp + 1 else words warp

/-- The words stand for the barrier. -/
structure WordsStand (warps : Nat) (round : WarpRound) (words : Nat → Nat) : Prop where
  live : ∀ warp < warps, warp ∉ round.ended → words warp = if warp ∈ round.arrived then round.number + 1 else round.number
  ended : ∀ warp < warps, warp ∈ round.ended → words warp = endedWord
  opened : ¬round.Done warps

/-- With fewer than `2 ^ 32 - 2` rounds. The initial words are 0. An arrival and the end of a warp each write its own word. A warp
that arrived and then has the word `mine` finds all words at least that high exactly when the round of its arrival has
ended. The word of a live warp fits a register and is never the word of an ended one. -/
def WarpBarrierExpected : Prop :=
  ∀ (warps : Nat), 0 < warps →
    WordsStand warps {} (fun _ => 0) ∧
    ∀ (round : WarpRound) (words : Nat → Nat), WordsStand warps round words → round.number + 2 < endedWord →
      ∀ warp < warps, warp ∉ round.ended →
        WordsStand warps (round.arrive warps warp) (Function.update words warp (arriveWord warps words warp)) ∧
        WordsStand warps (round.exit warps warp) (Function.update words warp endedWord) ∧
        (arriveWord warps words warp = round.number + 1 ∧ arriveWord warps words warp + 1 < endedWord) ∧
        ∀ ticket ≤ round.number + 1, 0 < ticket → (ticket = round.number + 1 → round.arrived ≠ []) →
          ((∀ other < warps, ticket ≤ words other) ↔ ticket ≤ round.number)

/-- Numbers handed out by a counter in global memory. A step that is no claim leaves the counter alone. A claim is the atomic
`+ 1` of one lane, which `ArriveExpected` shows to be a single step, and it hands out the old value. -/
inductive Claims (program : Program) (place : Nat) : List Nat → Machine Group waves → Prop
  | start {m} (zero : counter m place = 0) : Claims program place [] m
  | other {handed m m'} (before : Claims program place handed m) (step : m.Step program m') (same : counter m' place = counter m place) :
      Claims program place handed m'
  | claim {handed m m'} (before : Claims program place handed m) (step : m.Step program m')
      (next : counter m' place = (counter m place + 1) % 2 ^ 32) : Claims program place (handed ++ [counter m place]) m'

/-- Before the counter wraps, the numbers handed out are 0, 1, 2 and so on, each once. So each cluster of a grid with `clusters`
clusters goes to at most one claim, and all are taken exactly when that many claims were made. A number of at least
`clusters` is the answer of `try_cancel` that nothing is left. -/
def ClaimsExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (place clusters : Nat) (handed : List Nat) (m : Machine Group waves), Claims program place handed m →
    handed.length < 2 ^ 32 → handed = List.range handed.length ∧ counter m place = handed.length ∧
      ∀ cluster < clusters, handed.count cluster = if cluster < handed.length then 1 else 0

/-- The coordinates of a cluster from its number, `x` first, as `clusterlaunchcontrol.query_cancel.get_first_ctaid` gives them
for clusters of the extents `size`. Different numbers give different clusters. -/
def ClusterNumberExpected : Prop :=
  ∀ (nx ny nz : Nat), 0 < nx → 0 < ny →
    let coordinates (number : Nat) := (number % nx, number / nx % ny, number / nx / ny)
    (∀ number < nx * ny * nz, (coordinates number).1 < nx ∧ (coordinates number).2.1 < ny ∧ (coordinates number).2.2 < nz) ∧
      (∀ a b, coordinates a = coordinates b → a = b) ∧
      ∀ x < nx, ∀ y < ny, ∀ z < nz, x + nx * (y + ny * z) < nx * ny * nz ∧ coordinates (x + nx * (y + ny * z)) = (x, y, z)

end AMDGPU.Lowering.Rows
