import AMDGPU.Lowering.Instr.ArriveRowSpec

/-!
`barrier.sync id, count` and `barrier.arrive id, count` with a fixed thread count for each barrier. The ISA has no numbered
barrier. Each of the 16 has a word of LDS, used as the barrier of `PhaseSpec` with `count / 32` expected arrivals. A warp
arrives by `ArriveRowExpected` with one active lane for each warp of the wave, which `elect.sync` picks. The lanes of
`barrier.sync` then repeat `testCode` with the parity of the round in which they arrived.
-/

namespace AMDGPU.Lowering.Rows

/-- A round of a barrier with the fields of `PtxSem.Semantics.BarRound`: the warps that have arrived, also twice, and the
thread count. -/
structure BarRound where
  warps : List Nat := []
  count : Nat

/-- The round is complete, as in `CTAConfig.barDone`. -/
def BarRound.done (round : BarRound) : Bool := !round.warps.isEmpty && decide (round.count ≤ 32 * round.warps.length)

/-- A warp arrives. A complete round is reset at once, as `CTAConfig.releaseBar` does before the next arrival. The number
counts the rounds that have ended. -/
def BarRound.arrive (state : Nat × BarRound) (warp : Nat) : Nat × BarRound :=
  let next : BarRound := { state.2 with warps := state.2.warps ++ [warp] }
  if next.done then (state.1 + 1, { next with warps := [] }) else (state.1, next)

/-- The barrier word stands for the round. -/
structure Stands (state : Nat × BarRound) (p : Phase) : Prop where
  number : p.number = state.1
  expected : 32 * p.expected = state.2.count
  pending : p.pending + state.2.warps.length = p.expected
  tx : p.tx = 0
  valid : p.Valid

/-- For every thread count that PTX accepts and an mbarrier can hold: the fresh word is the empty first round, an arrival
of a warp is one arrival at the word, and a lane that arrived in round `number` sees `complete` only after that round
has ended. -/
def NamedBarrierExpected : Prop :=
  (∀ count, 0 < count → count % 32 = 0 → count ≤ 32 * (2 ^ 20 - 1) →
    Stands (0, { count }) (Phase.init (count / 32))) ∧
  (∀ state p warp, Stands state p → Stands (BarRound.arrive state warp) (p.arrive 1)) ∧
  ∀ state p number, Stands state p → number ≤ state.1 → p.complete number = true → number < state.1

/-- The arrivals of several warps in turn, and the word that `DS_INC_U32` leaves for them. -/
def NamedArrivalsExpected : Prop :=
  ∀ (warps : List Nat) (state : Nat × BarRound) (p : Phase), Stands state p →
    Stands (warps.foldl BarRound.arrive state) (p.arrivals warps.length)

end AMDGPU.Lowering.Rows
