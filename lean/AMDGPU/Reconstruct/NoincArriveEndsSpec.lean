import AMDGPU.Lowering.Instr.AnnouncedRunSpec
import AMDGPU.Semantics.MachineSpec

/-! Expected statement that runs of `cp.async.mbarrier.arrive.noinc` exist which end, and that they meet the premises of `NoincArriveExpected`. -/

namespace AMDGPU.Lowering.Rows

/-- A program for one wave with one active lane: the arrival, and then `s_endpgm`. A phase has 2 arrivals. At the start one of them is done by
`arrive.expect_tx`, and the copy that it announces is not done. In every fair run all waves have ended from some step on, and no step is possible. There is a fair run. -/
def NoincArriveEndsExpected : Prop :=
  ∃ (program : Program) (start : Machine Unit 1) (limit addr stop : Nat) (p q : Phase) (asked : List Nat),
    let r := (start.wave () 0).regs
    start.Launched ∧ PlacedAt program 0 (arriveCode none limit addr) stop ∧ Rests () 0 0 start ∧
    (∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr limit)[lane] = phaseLimit p.expected ∧ ((r.vgpr addr)[lane]).toNat = 0) ∧
    Deferred p q asked ∧ asked ≠ [] ∧ 0 < activeCount r ∧ (∀ k < activeCount r, 0 < (p.arrivals k).pending) ∧ ((start.lds ()).read 0).toNat = q.word ∧
    (∃ run : Nat → Machine Unit 1, run 0 = start ∧ Machine.Trace program run ∧ Machine.Fair program run) ∧
    ∀ run : Nat → Machine Unit 1, run 0 = start → Machine.Trace program run → Machine.Fair program run →
      ∃ last, ∀ n, last ≤ n → run n = run last ∧ (run n).Finished ∧ ∀ m, ¬(run n).Step program m

end AMDGPU.Lowering.Rows
