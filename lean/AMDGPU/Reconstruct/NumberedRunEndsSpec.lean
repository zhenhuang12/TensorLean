import AMDGPU.Reconstruct.NumberedRunSpec

/-! Expected statement that runs of barriers without a thread count exist which end, and that they meet the premises of `NumberedRunExpected`. -/

namespace AMDGPU.Lowering.Rows

/-- A program for a workgroup with two waves, each with two warps. Each wave runs `barrier.sync` of a first barrier for its two warps, `barrier.sync` of a second
one, the code for the end of both warps for both barriers, and `s_endpgm`. The words of the first barrier begin at byte 0 and those of the second at byte 16.

Every run from the start is a run of each barrier. In every fair run each wave is at some time at the beginning of each `barrier.sync`, and from some step on
all waves have ended and no step is possible. There is a fair run. -/
def NumberedRunEndsExpected : Prop :=
  ∃ (program : Program) (start : Machine Unit 2), start.Launched ∧
    (∃ run : Nat → Machine Unit 2, run 0 = start ∧ Machine.Trace program run ∧ Machine.Fair program run) ∧
    ∀ run : Nat → Machine Unit 2, run 0 = start → Machine.Trace program run → ∃ site : Nat → Fin 2,
      (∀ wave < 2, (site (2 * wave)).val = wave ∧ (site (2 * wave + 1)).val = wave) ∧
      (∀ barrier < 2, NumberedRun program run () (16 * barrier) 4 site) ∧
      (Machine.Fair program run →
        (∀ barrier < 2, ∀ wave < 2, ∃ (c : WarpRegs) (from' pc middle top stop : Nat) (lane : Fin 64), c.At (16 * barrier) ∧
          PlacedAt program pc (c.arrive 4 (2 * wave)) middle ∧ PlacedAt program middle (c.arrive 4 (2 * wave + 1)) top ∧
          c.Waits program (List.range 4) top stop ∧ Rests () (site (2 * wave)) pc (run from') ∧
          c.toWordRegs.Ready ((run from').wave () (site (2 * wave))).regs lane) ∧
        ∃ last, ∀ n, last ≤ n → run n = run last ∧ (run n).Finished ∧ ∀ m, ¬(run n).Step program m)

end AMDGPU.Lowering.Rows
