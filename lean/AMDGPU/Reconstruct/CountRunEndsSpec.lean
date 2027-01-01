import AMDGPU.Lowering.Instr.CountRunSpec

/-! Expected statement that runs of `barrier.sync id, count` exist which end, and that they meet the premises of `CountRowExpected`. -/

namespace AMDGPU.Lowering.Rows

/-- A program for a workgroup with two waves, each with one warp. Both run `barrier.sync` with the thread count 64, so with 2 arrivals in a round, and then
`s_endpgm`. The word is at byte 0 and counts modulo 4.

Every run from the start uses the word as the barrier. In every fair run each wave gets behind the row, and from some step on all waves have ended and no step is
possible. There is a fair run. -/
def CountRunEndsExpected : Prop :=
  ∃ (program : Program) (start : Machine Unit 2) (c : CountRegs) (stop : Nat), start.Launched ∧ c.Apart ∧ c.Placed program true 1 0 stop ∧
    (∃ run : Nat → Machine Unit 2, run 0 = start ∧ Machine.Trace program run ∧ Machine.Fair program run) ∧
    ∀ run : Nat → Machine Unit 2, run 0 = start → Machine.Trace program run → CountRun program run () 0 (2 ^ 1 * 2) ∧
      (Machine.Fair program run → (∀ i, ∃ n, Behind run (arrivedIn run () 0 (2 ^ 1 * 2)) () i c true 2 0 stop n) ∧
        ∃ last, ∀ n, last ≤ n → run n = run last ∧ (run n).Finished ∧ ∀ m, ¬(run n).Step program m)

end AMDGPU.Lowering.Rows
