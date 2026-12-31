import AMDGPU.Reconstruct.CertifiedSpec

/-! Expected statements for programs whose waves store to the same global cells.

PTX separates two questions. `SCTARace` reports two agents that are about to write overlapping
bytes, also in global memory. The certificates do not use it for global memory. They ask that stores
which overlap have the same address and width (`GridOneWriter`) and that nobody reads the cells
(`GridReadsSeeInitial`), and conclude that a cell ends with the value of one of its writers
(`sgrid_finished_finalMem_sound`). The statements here follow that. `Machine.Race` still reports
these stores, `Machine.Correct` still excludes them, and `Machine.CorrectWith` names the races that
are left.

The model lets a store of 1, 2 or 4 bytes at an aligned address land as one write. LLVM compiles a
`monotonic` atomic store to one `buffer/global/flat_store`, which at `singlethread` and `wavefront`
scope is the plain store and at wider scopes also sets `sc0` or `sc1`. That a plain store between
waves does not tear is an assumption, recorded in `docs/amdgpu/evidence/memory-model.md`. -/

namespace AMDGPU.Plan

/-- If every wave stores either to its own bytes or to a listed shared cell, then every execution is
free of faults, makes progress and ends within the bound. The only conflicts are stores to one
shared cell. Such a cell ends with the value of one of its writers, and every other byte as planned.
-/
def SharedCellsExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (P : Plan Group waves)
    (C : Cells Group waves) (program : Program) (access : Access) (start : Machine Group waves)
    (path : Path Group waves), (∀ g interval byte, ¬C.mixed g interval byte) →
    (∀ g interval byte, C.joint g interval byte = none) →
    P.ValidWith C program access start path →
    ∃ bound, start.CorrectWith program access (C.cell · ≠ none) (P.Outcome C) bound

/-- A plan with one writer for each byte gives one final memory and excludes every race. -/
def SingleWriterExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (P : Plan Group waves)
    (program : Program) (access : Access) (start : Machine Group waves) (path : Path Group waves),
    P.Valid program access start path → ∃ bound, start.Correct program access P.globalEnd bound

/-- Without shared bytes and with one final memory, `CorrectWith` is `Correct`. -/
def CorrectWithExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (access : Access)
    (start : Machine Group waves) (final : Memory) (bound : Nat),
    start.CorrectWith program access (fun _ => False) (· = final) bound ↔
      start.Correct program access final bound

/-- Two waves that store 0 and 1 to one word are covered. The race is reached, and both values are
possible, so no single final memory is correct. -/
def EitherWriterExpected : Prop :=
  ∃ (program : Program) (access : Access) (start : Machine Unit 2),
    (∃ bound, start.CorrectWith program access (· < 4)
      (fun final => final.read 0 = 0 ∨ final.read 0 = 1) bound) ∧
    (∃ m, Machine.Reachable program start m ∧ m.Race) ∧
    (∀ value ∈ [(0 : Word), 1], ∃ m, Machine.Reachable program start m ∧ m.Finished ∧
      m.global.read 0 = value)

end AMDGPU.Plan
