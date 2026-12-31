import AMDGPU.Semantics.MachineRun

/-!
Expected statements for the memory a correct launch touches. They cover the machine-level
obligations of `Reconstruct/FootprintCert.lean` (`sgrid_footprint_and_frame_sound`) and
`Reconstruct/GridBridge.lean` (`sgrid_finished_frame_tight`, `sgrid_post_and_frame_at_launch`).
The binding of `readable` and `writable` to the tensors of a specification belongs to the lowering.
-/

namespace AMDGPU.Machine

/-- Every operation a correct launch ever has outstanding is aligned, inside LDS, and inside the
readable and writable bytes. -/
def FootprintExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (access : Access)
    (start m : Machine Group waves) (final : Memory) (bound : Nat), start.Launched →
    start.Correct program access final bound → Reachable program start m →
    ∀ g i, ∀ op ∈ (m.wave g i).outstanding, op.Allowed access

/-- Bytes outside the writable ones keep their value in every reachable state and in the final
memory, and so do LDS bytes past the allocation. -/
def FrameExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (access : Access)
    (start m : Machine Group waves) (final : Memory) (bound : Nat), start.Launched →
    start.Correct program access final bound → Reachable program start m →
    (∀ byte, ¬access.writable byte → m.global byte = start.global byte ∧
      final byte = start.global byte) ∧
    ∀ g byte, access.ldsBytes ≤ byte → m.lds g byte = start.lds g byte

/-- A byte that changed was written by an operation that some wave had outstanding on the way, in LDS
by a wave of the same workgroup. This holds for every program and gives the tight frame: memory
between written words is kept even where the launch allows writing. -/
def ChangedExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program)
    (start m : Machine Group waves), Reachable program start m → ∀ g space byte,
    m.memory g space byte ≠ start.memory g space byte →
    ∃ before, Reachable program start before ∧ ∃ h i, (space = .lds → h = g) ∧
      ∃ op ∈ (before.wave h i).outstanding, op.WritesAt space byte

/-- The planned final memory satisfies a postcondition exactly when every finished execution does.
Some execution finishes, so neither side is vacuous. -/
def PostExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (access : Access)
    (start : Machine Group waves) (final : Memory) (bound : Nat) (post : Memory → Prop),
    start.Correct program access final bound →
    (∃ m, Reachable program start m ∧ m.Finished) ∧
    (post final ↔ ∀ m, Reachable program start m → m.Finished → post m.global)

/-- The final memory of a correct launch is unique. -/
def FinalUniqueExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (access : Access)
    (start : Machine Group waves) (first second : Memory) (bound bound' : Nat),
    start.Correct program access first bound → start.Correct program access second bound' →
    first = second

end AMDGPU.Machine
