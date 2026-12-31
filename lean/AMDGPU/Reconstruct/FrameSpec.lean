import AMDGPU.Semantics.MachineRun

/-!
Expected statements for the memory a correct launch touches. They cover the machine-level
obligations of `Reconstruct/FootprintCert.lean` (`sgrid_footprint_and_frame_sound`) and
`Reconstruct/GridBridge.lean` (`sgrid_finished_frame_tight`). The binding of `readable` and
`writable` to the tensors of a specification belongs to the lowering.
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

/-- The final memory of a correct launch is unique. -/
def FinalUniqueExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (access : Access)
    (start : Machine Group waves) (first second : Memory) (bound bound' : Nat),
    start.Correct program access first bound → start.Correct program access second bound' →
    first = second

end AMDGPU.Machine
