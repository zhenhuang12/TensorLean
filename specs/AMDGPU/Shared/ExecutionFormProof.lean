import AMDGPU.AITER.AttentionGoal
import AMDGPU.AITER.BwdPreprocessSplit
import AMDGPU.Shared.ExecutionForm

/-!
The registered statements have the form of `ExecutionForm`. Those of `_bwd_preprocess` are equivalent to it, except
that `FrameAndFootprint` adds conditions on faults, outstanding operations and the accumulator.
-/

namespace AMDGPU.Shared.ExecutionForm

theorem reachable_iff {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program}
    {start state : Machine Group waves} :
    Machine.Reachable program start state ↔ Relation.ReflTransGen (Machine.Step program) start state := by
  constructor
  · intro reachable
    induction reachable with
    | start => exact .refl
    | step _ step reached => exact reached.tail step
  · intro reached
    induction reached with
    | refl => exact .start
    | tail _ step reachable => exact reachable.step step

/-- Two waves have conflicting operations outstanding, and not as stores of one binary32 number to one LDS cell. -/
def Conflict {Group : Type} {waves : Nat} (m : Machine Group waves) : Prop :=
  ∃ g i h j, (g, i) ≠ (h, j) ∧ ∃ a ∈ (m.wave g i).outstanding, ∃ b ∈ (m.wave h j).outstanding, ∃ space byte,
    (space = .lds → g = h) ∧ a.Conflicts b space byte ∧
      ¬AITER.BwdPreprocess.Shared.Benign a b space byte

section Delta

open AITER.BwdPreprocess.Shared

variable {waves : Nat} (s : Setting waves)

theorem delta_ends : AITER.BwdPreprocess.Shared.Terminates s ↔
    Ends (Machine.Step s.program) s.start Machine.Finished := by
  simp only [AITER.BwdPreprocess.Shared.Terminates, Ends, reachable_iff]

theorem delta_no_conflict : AITER.BwdPreprocess.Shared.DataRaceFree s ↔
    NoConflict (Machine.Step s.program) s.start Conflict Machine.Finished := by
  simp only [AITER.BwdPreprocess.Shared.DataRaceFree, NoConflict, reachable_iff]
  refine forall₂_congr fun m _ => and_congr_left fun _ => ?_
  constructor
  · rintro free ⟨g, i, h, j, apart, a, left, b, right, space, byte, same, conflicts, other⟩
    exact other (free g i h j apart a left b right space byte same conflicts)
  · intro free g i h j apart a left b right space byte same conflicts
    by_contra other
    exact free ⟨g, i, h, j, apart, a, left, b, right, space, byte, same, conflicts, other⟩

theorem delta_keeps (frame : AITER.BwdPreprocess.Shared.FrameAndFootprint s) :
    Keeps (Machine.Step s.program) s.start Machine.Leaves s.launch.Written s.start.global :=
  fun m reached memory leaves => ((frame m (reachable_iff.mpr reached)).2.2 memory leaves).1

end Delta

section Attention

open AITER.AttentionGoal Lowering

variable {S : MemSpec} {program : Program} {L : Dispatch} {before : Memory} {waves : Nat}
  {start : Machine L.Group waves}

theorem attention_ends (terminates : AITER.AttentionGoal.Terminates S program L before waves start) :
    Ends (Machine.Step program) start Machine.Finished :=
  ⟨terminates.1, fun m reached =>
    let ⟨last, more, finished⟩ := terminates.2.2 m (reachable_iff.mpr reached)
    ⟨last, reachable_iff.mp more, finished⟩⟩

theorem attention_keeps (frame : AITER.AttentionGoal.FrameAndFootprint S program L before waves start) :
    Keeps (Machine.Step program) start Machine.Leaves (OutputByte S L before) before :=
  fun m reached => (frame m (reachable_iff.mpr reached)).2

end Attention

end AMDGPU.Shared.ExecutionForm
