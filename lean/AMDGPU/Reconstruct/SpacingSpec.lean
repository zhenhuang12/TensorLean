import AMDGPU.Reconstruct.Plan
import AMDGPU.Semantics.MachineRun
import AMDGPU.Semantics.WaitStates

/-!
Expected statements for software-inserted wait states. The machine model applies only to
executions that respect them. Scheduling does not change what a wave issues, so one check of each
wave's path covers every interleaving.
-/

namespace AMDGPU

/-- An execution together with the instructions one wave has issued. -/
inductive Machine.Issued {Group : Type} [DecidableEq Group] {waves : Nat} (program : Program)
    (start : Machine Group waves) (g : Group) (i : Fin waves) :
    List Instr → Machine Group waves → Prop where
  | start : Issued program start g i [] start
  | issue {list m m' instr size} (before : Issued program start g i list m)
      (fetch : program (m.wave g i).pc = some (instr, size))
      (acts : (Agent.issue g i).Acts program m m') : Issued program start g i (list ++ [instr]) m'
  | other {list m m' agent} (before : Issued program start g i list m)
      (acts : Agent.Acts program m m' agent) (different : agent ≠ .issue g i) :
      Issued program start g i list m'

namespace Plan

/-- `list` holds the instructions along a wave's path. -/
def Path.Lists {Group : Type} {waves : Nat} (path : Path Group waves) (program : Program)
    (g : Group) (i : Fin waves) (list : List Instr) : Prop :=
  list.length = path.length g i ∧
    ∀ n (small : n < list.length), (program (path.point g i n).pc).map Prod.fst = some list[n]

/-- In every execution a wave has issued a prefix of its path. -/
def IssuedExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (P : Plan Group waves)
    (program : Program) (access : Access) (start : Machine Group waves) (path : Path Group waves),
    P.Valid program access start path → ∀ g i whole, path.Lists program g i whole →
    ∀ list m, start.Issued program g i list m → list <+: whole

/-- If each path is well spaced, no execution breaks a required wait state. -/
def SpacingExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (P : Plan Group waves)
    (program : Program) (access : Access) (start : Machine Group waves) (path : Path Group waves),
    P.Valid program access start path → ∀ g i whole, path.Lists program g i whole →
    ∀ target, Instr.wellSpaced target whole = true →
    ∀ list m, start.Issued program g i list m → Instr.wellSpaced target list = true

end Plan

end AMDGPU
