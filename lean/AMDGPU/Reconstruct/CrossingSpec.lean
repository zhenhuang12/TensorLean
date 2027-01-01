import AMDGPU.Reconstruct.LoopedLdsSpec

/-! Expected statements for LDS operations that stay outstanding across barriers, in programs with loops.

`S_BARRIER` waits for no counter, so a kernel with two buffers fills one while it reads the other and waits after the
barrier. Here an operation that is outstanding at a barrier counts as one more access in the interval that follows.
`WalkSpec` checks programs with loops with these accesses. -/

namespace AMDGPU.Timeline

open Symbolic

variable {waves : Nat}

/-- Each operation that is outstanding at a barrier is listed again in the interval after it. An operation from before the
run has no known address and stays as it is, so `parts` refuses it. -/
def crossed (events : List Event) : List Event := events.flatMap fun
  | .unwaited pc interval older ops =>
    bif older then [.unwaited pc interval older ops] else ops.map (.access (interval + 1))
  | event => [event]

/-- The operation `op` is outstanding when the wave passes the barrier at the end of interval `interval`. -/
def Crosses (env : Env) (G : Graph) (events : List Event) (interval : Nat) (op : Pending) : Prop :=
  ∃ pc first older ops known, Event.unwaited pc first older ops ∈ events ∧ known ∈ ops ∧
    interval = env.start + first ∧ op = known.denote env G

/-- The list has each operation in the interval of its issue and in every interval that it enters outstanding. Nothing
else is in it, if all operations at the barriers are known. -/
def CrossedExpected : Prop := ∀ (env : Env) (G : Graph) (events : List Event),
  (∀ pc interval older ops, Event.unwaited pc interval older ops ∈ events → older = false) →
  ∀ entry, entry ∈ operations env G (crossed events) ↔ entry ∈ operations env G events ∨
    ∃ interval, entry.1 = interval + 1 ∧ Crosses env G events interval entry.2

/-- An operation from before a run that is outstanding at a barrier is refused. -/
def OlderExpected : Prop := ∀ (waves : Nat) (log : Log (Option Nat)) (limit : Nat) (wave : Fin waves) (events : List Event)
    (pc interval : Nat) (ops : List SymOp), Event.unwaited pc interval true ops ∈ events →
  parts log limit wave (crossed events) = none

def Stretch.crossed (stretch : Stretch waves) : Stretch waves := { stretch with events := Timeline.crossed stretch.events }

/-- If a plan accepts an operation in the interval after a barrier, the operation may be outstanding at that barrier. -/
def CarriesExpected : Prop := ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (access : Access) (g : Group)
    (i : Fin waves) (interval : Nat) (outstanding : List Pending) (op : Pending),
  P.OpValid access g i (interval + 1) op → P.Carries .none g i interval outstanding op

/-- So the events of a run hold in a plan as soon as the plan accepts the listed operations. -/
def EventsExpected : Prop := ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (access : Access) (g : Group)
    (i : Fin waves) (env : Env) (G : Graph) (events : List Event),
  (∀ event ∈ crossed events, event.Holds P access g i env G) → ∀ event ∈ events, event.Holds P access g i env G

end AMDGPU.Timeline
