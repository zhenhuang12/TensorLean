import AMDGPU.Lowering.Instr.SyncSpec
import AMDGPU.Semantics.MachineRun
import AMDGPU.Semantics.MachineSpec

/-!
Executions as one wave sees them. The other waves and the memory system take any steps in between. The
rows that need several instructions, some of them memory operations, are stated over these executions.

`own` holds the bytes that nobody else writes while the wave runs the row. PTX asks the same of a program:
its results are defined for programs without races.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- `run` is an execution: each step is one of the machine, or nothing happens. An execution that ends stays in its last state, and a
prefix of an execution stays where it is cut off, so this covers finite and infinite executions and all their prefixes. `Machine.Fair`
rules out that an execution stays although an agent could go on. A fair execution is therefore one that goes on forever with every agent
served, or one that ends where no agent can take a step. -/
def _root_.AMDGPU.Machine.Trace (program : Program) (run : Nat → Machine Group waves) : Prop :=
  ∀ k, run (k + 1) = run k ∨ (run k).Step program (run (k + 1))

/-- The agent completes an operation of wave `i`. -/
def _root_.AMDGPU.Machine.Agent.Serves (g : Group) (i : Fin waves) : Machine.Agent Group waves → Prop
  | .vm h j | .lgkm h j _ | .flat h j _ => (h, j) = (g, i)
  | _ => False

/-- The bytes of `own` are the same, and no other workgroup gets a store to them that is not written back. -/
def OwnSame (own : Space → Nat → Prop) (g : Group) (m m' : Machine Group waves) : Prop :=
  ∀ space byte, own space byte → m'.memory g space byte = m.memory g space byte ∧
    (space = .global → m.Private g byte → m'.Private g byte)

/-- No other workgroup has a store to a global byte of `own` that is not written back, so the workgroup itself finds
the last value there. This holds of every byte at a launch. -/
def Fresh (own : Space → Nat → Prop) (g : Group) (m : Machine Group waves) : Prop :=
  ∀ byte, own .global byte → m.Private g byte

/-- No workgroup has a store to the word that is not written back, at any step from `from'` on. This holds of a word that only
atomic operations change after the launch (`clean_of_atomic`). -/
def Clean (run : Nat → Machine Group waves) (from' : Nat) (space : Space) (place : Nat) : Prop :=
  space = .global → ∀ n, from' ≤ n → ∀ b < 4, (run n).Settled (place + b)

/-- The same for every execution from `start`. -/
def AlwaysClean (program : Program) (start : Machine Group waves) (space : Space) (place : Nat) : Prop :=
  space = .global → ∀ m, start.Reachable program m → ∀ b < 4, m.Settled (place + b)

/-- An execution from `start` in which the wave issues `count` instructions. -/
inductive Among (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop)
    (start : Machine Group waves) : Nat → Machine Group waves → Prop where
  | start : Among program g i own start 0 start
  | issue {count m w} (before : Among program g i own start count m)
      (issue : Machine.Issue program (m.wave g i) w) : Among program g i own start (count + 1) (m.setWave g i w)
  /-- An operation of the wave completes. -/
  | complete {count m m' agent} (before : Among program g i own start count m)
      (acts : Machine.Agent.Acts program m m' agent) (serves : agent.Serves g i) :
      Among program g i own start count m'
  /-- A step that does not concern the wave. -/
  | other {count m m'} (before : Among program g i own start count m) (step : m.Step program m')
      (wave : m'.wave g i = m.wave g i) (same : OwnSame own g m m') : Among program g i own start count m'
  /-- The barrier at which the wave waits opens. -/
  | release {count m} (before : Among program g i own start count m) (waiting : (m.wave g i).status = .barrier)
      (arrived : ∀ j, (m.wave g j).status ≠ .running) : Among program g i own start count (m.openBarrier g)

/-- Nothing is left out: every step of the machine continues such an execution, unless it is a step of
another wave that writes to `own`. -/
def AmongCompleteExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start m m' : Machine Group waves)
    (count : Nat), Among program g i own start count m → m.Step program m' →
    (m'.wave g i = m.wave g i → OwnSame own g m m') →
    Among program g i own start count m' ∨ Among program g i own start (count + 1) m'

/-- The wave runs, is about to issue the instruction at `pc`, and has nothing outstanding. -/
structure Rests (g : Group) (i : Fin waves) (pc : Nat) (m : Machine Group waves) : Prop where
  running : (m.wave g i).status = .running
  pc : (m.wave g i).pc = pc
  idle : (m.wave g i).outstanding = []

/-- Every execution from `start` comes to `stop` with the `count`th instruction of the wave. Nothing is
outstanding then, and `post` holds. Before that the wave can always go on. -/
structure Reaches (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop)
    (start : Machine Group waves) (count stop : Nat) (post : Machine Group waves → Prop) : Prop where
  passes : ∀ issued m, Among program g i own start issued m → count ≤ issued →
    ∃ mid, Among program g i own start count mid ∧ Among program g i own mid (issued - count) m ∧
      Rests g i stop mid ∧ post mid
  continues : ∀ issued m, Among program g i own start issued m → issued < count →
    ∃ m', Among program g i own m 1 m'

/-- Wherever `code` is placed, a wave that is about to run it comes to its end, and `post` holds there. Other workgroups
have written back what they stored to `own` before. -/
def Performs (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (code : List Instr)
    (start : Machine Group waves) (post : Machine Group waves → Prop) : Prop :=
  ∀ pc stop, PlacedAt program pc code stop → Rests g i pc start → Fresh own g start →
    Reaches program g i own start code.length stop post

end AMDGPU.Lowering.Rows
