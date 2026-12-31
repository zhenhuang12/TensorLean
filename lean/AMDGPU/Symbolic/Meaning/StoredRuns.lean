import AMDGPU.Symbolic.Meaning.Grids

/-!
The plan that a symbolic run determines. Every wave follows the same run, and the plan's memory consists of
what the listed stores leave. LDS of a barrier interval depends on the loads of the intervals before, so it
is defined interval by interval. `MetaTheory.StoredRuns` proves the plan valid.
-/

namespace AMDGPU.Symbolic

/-- The operation reads no LDS after `interval` and no memory of the program end. -/
def Op.settledBy (interval : Nat) : Op → Bool
  | .readLds read _ | .readTransposed _ read _ _ | .readBytes _ read _ _ => read.ble interval
  | .readGlobal final _ | .readBuffer final _ => !final
  | _ => true

/-- The first `size` nodes read no LDS after `interval`. -/
def Graph.settledBy (G : Graph) (interval size : Nat) : Bool :=
  (List.range size).all fun id => (G.get id).all fun node => node.op.settledBy interval

/-- The operation is an atomic update. -/
def SymOp.adds : SymOp → Bool
  | .rmw .. => true
  | _ => false

/-- Every event is a plain access, a check, a decision or a barrier that loads cross, and what an operation of an interval uses is among
the first `bounds[interval]` nodes, which are settled by it. No node reads the memory of the program end. -/
def timely (G : Graph) (bounds : List Nat) (events : List Event) : Bool :=
  bounds.zipIdx.all (fun entry => entry.1.ble G.size && G.settledBy entry.2 entry.1) &&
    (G.settledBy bounds.length G.size && events.all fun
      | .access interval op => !op.adds && (bounds[interval]?).any fun bound => op.ids.all (·.blt bound)
      | .check _ | .decided .. => true
      | .unwaited _ interval older ops => !older && ops.all fun op => op.isLoad &&
          (bounds[interval]?).any fun bound => op.ids.all (·.blt bound)
      | .update .. | .readback .. => false)

/-- What an operation of `ops` stores to LDS in an interval. -/
def ldsStoresIn (ops : List (Nat × Pending)) (interval : Nat) : List Stored :=
  ops.flatMap fun entry => if entry.1 = interval then entriesOf entry.2 .lds else []

def globalStoresIn (ops : List (Nat × Pending)) : List Stored :=
  ops.flatMap fun entry => entriesOf entry.2 .global

/-- A wave at launch, with LDS given for every interval. -/
def waveEnv (global : Memory) (regs : Regs) (lds : Nat → Memory) : Env where
  regs
  param _ := 0
  laneParam _ _ := 0
  global
  final := global
  lds
  start := 0

variable {Group : Type} {waves : Nat}

/-- LDS of a workgroup at the start of each interval up to the given one, from its waves' stores. -/
noncomputable def ldsHistory (global : Memory) (G : Graph) (events : List Event) (regs : Fin waves → Regs)
    (first : Memory) : Nat → Nat → Memory
  | 0 => fun _ => first
  | interval + 1 =>
    let before := ldsHistory global G events regs first interval
    fun k => if k ≤ interval then before k else
      landed (fun i => ldsStoresIn (operations (waveEnv global (regs i) before) G events) interval)
        (before interval)

/-- LDS at the start of an interval. -/
noncomputable def ldsAt (global : Memory) (G : Graph) (events : List Event) (regs : Fin waves → Regs)
    (first : Memory) (interval : Nat) : Memory :=
  ldsHistory global G events regs first interval interval

/-- Memory at launch, and the registers of each wave where the run starts. -/
structure Launch (Group : Type) (waves : Nat) where
  global : Memory
  lds : Group → Memory
  regs : Group → Fin waves → Regs

/-- The environment in which the run describes a wave. -/
noncomputable def storedEnv (launch : Launch Group waves) (G : Graph) (events : List Event) (g : Group)
    (i : Fin waves) : Env :=
  waveEnv launch.global (launch.regs g i) (ldsAt launch.global G events (launch.regs g) (launch.lds g))

noncomputable def runStores (launch : Launch Group waves) (G : Graph) (events : List Event) :
    Stores Group waves where
  global w := globalStoresIn (operations (storedEnv launch G events w.1 w.2) G events)
  lds g interval i := ldsStoresIn (operations (storedEnv launch G events g i) G events) interval

/-- The stores when every workgroup follows a run of its own. -/
noncomputable def groupStores (launch : Launch Group waves) (G : Group → Graph)
    (events : Group → List Event) : Stores Group waves where
  global w := (runStores launch (G w.1) (events w.1)).global w
  lds g := (runStores launch (G g) (events g)).lds g

noncomputable def groupPlan (launch : Launch Group waves) (G : Group → Graph)
    (events : Group → List Event) : Plan Group waves :=
  (groupStores launch G events).plan launch.global launch.lds

/-- The plan of the stores of a run. -/
noncomputable def runPlan (launch : Launch Group waves) (G : Graph) (events : List Event) :
    Plan Group waves :=
  (runStores launch G events).plan launch.global launch.lds

/-- What is left to prove of an event. The stores of the run are part of the plan by definition. -/
def Event.Safe (stores : Stores Group waves) (access : Access) (g : Group) (env : Env) (G : Graph) :
    Event → Prop
  | .access interval op => (op.denote env G).Allowed access ∧
      ∀ entry ∈ (op.denote env G).reads, stores.Unwritten g interval entry.2 (op.denote env G).size entry.1
  | .check required => required.Holds env G
  | .decided condition taken => (G.value env condition 0 != 0) = taken
  | .unwaited _ interval _ ops => ∀ op ∈ ops, ∀ entry ∈ (op.denote env G).reads,
      stores.Unwritten g (interval + 1) entry.2 (op.denote env G).size .lds
  | .update .. | .readback .. => False

/-- Every wave is present and reaches `pc` with the registers `launch.regs` and the known scalar registers
among them. On the way it issues operations that store nothing. -/
structure Entered (P : Plan Group waves) (program : Program) (access : Access) (start : Machine Group waves)
    (launch : Launch Group waves) (pc : Nat) (known : List (SReg × Word)) : Prop where
  global : start.global = launch.global
  lds : start.lds = launch.lds
  stale : ∀ cache g byte value, ¬start.stale cache g byte value
  wave : ∀ g i, start.wave g i = { regs := (start.wave g i).regs, pc := (start.wave g i).pc }
  holds : ∀ g i, ∀ entry ∈ known, (launch.regs g i).sgpr entry.1 = entry.2
  reaches : ∀ g i, ∃ ops, (∀ entry ∈ ops, ∀ space, entry.2.stores space = []) ∧
    Reaches P program access g i { regs := .launch [], pc := (start.wave g i).pc } (launchEnv P start g i) ops
      { regs := .launch known, pc := pc } { launchEnv P start g i with regs := launch.regs g i }

end AMDGPU.Symbolic
