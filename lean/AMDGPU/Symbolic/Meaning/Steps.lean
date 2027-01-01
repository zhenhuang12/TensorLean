import AMDGPU.Reconstruct.Plan
import AMDGPU.Symbolic.Meaning.Terms
import AMDGPU.Symbolic.Run

/-!
What a symbolic state, effect, event and run stand for in the machine and in a plan. The proofs are in
`MetaTheory.StepSound`, `StepSoundVal`, `RunSound` and `LoopSound`.
-/

namespace AMDGPU.Symbolic

/-! ### Registers and effects -/

/-- A node exists and has this value. -/
structure Denotes (env : Env) (G : Graph) (id : Id) (value : LaneWord) : Prop where
  bound : id < G.size
  eq : G.value env id = value

/-- The symbolic registers have the values of `r` when the symbols have the values of `env`. -/
structure SymRegs.Describes (S : SymRegs) (env : Env) (r : Regs) : Prop where
  wf : S.graph.Wf
  sgpr : ∀ index, match S.sgpr.get index with
    | some id => Denotes env S.graph id fun _ => r.sgpr index
    | none => r.sgpr index = env.regs.sgpr index
  vgpr : ∀ index, match S.vgpr.get index with
    | some id => Denotes env S.graph id fun lane => (r.vgpr index)[lane]
    | none => r.vgpr index = env.regs.vgpr index
  scc : match S.scc with
    | some id => Denotes env S.graph id fun _ => flag r.scc
    | none => r.scc = env.regs.scc

/-- A symbolic write describes a register write. -/
inductive WriteIs (env : Env) (G : Graph) : Write → RegWrite → Prop where
  | s {dst id value} (h : Denotes env G id fun _ => value) : WriteIs env G (.s dst id) (.s dst value)
  | v {dst condition id mask value} (enabled : Denotes env G condition fun lane => flag mask[lane])
      (h : Denotes env G id fun lane => value[lane]) :
      WriteIs env G (.v dst condition id) (.v dst mask value)
  | scc {id value} (h : Denotes env G id fun _ => flag value) : WriteIs env G (.scc id) (.scc value)

/-- A symbolic jump describes a program counter. -/
inductive JumpIs (env : Env) (G : Graph) : Jump → Nat → Prop where
  | pc {next} : JumpIs env G (.pc next) next
  | branch {condition yes no pc} {value : Bool} (h : Denotes env G condition fun _ => flag value)
      (eq : pc = if value then yes else no) : JumpIs env G (.branch condition yes no) pc

/-- The byte address `delta` bytes after an address, or none where a buffer has no such word. -/
def Address.byte? (env : Env) (G : Graph) (delta : Nat) (lane : Fin 64) : Address → Option Nat
  | .lds offset => some ((G.value env offset lane).toNat + delta)
  | .global low high offset => some
      ((pair (G.value env low lane) (G.value env high lane)).toNat +
        (G.value env offset lane).toNat + delta)
  | .buffer low high offset records =>
    if (G.value env offset lane).toNat + delta < (G.value env records lane).toNat then some
      ((pair (G.value env low lane) (G.value env high lane)).toNat +
        (G.value env offset lane).toNat + delta)
    else none

def Address.space : Address → Space
  | .lds .. => .lds
  | .global .. | .buffer .. => .global

def Address.ids : Address → List Id
  | .lds offset => [offset]
  | .global low high offset => [low, high, offset]
  | .buffer low high offset records => [low, high, offset, records]

/-- The mask with these halves. Scalar operands are read in lane 0. -/
def laneMask (env : Env) (G : Graph) (low high : Id) : Lanes Bool :=
  maskOf (G.value env low 0) (G.value env high 0)

/-- The word each lane of a mask writes. -/
def laneWords (env : Env) (G : Graph) (low high : Id) (address : Address) (delta : Nat) (data : Id) :
    List (Nat × Word) :=
  (List.finRange 64).filterMap fun lane =>
    if (laneMask env G low high)[lane] then
      (address.byte? env G delta lane).map (·, G.value env data lane)
    else none

/-- The concrete operation. -/
def SymOp.denote (env : Env) (G : Graph) : SymOp → Pending
  | .sload dst low high delta count => .sload dst ((List.range count).map fun k =>
      (pair (G.value env low 0) (G.value env high 0)).toNat + (delta + 4 * k))
  | .vload dst low high address deltas => .vload address.space dst (laneMask env G low high)
      (deltas.map fun delta => Vector.ofFn fun lane => address.byte? env G delta lane)
  | .store low high address data words =>
    .store address.space ((List.finRange 64).flatMap fun lane =>
      if (laneMask env G low high)[lane] then
        data.filterMap fun entry =>
          (address.byte? env G entry.1 lane).map (·, G.value env entry.2 lane)
      else []) words
  | .nload form dst low high address delta old => .nload address.space form dst
      (laneMask env G low high) (Vector.ofFn fun lane => address.byte? env G delta lane)
      (Vector.ofFn (G.value env old))
  | .nstore short low high address delta data =>
    .nstore address.space short (laneWords env G low high address delta data)
  | .rmw kind low high address delta data =>
    .rmw address.space kind (laneWords env G low high address delta data)
  | .tload target dst offset delta =>
    .tload dst (Vector.ofFn fun lane => (G.value env offset lane).toNat + delta)
      (device target).transpose16
  | .bload target dst offset delta =>
    .bload ⟨dst, Vector.ofFn fun lane => (G.value env offset lane).toNat + delta, (device target).transpose8⟩
  | .deliver dst low high values => .deliver dst (laneMask env G low high)
      (values.map fun id => Vector.ofFn (G.value env id))

/-- The operands that have the same word in every lane. -/
def SymOp.scalars : SymOp → List Id
  | .sload _ low high _ _ | .vload _ low high _ _ | .store low high _ _ _
  | .nload _ _ low high _ _ _ | .nstore _ low high _ _ _ | .rmw _ low high _ _ _
  | .deliver _ low high _ => [low, high]
  | .tload .. | .bload .. => []

def SymOp.ids : SymOp → List Id
  | .sload _ low high _ _ => [low, high]
  | .vload _ low high address _ => low :: high :: address.ids
  | .store low high address data _ => low :: high :: (address.ids ++ data.map Prod.snd)
  | .nload _ _ low high address _ data | .nstore _ low high address _ data
  | .rmw _ low high address _ data => low :: high :: data :: address.ids
  | .tload _ _ offset _ | .bload _ _ offset _ => [offset]
  | .deliver _ low high values => low :: high :: values

/-- A symbolic operation describes a memory operation. -/
structure OpIs (env : Env) (G : Graph) (op : SymOp) (pending : Pending) : Prop where
  bound : ∀ id ∈ op.ids, id < G.size
  uniform : ∀ id ∈ op.scalars, ∀ lane, G.value env id lane = G.value env id 0
  eq : op.denote env G = pending

/-- These are the second and fourth words of a raw buffer resource. -/
abbrev RawWords (word1 word3 : Word) : Prop := RawResource word1 word3

def Check.ids : Check → List Id
  | .raw word1 word3 => [word1, word3]
  | .full low high => [low, high]
  | .aligned low high offset _ _ => [low, high, offset]

def Check.Holds (env : Env) (G : Graph) : Check → Prop
  | .raw word1 word3 => RawWords (G.value env word1 0) (G.value env word3 0)
  | .full low high => pair (G.value env low 0) (G.value env high 0) = BitVec.allOnes 64
  | .aligned low high offset delta align => ∀ lane : Fin 64, (laneMask env G low high)[lane] = true →
      ((G.value env offset lane).toNat + delta) % align = 0

/-- The nodes of the checks are in the graph. -/
def ChecksIn (G : Graph) (checks : List Check) : Prop := ∀ check ∈ checks, ∀ id ∈ check.ids, id < G.size

/-- A symbolic effect describes an effect if its checks hold. Nothing is claimed for an instruction
that always faults, which `step` rejects. -/
inductive EffectIs (env : Env) (G : Graph) : SymEffect → Effect → Prop where
  | regs {writes concrete target pc checks effect} (h : List.Forall₂ (WriteIs env G) writes concrete)
      (next : JumpIs env G target pc) (bound : ChecksIn G checks)
      (eq : (∀ check ∈ checks, check.Holds env G) → effect = .regs concrete pc) :
      EffectIs env G (.regs writes target checks) effect
  | memory {queue op pending checks effect} (h : OpIs env G op pending) (bound : ChecksIn G checks)
      (eq : (∀ check ∈ checks, check.Holds env G) → effect = .memory queue pending) :
      EffectIs env G (.memory queue op checks) effect
  | wait {vm lgkm} : EffectIs env G (.wait vm lgkm) (.wait vm lgkm)
  | barrier : EffectIs env G .barrier .barrier
  | exit : EffectIs env G .exit .exit
  | unsupported {effect} : EffectIs env G .unsupported effect

/-! ### Points of a plan -/

/-- What `Dest` says about an outstanding operation. -/
structure DestIs (env : Env) (G : Graph) (dest : Dest) (op : Pending) : Prop where
  vregs : op.vregs = if dest.vector then dest.registers else []
  sregs : op.sregs = if dest.vector then [] else dest.registers
  scalar : op.cache = .scalar ↔ dest.vector = false
  lds : match dest.lds with
    | .none => op.usesLds = false
    | .known known => (∀ id ∈ known.ids, id < G.size) ∧ known.denote env G = op
    | .forgotten => True
  scratch : dest.scratch = true → ∃ first mask values, op = .deliver first mask values

/-- The outstanding operations are those listed, after older ones without destination registers. -/
def Outstanding (env : Env) (G : Graph) (older : Bool) (dests : List Dest) (ops : List Pending) : Prop :=
  ∃ before after, ops = before ++ after ∧ List.Forall₂ (DestIs env G) dests after ∧
    (older = false → before = []) ∧ ∀ op ∈ before, op.vregs = [] ∧ op.sregs = []

/-- A symbolic point describes a point of the plan. -/
structure SymPoint.Describes (p : SymPoint) (env : Env) (x : Point) : Prop where
  regs : p.regs.Describes env x.regs
  pc : x.pc = p.pc
  interval : x.interval = env.start + p.interval
  vm : Outstanding env p.regs.graph p.olderVm p.vm x.vm
  lgkm : Outstanding env p.regs.graph p.olderLgkm p.lgkm x.lgkm
  /-- Vector memory operations may stay outstanding across a barrier, because none accesses LDS. -/
  vm_global : ∀ op ∈ x.vm, op.usesLds = false
  finished : x.finished = p.finished
  stores : ∀ entry ∈ p.stores, (∀ id ∈ entry.2.ids, id < p.regs.graph.size) ∧
    entry.1 ≤ p.interval ∧ entry.2.denote env p.regs.graph ∈ x.issued ∧
    (entry.1 = p.interval → entry.2.denote env p.regs.graph ∈ x.recent)

variable {Group : Type} {waves : Nat}

/-- The environment has the memory that the plan gives a workgroup. -/
structure Env.Matches (env : Env) (P : Plan Group waves) (g : Group) : Prop where
  global : env.global = P.globalStart
  final : env.final = P.globalEnd
  lds : env.lds = P.ldsAt g

/-- A byte that a load may read when `stores` are the stores of its wave that a wait has covered. -/
def ReadableFrom (P : Plan Group waves) (g : Group) (i : Fin waves) (env : Env) (G : Graph)
    (interval : Nat) (op : Pending) (stores : List (Nat × SymOp)) (space : Space) (byte : Nat) :
    Prop :=
  (P.Free g (env.start + interval) space byte ∧ P.target g (env.start + interval) space byte =
    P.view g (env.start + interval) space byte) ∨
  (op.cache = .vector ∧ P.Owned g i (env.start + interval) space byte ∧ ∃ entry ∈ stores,
    (space = .lds → entry.1 = interval) ∧ (entry.2.denote env G).StoresAt space byte)

/-- What an event requires. -/
def Event.Holds (P : Plan Group waves) (access : Access) (g : Group) (i : Fin waves) (env : Env)
    (G : Graph) : Event → Prop
  | .access interval op => P.OpValid access g i (env.start + interval) (op.denote env G)
  | .update _ op => (op.denote env G).Allowed access ∧ ∃ kind writes,
      op.denote env G = .rmw .global kind writes ∧ ∀ entry ∈ writes, P.globalSum entry.1 = some kind
  | .readback interval op stores => (op.denote env G).Allowed access ∧
      ∀ entry ∈ (op.denote env G).reads, ∀ k < (op.denote env G).size,
        ReadableFrom P g i env G interval (op.denote env G) stores entry.1 (entry.2 + k)
  | .check required => required.Holds env G
  | .decided condition taken => (G.value env condition 0 != 0) = taken
  | .unwaited _ interval older ops => older = false ∧
      ∀ op ∈ ops, P.Carries .none g i (env.start + interval) [] (op.denote env G)

def Event.ids : Event → List Id
  | .access _ op | .update _ op => op.ids
  | .readback _ op stores => op.ids ++ stores.flatMap (·.2.ids)
  | .check required => required.ids
  | .decided condition _ => [condition]
  | .unwaited _ _ _ ops => ops.flatMap (·.ids)

/-- The nodes of the events are in the graph. -/
def Bounded (G : Graph) (events : List Event) : Prop := ∀ event ∈ events, ∀ id ∈ event.ids, id < G.size

/-- The memory operations of a list of events, each with its barrier interval. -/
def operations (env : Env) (G : Graph) (events : List Event) : List (Nat × Pending) :=
  events.filterMap fun
    | .access interval op | .update interval op | .readback interval op _ => some (env.start + interval, op.denote env G)
    | _ => none

/-- How a step changes the record of issued operations. -/
inductive Emits (x y : Point) : List (Nat × Pending) → Prop where
  | none (issued : y.issued = x.issued) (recent : y.recent = x.recent)
      (interval : y.interval = x.interval) : Emits x y []
  | one {op} (issued : y.issued = op :: x.issued) (recent : y.recent = op :: x.recent)
      (interval : y.interval = x.interval) : Emits x y [(x.interval, op)]
  | barrier (issued : y.issued = x.issued) (interval : y.interval = x.interval + 1)
      (recent : y.recent = x.carried) : Emits x y []

/-- The table holds instructions of the program. -/
def Code.Of (code : Code) (program : Program) : Prop :=
  ∀ pc entry, code.get pc = some (some entry) → program pc = some entry

/-- What one successful symbolic step establishes. -/
structure Stepped (P : Plan Group waves) (program : Program) (access : Access) (g : Group)
    (i : Fin waves) (env : Env) (p : SymPoint) (x : Point) (p' : SymPoint) (events : List Event) :
    Prop where
  le : p.regs.graph.Le p'.regs.graph
  bounded : Bounded p'.regs.graph events
  /-- This part does not depend on the events, so a whole run can be checked before them. -/
  point : ∃ y, p'.Describes env y
  next : (∀ event ∈ events, event.Holds P access g i env p'.regs.graph) →
    ∃ y, P.Next program access g i x y ∧ Emits x y (operations env p'.regs.graph events) ∧
      p'.Describes env y

/-! ### Runs -/

/-- `count` steps of a relation between points, and the operations they issue with their barrier
intervals. -/
inductive StepsBy (next : Point → Point → Prop) : Nat → Point → List (Nat × Pending) → Point → Prop where
  | nil {x} : StepsBy next 0 x [] x
  | cons {count x y z first rest} (one : next x y) (emits : Emits x y first)
      (steps : StepsBy next count y rest z) : StepsBy next (count + 1) x (first ++ rest) z

/-- `count` steps in program order. -/
abbrev Steps (P : Plan Group waves) (program : Program) (access : Access) (g : Group) (i : Fin waves) :=
  StepsBy (P.Next program access g i)

/-- The registers that the symbolic registers stand for. -/
def SymRegs.values (S : SymRegs) (env : Env) : Regs where
  sgpr index := match S.sgpr.get index with
    | some id => S.graph.value env id 0
    | none => env.regs.sgpr index
  vgpr index := match S.vgpr.get index with
    | some id => Vector.ofFn (S.graph.value env id)
    | none => env.regs.vgpr index
  scc := match S.scc with
    | some id => S.graph.value env id 0 != 0
    | none => env.regs.scc

/-- The environment at the end of a run, for a new run that starts there. Every register is a symbol
again, and keeps its value. -/
def SymPoint.after (p : SymPoint) (env : Env) : Env :=
  { env with regs := p.regs.values env, start := env.start + p.interval }

/-- Whether outstanding operations described by one list are also described by another in a new run, which
does not know the addresses. -/
def continues (older older' : Bool) (dests dests' : List Dest) : Bool :=
  (dests.map (·.forget) == dests' && (!older || older')) ||
    (dests'.isEmpty && older' && dests.all (·.count == 0))

/-- Whether a run may continue from `head` at the point `p`. This leaves the known registers of
`head` to be proved. -/
def SymPoint.continuesAt (p head : SymPoint) : Bool :=
  p.pc == head.pc && head.interval == 0 && p.finished == head.finished &&
    head.stores.isEmpty &&
    continues p.olderVm head.olderVm p.vm head.vm &&
    continues p.olderLgkm head.olderLgkm p.lgkm head.lgkm

/-- From every point that `p` describes, steps of `next` lead to a point that `p'` describes. -/
def ReachesBy (next : Point → Point → Prop) (p : SymPoint) (env : Env) (ops : List (Nat × Pending)) (p' : SymPoint)
    (env' : Env) : Prop :=
  ∀ x, p.Describes env x → ∃ count y, StepsBy next count x ops y ∧ p'.Describes env' y

/-- `ReachesBy` for the steps of a plan. -/
def Reaches (P : Plan Group waves) (program : Program) (access : Access) (g : Group) (i : Fin waves)
    (p : SymPoint) (env : Env) (ops : List (Nat × Pending)) (p' : SymPoint) (env' : Env) : Prop :=
  ReachesBy (P.Next program access g i) p env ops p' env'

/-- Symbolic runs of the code are paths of `next`, if `holds` is true of their events and `fits` of the environment. -/
structure RunsBy (code : Code) (next : Point → Point → Prop) (holds : Env → Graph → Event → Prop)
    (fits : Env → Prop) : Prop where
  run : ∀ {env : Env} {stops readbacks : List Nat} {steps : Nat} {decisions : List Bool} {p last : SymPoint}
    {events : List Event} {x : Point}, fits env → p.Describes env x → p.finished = false →
    run code stops steps decisions p readbacks = .ok (last, events) →
    (∀ event ∈ events, holds env last.regs.graph event) →
    ∃ count y, StepsBy next count x (operations env last.regs.graph events) y ∧ last.Describes env y
  after : ∀ {env : Env} (p : SymPoint), fits env → fits (p.after env)
  decided : ∀ {env : Env} {G : Graph} {condition : Id} {taken : Bool},
    (G.value env condition 0 != 0) = taken → holds env G (.decided condition taken)

/-! ### Loops -/

/-- The environment at the loop head after `k` iterations that each end in `last`. -/
def SymPoint.iterate (last : SymPoint) (env : Env) : Nat → Env
  | 0 => env
  | k + 1 => last.after (last.iterate env k)

/-- A register that a pass increments. -/
def increment (counter : SReg) : Term :=
  .app2 (.lanes (.bin .add)) (.app0 (.sgpr counter)) (.app0 (.const 1))

/-- `s_cmp_lg_u32` of the incremented counter and a bound. -/
def countTest (counter bound : SReg) : Term :=
  .app2 (.lanes (.scmp .lgU32)) (increment counter) (.app0 (.sgpr bound))

/-- A pass through the loop adds one to `counter` and keeps `bound`. -/
def SymPoint.counts (last : SymPoint) (counter bound : SReg) : Bool :=
  (match last.regs.sgpr.get counter with
    | some id => last.regs.graph.term 2 id == increment counter
    | none => false) &&
  (match last.regs.sgpr.get bound with
    | some id => last.regs.graph.term 1 id == .app0 (.sgpr bound)
    | none => true)

def Event.isDecision : Event → Bool
  | .decided .. => true
  | _ => false

/-- Every branch that a run decided is the loop test, decided as `taken`. -/
def decidedBy (G : Graph) (counter bound : SReg) (taken : Bool) (events : List Event) : Bool :=
  events.all fun
    | .decided condition taken' => taken' == taken && G.term 3 condition == countTest counter bound
    | _ => true

/-- How often a loop that continues while `counter + 1 != bound` goes back to its head. -/
def trips (env : Env) (counter bound : SReg) : Nat :=
  (env.regs.sgpr bound - env.regs.sgpr counter - 1).toNat

/-- Two runs that differ only in the operations outstanding at their ends. -/
def Reaches.SameRun (a b : SymPoint × List Event) : Prop :=
  a.1.regs = b.1.regs ∧ a.1.interval = b.1.interval ∧ a.2 = b.2

end AMDGPU.Symbolic
