import AMDGPU.Reconstruct.FootprintCert
import AMDGPU.Semantics.MachineRun

/-! What the evaluated check of LDS accesses establishes, for a program with one symbolic run for
every wave. The launch values that the check uses are assumptions about the registers of each wave.
Everything else, such as pointers, extents, strides and the contents of memory, is arbitrary. -/

namespace AMDGPU.Footprint

open Symbolic

/-- The launch symbols have these values. -/
def Known.Holds (known : Known) (env : Env) : Prop :=
  ∀ entry ∈ known, Lanes.ofWords (entry.1.eval env []) = entry.2

/-- A value computed from the known symbols is the value of the node in every environment that
agrees with them. -/
def ValuesExpected : Prop :=
  ∀ (G : Graph) (known : Known) (env : Env) (id : Id) (packed : Nat), G.Wf → id < G.size →
    known.Holds env → value? (values G known) id = some packed → Lanes.ofWords
        (G.value env id) = packed

variable {Group : Type} {waves : Nat}

/-- What a wave issues when LDS starts interval `t` with `lds t`. No store of the program reads the
final memory if the check succeeds. -/
def issuedWith (start : Machine Group waves) (G : Graph) (events : List Event) (g : Group)
    (lds : Nat → Memory) (i : Fin waves) : List (Nat × Pending) :=
  operations { regs := (start.wave g i).regs, param := fun _ => 0, laneParam := fun _ _ => 0
               global := start.global, final := start.global, lds, start := 0 } G events

open Classical in
/-- The stores to LDS of the present waves in one interval. -/
noncomputable def storesOf (start : Machine Group waves) (G : Graph) (events : List Event)
    (g : Group) (lds : Nat → Memory) (interval : Nat) (i : Fin waves) : List Stored :=
  if Machine.Runs start g i then
    ((issuedWith start G events g lds i).filter fun entry => entry.1 == interval).flatMap
        fun entry =>
      entriesOf entry.2 .lds
  else []

/-- LDS at the start of the intervals up to `t`, each computed from the ones before. -/
noncomputable def ldsUpTo (start : Machine Group waves) (G : Graph) (events : List Event)
    (g : Group) : Nat → Nat → Memory
  | 0, _ => start.lds g
  | t + 1, k =>
    if k ≤ t then ldsUpTo start G events g t k
    else landed (storesOf start G events g (ldsUpTo start G events g t) t)
      (ldsUpTo start G events g t t)

noncomputable def ldsAt (start : Machine Group waves) (G : Graph) (events : List Event)
    (g : Group) (t : Nat) : Memory := ldsUpTo start G events g t t

open Classical in
/-- The stores to global memory of a wave, and to LDS. -/
noncomputable def allStores (start : Machine Group waves) (G : Graph) (events : List Event) :
    Stores Group waves where
  global w := if Machine.Runs start w.1 w.2 then
    (issuedWith start G events w.1 (ldsAt start G events w.1) w.2).flatMap fun entry =>
      entriesOf entry.2 .global else []
  lds g t := storesOf start G events g (ldsAt start G events g) t

/-- The plan that follows from the symbolic run: memory changes by the stores of the run. -/
noncomputable def planOf (start : Machine Group waves) (G : Graph) (events : List Event) :
    Plan Group waves := (allStores start G events).plan start.global start.lds

/-- A successful check proves the grid, for all pointers, extents, strides and memory contents, up
to the remaining events and the separation of the global stores. Where one wave stores to an LDS
byte twice in one interval, the stored bytes have to be equal. No plan has to be given. -/
def CheckExpected : Prop :=
  ∀ (Group : Type) [Fintype Group] [DecidableEq Group] (waves : Nat) (program : Program)
    (access : Access) (start : Machine Group waves) (code : Code) (known : List (SReg × Word))
    (facts : Fin waves → Known) (pc steps : Nat) (decisions : List Bool) (readbacks : List Nat)
    (last : SymPoint) (events : List Event) (twice : List Nat),
  let G := last.regs.graph
  let P := planOf start G events
  code.Of program →
  run code [] steps decisions { regs := .launch known, pc := pc } readbacks = .ok (last, events) →
  last.finished = true → Launched P start pc known →
  (∀ g i, Machine.Runs start g i → (facts i).Holds (launchEnv P start g i)) →
  check (List.ofFn facts) G events last.interval access.ldsBytes twice = true →
  (∀ g i, Machine.Runs start g i → ∀ interval ∈ twice,
    ∀ a ∈ (allStores start G events).lds g interval i,
    ∀ b ∈ (allStores start G events).lds g interval i, ∀ byte, At a byte → At b byte →
      byteOf a byte = byteOf b byte) →
  OneWriter (allStores start G events).global →
  (∀ g i, Machine.Runs start g i → ∀ event ∈ remaining (List.ofFn facts) G events,
    event.Holds P access g i (launchEnv P start g i) G) →
    ∃ bound, start.Correct program access P.globalEnd bound

/-! ### Workgroups that take different branches

A program that branches on a workgroup coordinate has one symbolic run for each path, and the workgroups of
one grid follow different ones. -/

/-- One path through a program, with what the check is told about it. -/
structure Route (waves : Nat) where
  known : List (SReg × Word)
  decisions : List Bool
  readbacks : List Nat
  last : SymPoint
  events : List Event
  facts : Fin waves → Known
  /-- The intervals in which one wave stores to an LDS byte twice. -/
  twice : List Nat

/-- The stores of a grid whose workgroup `g` follows the route `take g`. -/
noncomputable def routeStores (start : Machine Group waves) (take : Group → Route waves) : Stores Group waves where
  global w := (allStores start (take w.1).last.regs.graph (take w.1).events).global w
  lds g := (allStores start (take g).last.regs.graph (take g).events).lds g

noncomputable def routePlan (start : Machine Group waves) (take : Group → Route waves) : Plan Group waves :=
  (routeStores start take).plan start.global start.lds

/-- `CheckExpected` for workgroups with different routes. Each route is checked on its own. The stores to
global memory have to be apart in the whole grid. -/
def RoutesExpected : Prop :=
  ∀ (Group : Type) [Fintype Group] [DecidableEq Group] (waves : Nat) (program : Program)
    (access : Access) (start : Machine Group waves) (code : Code) (pc steps : Nat) (take : Group → Route waves),
  let P := routePlan start take
  code.Of program →
  (∀ g, run code [] steps (take g).decisions { regs := .launch (take g).known, pc := pc } (take g).readbacks =
    .ok ((take g).last, (take g).events)) →
  (∀ g, (take g).last.finished = true) → Launched P start pc [] →
  (∀ g i, Machine.Runs start g i → ∀ entry ∈ (take g).known, (start.wave g i).regs.sgpr entry.1 = entry.2) →
  (∀ g i, Machine.Runs start g i → ((take g).facts i).Holds (launchEnv P start g i)) →
  (∀ g, check (List.ofFn (take g).facts) (take g).last.regs.graph (take g).events (take g).last.interval
    access.ldsBytes (take g).twice = true) →
  (∀ g i, Machine.Runs start g i → ∀ interval ∈ (take g).twice,
    ∀ a ∈ (routeStores start take).lds g interval i, ∀ b ∈ (routeStores start take).lds g interval i, ∀ byte,
      At a byte → At b byte → byteOf a byte = byteOf b byte) →
  OneWriter (routeStores start take).global →
  (∀ g i, Machine.Runs start g i → ∀ event ∈ remaining (List.ofFn (take g).facts) (take g).last.regs.graph (take g).events,
    event.Holds P access g i (launchEnv P start g i) (take g).last.regs.graph) →
    ∃ bound, start.Correct program access P.globalEnd bound

end AMDGPU.Footprint
