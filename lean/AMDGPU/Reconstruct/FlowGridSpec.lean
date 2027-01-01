import AMDGPU.Reconstruct.OutcomeSpec
import AMDGPU.Reconstruct.WalkSpec
import AMDGPU.Symbolic.Meaning.StoredRuns

/-! Expected statements for a whole grid whose program has loops and branches between its symbolic runs.

`WalkSpec` lists the LDS accesses on every path of a graph of runs. Here the workgroups take paths of any length through the
graph, and the plan of their stores gives `Machine.Correct`. In general each wave takes its own path, and the accesses of LDS have
to be free of conflicts. If the waves of each workgroup take the same path, `flows` decides this for all paths. Left to the caller
are the decisions of the branches, the addresses of global memory, and that no byte of global memory has two writers. -/

namespace AMDGPU.Timeline

open Symbolic Footprint

variable {Group : Type} {waves nodes : Nat}

/-- Where a run starts, and the scalar registers whose words it uses as constants. -/
structure Head where
  point : SymPoint
  known : List (SReg × Word) := []

/-- The operands of an operation in `interval` use LDS only as it was up to then. -/
def inTime (log : Log (Option Nat)) (interval : Nat) (op : SymOp) : Bool :=
  !op.adds && op.ids.all fun id => (value? log id).any (·.ble (interval + 1))

/-- The operation was issued in `interval` or was outstanding at the barrier before. -/
def heldAt (events : List Event) (interval : Nat) (op : SymOp) : Bool := events.any fun
  | .access issued other => issued.beq interval && decide (other = op)
  | .unwaited _ before _ ops => (before + 1).beq interval && ops.any fun other => decide (other = op)
  | _ => false

/-- No value of the run depends on LDS of a later interval or on the final memory, and each operation that crosses a barrier
was issued in the run. -/
def Stretch.prompt (stretch : Stretch waves) : Bool :=
  let G := stretch.last.regs.graph
  let log := depends G
  (List.range G.size).all (fun id => (value? log id).any (·.ble (stretch.last.interval + 1))) &&
  stretch.last.regs.scc.all (·.blt G.size) &&
  stretch.events.all fun
    | .access interval op => inTime log interval op
    | .check _ | .decided .. => true
    | .unwaited _ interval older ops => !older && ops.all fun op => inTime log interval op && heldAt stretch.events interval op
    | .update .. | .readback .. => false

/-- Each run is a symbolic run of the code from its head, and ends where the runs after it start. -/
structure Linked (code : Code) (stretch : Fin nodes → Stretch waves) (next : Fin nodes → List (Fin nodes))
    (head : Fin nodes → Head) : Prop where
  ran : ∀ n, ∃ stops steps decisions readbacks,
    run code stops steps decisions (head n).point readbacks = .ok ((stretch n).last, (stretch n).events)
  registers : ∀ n, (head n).point.regs = .launch (head n).known
  active : ∀ n, (head n).point.finished = false
  onward : ∀ n, ∀ after ∈ next n, (stretch n).last.continuesAt (head after).point = true
  prompt : ∀ n, (stretch n).prompt = true

/-- Run `n` is on the path, and `env` becomes `now` before it. -/
def Visits (node : Fin nodes → Node waves) (path : List (Fin nodes)) (env : Env) (n : Fin nodes) (now : Env) : Prop :=
  ∃ before after, path = before ++ n :: after ∧ now = through node before env

open Classical in
/-- What the waves store on their paths when LDS of each workgroup is `content`. A store that crosses a barrier counts in both
intervals. An absent wave stores nothing. -/
noncomputable def pathStores (start : Machine Group waves) (regs : Group → Fin waves → Regs) (node : Fin nodes → Node waves)
    (path : Group → Fin waves → List (Fin nodes)) (content : Group → Nat → Memory) : Stores Group waves where
  global w := if Machine.Runs start w.1 w.2 then
    (issuedOn node (path w.1 w.2) (waveEnv start.global (regs w.1 w.2) (content w.1))).flatMap fun entry => entriesOf entry.2 .global
    else []
  lds g interval i := if Machine.Runs start g i then
    ((liveOn node (path g i) (waveEnv start.global (regs g i) (content g))).filter fun entry => entry.1 == interval).flatMap
      fun entry => entriesOf entry.2 .lds else []

noncomputable def pathPlan (start : Machine Group waves) (regs : Group → Fin waves → Regs) (node : Fin nodes → Node waves)
    (path : Group → Fin waves → List (Fin nodes)) (content : Group → Nat → Memory) : Plan Group waves :=
  (pathStores start regs node path content).plan start.global start.lds

/-- What a wave loads from LDS may decide what it stores later. There is exactly one contents of LDS for all intervals that the
stores made with it leave. -/
def ContentExpected : Prop := ∀ (Group : Type) (waves nodes : Nat) (start : Machine Group waves)
    (regs : Group → Fin waves → Regs) (node : Fin nodes → Node waves) (path : Group → Fin waves → List (Fin nodes)),
  (∀ n, (node n).1.last.regs.graph.Wf) → (∀ n index id, (node n).1.last.regs.sgpr.get index = some id ∨
    (node n).1.last.regs.vgpr.get index = some id → id < (node n).1.last.regs.graph.size) →
  (∀ n, Bounded (node n).1.last.regs.graph (node n).1.events) → (∀ n, (node n).1.prompt = true) →
    ∃! content : Group → Nat → Memory, (pathPlan start regs node path content).ldsAt = content

/-- What is left to prove of an event. Global memory is read where no wave stores. -/
def Rest (stores : Stores Group waves) (access : Access) (env : Env) (G : Graph) : Event → Prop
  | .access _ op => let pending := op.denote env G
    (∀ read ∈ pending.reads, read.1 = .global → read.2 % pending.size = 0 ∧ ∀ k < pending.size,
      access.readable (read.2 + k) ∧ ∀ w, ∀ entry ∈ stores.global w, ¬At entry (read.2 + k)) ∧
    ∀ store ∈ pending.stores .global, store.1 % pending.size = 0 ∧ ∀ k < pending.size, access.writable (store.1 + k)
  | .check required => required.Holds env G
  | .decided condition taken => (G.value env condition 0 != 0) = taken
  | _ => True

/-- The waves of a grid at launch. `regs` are the registers of the waves that are present. -/
structure Enters (start : Machine Group waves) (regs : Group → Fin waves → Regs) (stretch : Fin nodes → Stretch waves)
    (next : Fin nodes → List (Fin nodes)) (head : Fin nodes → Head) (path : Group → Fin waves → List (Fin nodes)) (pc : Nat) :
    Prop where
  wave : ∀ g i, start.wave g i = { regs := (start.wave g i).regs, pc := (start.wave g i).pc, status := .done } ∨
    start.wave g i = { regs := regs g i, pc }
  stale : ∀ cache g byte value, ¬start.stale cache g byte value
  chain : ∀ g i, Machine.Runs start g i → Path next (path g i)
  /-- The path starts where the program does. If a loop starts there too, its head may allow for stores of the pass before. -/
  first : ∀ g i, Machine.Runs start g i → ∃ n ∈ (path g i).head?,
    ∃ olderVm olderLgkm, (head n).point = { regs := .launch (head n).known, pc, olderVm, olderLgkm }
  finished : ∀ g i, Machine.Runs start g i → ∀ n ∈ (path g i).getLast?, (stretch n).last.finished = true

/-- The LDS operations of the waves `runs` of a workgroup, each in every interval in which it is outstanding, have no conflict.
The lanes of one operation give each byte one value, and all accesses are aligned and inside `limit` bytes. -/
structure Clean (limit : Nat) (runs : Fin waves → Prop) (live : Fin waves → List (Nat × Pending)) : Prop where
  others : ∀ i j, runs i → runs j → i ≠ j → ∀ a ∈ live i, ∀ b ∈ live j, a.1 = b.1 → ¬Meet a.2 b.2
  own : ∀ i, runs i → (live i).Pairwise fun a b => a.1 = b.1 → ¬Meet a.2 b.2
  single : ∀ i, runs i → ∀ entry ∈ live i, ∀ a ∈ entriesOf entry.2 .lds, ∀ b ∈ entriesOf entry.2 .lds, ∀ byte,
    At a byte → At b byte → byteOf a byte = byteOf b byte
  reads : ∀ i, runs i → ∀ entry ∈ live i, ∀ read ∈ entry.2.reads, read.1 = .lds →
    read.2 % entry.2.size = 0 ∧ read.2 + entry.2.size ≤ limit
  stores : ∀ i, runs i → ∀ entry ∈ live i, ∀ store ∈ entry.2.stores .lds,
    store.1 % entry.2.size = 0 ∧ store.1 + entry.2.size ≤ limit

/-- Every wave may take its own path of any length through the runs, and may end before the others. If the accesses of LDS are
free of conflicts, no byte of global memory has two writers and the remaining conditions hold, then the grid neither faults
nor races, always makes progress, terminates, and ends with the global memory that the stores leave, in every interleaving. -/
def PathsGridExpected : Prop := ∀ (Group : Type) [Fintype Group] [DecidableEq Group] (waves nodes : Nat) (program : Program)
    (access : Access) (start : Machine Group waves) (code : Code) (node : Fin nodes → Node waves)
    (next : Fin nodes → List (Fin nodes)) (head : Fin nodes → Head) (regs : Group → Fin waves → Regs)
    (path : Group → Fin waves → List (Fin nodes)) (pc : Nat) (content : Group → Nat → Memory),
  let stretch (n : Fin nodes) := (node n).1
  let stores := pathStores start regs node path content
  let P := pathPlan start regs node path content
  let env (g : Group) (i : Fin waves) := waveEnv start.global (regs g i) (content g)
  code.Of program → Linked code stretch next head → (∀ n, (stretch n).last.regs.graph.Wf) →
  (∀ n index id, (stretch n).last.regs.sgpr.get index = some id ∨ (stretch n).last.regs.vgpr.get index = some id →
    id < (stretch n).last.regs.graph.size) →
  (∀ n, Bounded (stretch n).last.regs.graph (stretch n).events) →
  Enters start regs stretch next head path pc → P.ldsAt = content →
  (∀ g, Clean access.ldsBytes (Machine.Runs start g) fun i => liveOn node (path g i) (env g i)) → OneWriter stores.global →
  (∀ g i, Machine.Runs start g i → ∀ n now, Visits node (path g i) (env g i) n now →
    (∀ entry ∈ (head n).known, now.regs.sgpr entry.1 = entry.2) ∧
    ∀ event ∈ (stretch n).events, Rest stores access now (stretch n).last.regs.graph event) →
  ∃ bound, start.Correct program access P.globalEnd bound

/-- On one path for the workgroup, the checks of `flows` give the condition on LDS. -/
def FlowCleanExpected : Prop := ∀ (waves nodes limit registers reach steps : Nat) (node : Fin nodes → Node waves)
    (next : Fin nodes → List (Fin nodes)) (path : List (Fin nodes)) (env : Fin waves → Env) (runs : Fin waves → Prop),
  Flow limit registers id node next → 0 < reach →
  (∀ n, ∀ use ∈ (node n).piece.uses, use.last < (node n).piece.period + reach) →
  walk (fun n => (node n).piece) next reach steps = true → Path next path → (∀ i, (env i).start = 0) →
  (∀ n ∈ path.head?, ∀ i, ((node n).1.facts i).Holds (env i)) → Clean limit runs fun i => liveOn node path (env i)

/-- The waves of a grid whose workgroups have one path each, at launch. `regs` are their registers. For an absent wave they are any registers that fit the facts. -/
structure Begins (start : Machine Group waves) (regs : Group → Fin waves → Regs) (stretch : Fin nodes → Stretch waves)
    (next : Fin nodes → List (Fin nodes)) (head : Fin nodes → Head) (path : Group → List (Fin nodes)) (pc : Nat) : Prop where
  wave : ∀ g i, start.wave g i = { regs := (start.wave g i).regs, pc := (start.wave g i).pc, status := .done } ∨
    start.wave g i = { regs := regs g i, pc }
  stale : ∀ cache g byte value, ¬start.stale cache g byte value
  chain : ∀ g, Path next (path g)
  /-- The path starts where the program does. If a loop starts there too, its head may allow for stores of the pass before. -/
  first : ∀ g, ∃ n ∈ (path g).head?,
    (∃ olderVm olderLgkm, (head n).point = { regs := .launch (head n).known, pc, olderVm, olderLgkm }) ∧
    ∀ i lds, ((stretch n).facts i).Holds (waveEnv start.global (regs g i) lds)
  finished : ∀ g, ∀ n ∈ (path g).getLast?, (stretch n).last.finished = true

/-- The registers that the runs use as constants are among the facts. -/
def Constants (stretch : Fin nodes → Stretch waves) (head : Fin nodes → Head) : Prop := ∀ n wave, ∀ entry ∈ (head n).known,
  (Op.sgpr entry.1, entry.2.toNat * Lanes.ones) ∈ ((stretch n).facts wave).registers

/-- Every workgroup may take its own path through the runs. The conditions on LDS are those that `flows` decides, without waves
that share a store. Then the grid neither faults nor races, always makes progress, terminates, and ends with the global memory
that the stores leave, in every interleaving. -/
def FlowGridExpected : Prop := ∀ (Group : Type) [Fintype Group] [DecidableEq Group] (waves nodes registers reach steps : Nat)
    (program : Program) (access : Access) (start : Machine Group waves) (code : Code) (node : Fin nodes → Node waves)
    (next : Fin nodes → List (Fin nodes)) (head : Fin nodes → Head) (regs : Group → Fin waves → Regs)
    (path : Group → List (Fin nodes)) (pc : Nat) (content : Group → Nat → Memory),
  let stretch (n : Fin nodes) := (node n).1
  let stores := pathStores start regs node (fun g _ => path g) content
  let P := pathPlan start regs node (fun g _ => path g) content
  code.Of program → Linked code stretch next head → Constants stretch head → Flow access.ldsBytes registers id node next → 0 < reach →
  (∀ n, ∀ use ∈ (node n).piece.uses, use.last < (node n).piece.period + reach) →
  walk (fun n => (node n).piece) next reach steps = true →
  Begins start regs stretch next head path pc → P.ldsAt = content → OneWriter stores.global →
  (∀ g i, Machine.Runs start g i → ∀ n now, Visits node (path g) (waveEnv start.global (regs g i) (content g)) n now →
    ∀ event ∈ (stretch n).events, Rest stores access now (stretch n).last.regs.graph event) →
  ∃ bound, start.Correct program access P.globalEnd bound

/-! ### The final memory -/

/-- The bytes that the stores cover hold the stored values. The others are the ones from launch. -/
structure Leaves {ι : Type} (stores : ι → List Stored) (first memory : Memory) : Prop where
  written : ∀ i, ∀ entry ∈ stores i, ∀ k < entry.size, memory (entry.address + k) = wordByte entry.value k
  unwritten : ∀ byte, (∀ i, ∀ entry ∈ stores i, byte < entry.address ∨ entry.address + entry.size ≤ byte) →
    memory byte = first byte

/-- A wave stores a value to global memory if some run on its path issues the store, in the environment of that pass. -/
def PathStoresExpected : Prop := ∀ (Group : Type) (waves nodes : Nat) (start : Machine Group waves)
    (regs : Group → Fin waves → Regs) (node : Fin nodes → Node waves) (path : Group → Fin waves → List (Fin nodes))
    (content : Group → Nat → Memory) (w : Group × Fin waves) (entry : Stored),
  entry ∈ (pathStores start regs node path content).global w ↔ Machine.Runs start w.1 w.2 ∧
    ∃ n now, Visits node (path w.1 w.2) (waveEnv start.global (regs w.1 w.2) (content w.1)) n now ∧
      ∃ issued ∈ operations now (node n).1.last.regs.graph (node n).1.events, entry ∈ entriesOf issued.2 .global

/-- If each byte has one writer, exactly one memory agrees with the stores. It is the final memory of the plan. -/
def LeavesExpected : Prop := ∀ (Group : Type) (waves : Nat) (stores : Stores Group waves) (first : Memory)
    (lds : Group → Memory) (memory : Memory), OneWriter stores.global →
  (Leaves stores.global first memory ↔ memory = (stores.plan first lds).globalEnd)

/-- The same for LDS: each interval starts with what the stores of the interval before leave. A load thus gives the word that
was stored last, and the values of a pass can be computed from those of the passes before. -/
def LdsLeavesExpected : Prop := ∀ (Group : Type) (waves nodes limit : Nat) (start : Machine Group waves)
    (node : Fin nodes → Node waves) (regs : Group → Fin waves → Regs) (path : Group → Fin waves → List (Fin nodes))
    (content : Group → Nat → Memory) (g : Group) (interval : Nat),
  let stores := pathStores start regs node path content
  Clean limit (Machine.Runs start g) (fun i => liveOn node (path g i) (waveEnv start.global (regs g i) (content g))) →
  (pathPlan start regs node path content).ldsAt = content →
  OneWriter (stores.lds g interval) ∧ Leaves (stores.lds g interval) (content g interval) (content g (interval + 1))

/-- A specification that follows from the stores holds after every interleaving of a grid whose waves each take their own path,
and the program keeps the wait states. -/
def PathsMeetsExpected : Prop := ∀ (Group : Type) [Fintype Group] [DecidableEq Group] (waves nodes : Nat) (target : Target)
    (program : Program) (length : Nat) (access : Access) (start : Machine Group waves) (code : Code)
    (node : Fin nodes → Node waves) (next : Fin nodes → List (Fin nodes)) (head : Fin nodes → Head)
    (regs : Group → Fin waves → Regs) (path : Group → Fin waves → List (Fin nodes)) (pc : Nat) (post : Memory → Prop),
  let stretch (n : Fin nodes) := (node n).1
  code.Of program → (∀ pc, length ≤ pc → program pc = none) → Instr.unspaced target program length = [] →
  Linked code stretch next head → (∀ n, (stretch n).last.regs.graph.Wf) →
  (∀ n index id, (stretch n).last.regs.sgpr.get index = some id ∨ (stretch n).last.regs.vgpr.get index = some id →
    id < (stretch n).last.regs.graph.size) →
  (∀ n, Bounded (stretch n).last.regs.graph (stretch n).events) → Enters start regs stretch next head path pc →
  (∀ content, (pathPlan start regs node path content).ldsAt = content →
    let stores := pathStores start regs node path content
    let env (g : Group) (i : Fin waves) := waveEnv start.global (regs g i) (content g)
    (∀ g, Clean access.ldsBytes (Machine.Runs start g) fun i => liveOn node (path g i) (env g i)) ∧ OneWriter stores.global ∧
    (∀ g i, Machine.Runs start g i → ∀ n now, Visits node (path g i) (env g i) n now →
      (∀ entry ∈ (head n).known, now.regs.sgpr entry.1 = entry.2) ∧
      ∀ event ∈ (stretch n).events, Rest stores access now (stretch n).last.regs.graph event) ∧
    ∀ memory, Leaves stores.global start.global memory → post memory) →
  start.Meets target program access (fun _ => False) post

/-- The same with one path for each workgroup and the checks of `flows`: a specification that follows from the stores on the paths holds after every interleaving of the grid, and the program keeps
the wait states. -/
def FlowMeetsExpected : Prop := ∀ (Group : Type) [Fintype Group] [DecidableEq Group] (waves nodes registers reach steps : Nat)
    (target : Target) (program : Program) (length : Nat) (access : Access) (start : Machine Group waves) (code : Code)
    (node : Fin nodes → Node waves) (next : Fin nodes → List (Fin nodes)) (head : Fin nodes → Head)
    (regs : Group → Fin waves → Regs) (path : Group → List (Fin nodes)) (pc : Nat) (post : Memory → Prop),
  let stretch (n : Fin nodes) := (node n).1
  code.Of program → (∀ pc, length ≤ pc → program pc = none) → Instr.unspaced target program length = [] →
  Linked code stretch next head → Constants stretch head → Flow access.ldsBytes registers id node next → 0 < reach →
  (∀ n, ∀ use ∈ (node n).piece.uses, use.last < (node n).piece.period + reach) →
  walk (fun n => (node n).piece) next reach steps = true → Begins start regs stretch next head path pc →
  (∀ content, (pathPlan start regs node (fun g _ => path g) content).ldsAt = content →
    let stores := pathStores start regs node (fun g _ => path g) content
    OneWriter stores.global ∧
    (∀ g i, Machine.Runs start g i → ∀ n now, Visits node (path g) (waveEnv start.global (regs g i) (content g)) n now →
      ∀ event ∈ (stretch n).events, Rest stores access now (stretch n).last.regs.graph event) ∧
    ∀ memory, Leaves stores.global start.global memory → post memory) →
  start.Meets target program access (fun _ => False) post

end AMDGPU.Timeline
