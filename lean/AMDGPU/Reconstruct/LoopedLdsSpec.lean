import AMDGPU.Reconstruct.BarrierLoopsSpec
import AMDGPU.Reconstruct.RunUsesSpec

/-! Expected statements for the LDS accesses of a whole program with loops, from one symbolic run for each stretch
between loop heads. The numbers of passes depend on the inputs.

Waves with replicated data store the same words to the same addresses in one interval. A second comparison finds the
operations of two waves that have the same operands. All other pairs must be free of conflicts. -/

namespace AMDGPU.Timeline

open Symbolic Footprint

variable {waves : Nat}

/-! ### Known registers -/

/-- What is known of the registers of one wave where a run starts. Compilers keep scalar registers in single lanes
of a vector register, whose other lanes are unknown. -/
structure Facts where
  registers : Known
  /-- A vector register, a lane and the word in that lane. -/
  lanes : List (VReg × Nat × Nat) := []

structure Facts.Holds (facts : Facts) (env : Env) : Prop where
  registers : facts.registers.Holds env
  lanes : ∀ entry ∈ facts.lanes, ∀ lane : Fin 64, lane.val = entry.2.1 →
    ((env.regs.vgpr entry.1)[lane]).toNat = entry.2.2

def Facts.lane (facts : Facts) (register : VReg) (lane : Nat) : Option Nat :=
  (facts.lanes.find? fun entry => entry.1.beq register && entry.2.1.beq lane).map (·.2.2)

/-- The values of all nodes that the facts decide. -/
def Facts.values (facts : Facts) (G : Graph) : Log (Option Nat) := Footprint.scan G fun node args =>
  match node? facts.registers node.op args with
  | some value => some value
  | none => match node.op, node.args with
    | .atLane k, [source] => match G.get source with
      | some ⟨.vgpr register, []⟩ => (facts.lane register k.val).map (· * Lanes.ones)
      | _ => none
    | _, _ => none

/-- One lane of a node. It follows choices whose condition is known. -/
def laneOf (facts : Facts) (G : Graph) (log : Log (Option Nat)) (lane : Nat) : (steps : Nat) → Id → Option Nat
  | 0, _ => none
  | steps + 1, id => match value? log id with
    | some packed => some (Lanes.lane packed lane)
    | none => match G.get id with
      | some ⟨.vgpr register, []⟩ => facts.lane register lane
      | some ⟨.lanes .select, [condition, yes, no]⟩ => match value? log condition with
        | some packed => laneOf facts G log lane steps (bif (Lanes.lane packed lane).beq 0 then no else yes)
        | none => none
      | _ => none

/-- The facts `next` hold after the run. -/
def leads (last : SymPoint) (facts next : Facts) (log : Log (Option Nat)) : Bool :=
  next.registers.all (fun entry => decide ((after last log facts.registers [entry.1]) = some [entry])) &&
  next.lanes.all fun entry => Nat.blt entry.2.1 64 && decide ((match last.regs.vgpr.get entry.1 with
    | some id => laneOf facts last.regs.graph log entry.2.1 last.regs.graph.size id
    | none => facts.lane entry.1 entry.2.1) = some entry.2.2)

def FactsExpected : Prop := ∀ (last : SymPoint) (env : Env) (facts next : Facts),
  last.regs.graph.Wf → (∀ index id, last.regs.sgpr.get index = some id ∨ last.regs.vgpr.get index = some id →
    id < last.regs.graph.size) → facts.Holds env →
  (∀ id < last.regs.graph.size, ∀ packed, value? (facts.values last.regs.graph) id = some packed →
    Lanes.ofWords (last.regs.graph.value env id) = packed) ∧
  (leads last facts next (facts.values last.regs.graph) = true → next.Holds (last.after env))

/-! ### Two waves with the same operands -/

/-- Registers that two waves have in common. Bit `n` stands for register `n`. -/
structure Common where
  scalars : Nat
  vectors : Nat

structure Common.Holds (common : Common) (a b : Env) : Prop where
  param : a.param = b.param
  laneParam : a.laneParam = b.laneParam
  global : a.global = b.global
  final : a.final = b.final
  lds : a.lds = b.lds
  start : a.start = b.start
  scalar : ∀ register, common.scalars.testBit register = true → a.regs.sgpr register = b.regs.sgpr register
  vector : ∀ register, common.vectors.testBit register = true → a.regs.vgpr register = b.regs.vgpr register

/-- Whether a node has the same value in both waves. `mine` and `theirs` are the known values of the waves. -/
def sameNode (common : Common) (mine theirs : Log (Option Nat)) (node : Node) (args : List (Option Nat)) : Bool :=
  match node.op, node.args, args with
  | .sgpr register, [], _ => common.scalars.testBit register
  | .vgpr register, [], _ => common.vectors.testBit register
  | .scc, [], _ => false
  | .lanes .select, [condition, _, _], [chosen, yes, no] => match value? mine condition, value? theirs condition with
    | some a, some b =>
      bif a.beq 0 && b.beq 0 then no.isSome
      else bif (Lanes.nonzero a).beq Lanes.ones && (Lanes.nonzero b).beq Lanes.ones then yes.isSome
      else chosen.isSome && yes.isSome && no.isSome
    | _, _ => chosen.isSome && yes.isSome && no.isSome
  | _, _, args => args.all (·.isSome)

/-- The nodes that have the same value in both waves, each with an entry 0. -/
def same (common : Common) (G : Graph) (mine theirs : Log (Option Nat)) : Log (Option Nat) :=
  (List.range G.size).foldr (fun index next log =>
    record index ((G.get index).bind fun node =>
      bif (match value? mine index, value? theirs index with
          | some a, some b => a.beq b
          | _, _ => false) || sameNode common mine theirs node (node.args.map fun arg => (log.get arg).join)
      then some 0 else none) next log) (fun log => log) .empty

/-- The registers `next` are common after the run. -/
def keeps (last : SymPoint) (common next : Common) (alike : Log (Option Nat)) (registers : Nat) : Bool :=
  (List.range registers).all (fun register => !next.scalars.testBit register ||
    match last.regs.sgpr.get register with
    | some id => (value? alike id).isSome
    | none => common.scalars.testBit register) &&
  (List.range registers).all (fun register => !next.vectors.testBit register ||
    match last.regs.vgpr.get register with
    | some id => (value? alike id).isSome
    | none => common.vectors.testBit register) &&
  next.scalars.blt (2 ^ registers) && next.vectors.blt (2 ^ registers)

def CommonExpected : Prop := ∀ (last : SymPoint) (a b : Env) (common next : Common) (mine theirs : Log (Option Nat))
    (registers : Nat), let G := last.regs.graph
  G.Wf → (∀ index id, last.regs.sgpr.get index = some id ∨ last.regs.vgpr.get index = some id → id < G.size) →
  (∀ id < G.size, ∀ packed, value? mine id = some packed → Lanes.ofWords (G.value a id) = packed) →
  (∀ id < G.size, ∀ packed, value? theirs id = some packed → Lanes.ofWords (G.value b id) = packed) →
  common.Holds a b →
  (∀ id < G.size, (value? (same common G mine theirs) id).isSome = true → G.value a id = G.value b id) ∧
  (keeps last common next (same common G mine theirs) registers = true → next.Holds (last.after a) (last.after b))

/-! ### Programs -/

/-- One run of a program. It may repeat. -/
structure Stretch (waves : Nat) where
  last : SymPoint
  events : List Event
  repeats : Bool
  /-- What is known of each wave where the run starts. -/
  facts : Fin waves → Facts
  /-- The registers that a wave has in common with its twin where the run starts. -/
  common : Common

/-- The memory operations of a wave when each run is repeated as often as `counts` says. -/
def issuedThrough : List (Stretch waves) → List Nat → Env → List (Nat × Pending)
  | stretch :: rest, count :: counts, env =>
    (List.range count).flatMap (fun pass =>
      operations (stretch.last.iterate env pass) stretch.last.regs.graph stretch.events) ++
      issuedThrough rest counts (stretch.last.iterate env count)
  | _, _, _ => []

def isStore : SymOp → Bool
  | .store _ _ (.lds _) _ _ | .nstore _ _ _ (.lds _) _ _ => true
  | _ => false

/-- The operations of a run that are LDS stores and have the same operands in the wave and its twin. -/
def shared (alike : Log (Option Nat)) (events : List Event) : List Bool := events.filterMap fun
  | .access _ op | .update _ op | .readback _ op _ => some (isStore op && op.ids.all fun id => (value? alike id).isSome)
  | _ => none

/-- The accesses of a run for the comparison. A wave with another twin leaves out what it shares with it. -/
def Stretch.view (stretch : Stretch waves) (limit : Nat) (twin : Fin waves → Fin waves)
    (logs : Fin waves → Log (Option Nat)) (wave : Fin waves) : Option (List (Use waves)) :=
  (parts (logs wave) limit wave stretch.events).map fun lists =>
    let flags := bif decide (twin wave = wave) then lists.map fun _ => false else
      shared (same stretch.common stretch.last.regs.graph (logs wave) (logs (twin wave))) stretch.events
    (lists.zip flags).flatMap fun entry => bif entry.2 then [] else entry.1.filter fun use => !use.bytes.beq 0

/-- The facts and the common registers at the head of `next` hold after a run. -/
def Stretch.reaches (stretch next : Stretch waves) (registers : Nat) (twin : Fin waves → Fin waves)
    (logs : Fin waves → Log (Option Nat)) (wave : Fin waves) : Bool :=
  leads stretch.last (stretch.facts wave) (next.facts wave) (logs wave) &&
    keeps stretch.last stretch.common next.common
      (same stretch.common stretch.last.regs.graph (logs wave) (logs (twin wave))) registers

/-- The accesses `uses` are those of the run, and the run leads to its own head if it repeats, and to the next. -/
structure Stretch.Fits (limit registers : Nat) (twin : Fin waves → Fin waves) (stretch : Stretch waves)
    (next : Option (Stretch waves)) (uses : Fin waves → List (Use waves)) : Prop where
  wf : stretch.last.regs.graph.Wf
  within : ∀ index id, stretch.last.regs.sgpr.get index = some id ∨ stretch.last.regs.vgpr.get index = some id →
    id < stretch.last.regs.graph.size
  bounded : Bounded stretch.last.regs.graph stretch.events
  view : ∀ wave, stretch.view limit twin (fun wave => (stretch.facts wave).values stretch.last.regs.graph) wave =
    some (uses wave)
  again : stretch.repeats = true → ∀ wave, stretch.reaches stretch registers twin
    (fun wave => (stretch.facts wave).values stretch.last.regs.graph) wave = true
  /-- A loop is left where a pass would start, so the next run starts with the same facts. -/
  left : stretch.repeats = true → ∀ after ∈ next, after.facts = stretch.facts ∧ after.common = stretch.common
  onward : stretch.repeats = false → ∀ after ∈ next, ∀ wave, stretch.reaches after registers twin
    (fun wave => (stretch.facts wave).values stretch.last.regs.graph) wave = true

/-- `Fits` for every run of a program. -/
def Fit (limit registers : Nat) (twin : Fin waves → Fin waves) : List (Stretch waves × (Fin waves → List (Use waves))) →
    Prop
  | [] => True
  | (stretch, uses) :: rest => stretch.Fits limit registers twin (rest.head?.map Prod.fst) uses ∧
      Fit limit registers twin rest

def pieces (program : List (Stretch waves × (Fin waves → List (Use waves)))) : List (Piece waves) :=
  program.map fun entry => ⟨entry.1.repeats, entry.1.last.interval, (List.finRange waves).flatMap entry.2⟩

/-- Two operations touch a common byte of LDS, and one of them stores there. -/
def Meet (a b : Pending) : Prop := ∃ byte,
  (a.StoresAt .lds byte ∧ b.StoresAt .lds byte) ∨ (a.StoresAt .lds byte ∧ b.ReadsAt .lds byte) ∨
    (a.ReadsAt .lds byte ∧ b.StoresAt .lds byte)

/-- If the check of up to two passes succeeds, then for any numbers of passes the operations of two waves in one
interval meet only if they are the same store. The operations of one wave in one interval do not meet. All accesses
of LDS are aligned and inside `limit` bytes. -/
def LoopedExpected : Prop := ∀ (waves limit registers reach : Nat) (twin : Fin waves → Fin waves)
    (program : List (Stretch waves × (Fin waves → List (Use waves)))) (env : Fin waves → Env) (counts : List Nat),
  (∀ wave, twin (twin wave) = twin wave) → Fit limit registers twin program → 0 < reach →
  (∀ piece ∈ pieces program, (piece.repeats = true → reach ≤ piece.period) ∧
    ∀ use ∈ piece.uses, use.last < piece.period + reach) →
  (∀ counts, Runs (pieces program) counts → (∀ count ∈ counts, count < 3) →
    check (barriers (pieces program) counts + reach) (laid 0 (pieces program) counts) = true) →
  (∀ wave, (env wave).start = 0) →
  (∀ head ∈ program.head?, ∀ wave, (head.1.facts wave).Holds (env wave) ∧
    head.1.common.Holds (env wave) (env (twin wave))) →
  Runs (pieces program) counts →
  (∀ i j, i ≠ j → ∀ a ∈ issuedThrough (program.map Prod.fst) counts (env i),
    ∀ b ∈ issuedThrough (program.map Prod.fst) counts (env j), a.1 = b.1 → Meet a.2 b.2 →
      a.2 = b.2 ∧ twin i = twin j ∧ a.2.reads = []) ∧
  (∀ i, (issuedThrough (program.map Prod.fst) counts (env i)).Pairwise fun a b => a.1 = b.1 → ¬Meet a.2 b.2) ∧
  ∀ i, ∀ entry ∈ issuedThrough (program.map Prod.fst) counts (env i),
    (∀ read ∈ entry.2.reads, read.1 = .lds → read.2 % entry.2.size = 0 ∧ read.2 + entry.2.size ≤ limit) ∧
    ∀ store ∈ entry.2.stores .lds, store.1 % entry.2.size = 0 ∧ store.1 + entry.2.size ≤ limit

end AMDGPU.Timeline
