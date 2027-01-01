import AMDGPU.Reconstruct.LanesSpec
import AMDGPU.Symbolic.Meaning.Grids

/-! Read and write ranges of LDS from decoded code. A symbolic run gives every address as a node of
a graph. Given the launch values of some registers, such as the work-item ids, this file computes
the nodes that depend on nothing else for all lanes of a wave at once, and from them one bitmap of
the bytes read and one of the bytes written in each barrier interval. `check` compares the bitmaps
of the waves. The kernel evaluates it. `FootprintCertSpec` states what it establishes. -/

namespace AMDGPU.Footprint

open Symbolic

/-- The values of some launch symbols, packed over the lanes. -/
abbrev Known := List (Op × Nat)

def Known.get (known : Known) (op : Op) : Option Nat :=
  (known.find? fun entry => decide (entry.1 = op)).map Prod.snd

/-- The words of a packed value. -/
def words (packed : Nat) : LaneWord := fun index => BitVec.ofNat 32 (Lanes.lane packed index)

/-- An environment for operations that read none. -/
def blank : Env where
  regs := { sgpr := fun _ => 0, vgpr := fun _ => Vector.replicate 64 0, scc := false }
  param _ := 0
  laneParam _ _ := 0
  global _ := 0
  final _ := 0
  lds _ _ := 0
  start := 0

/-- Integer operations, which read neither launch symbols nor memory. -/
def pure : Op → Bool
  | .const _ | .lane | .laneBit | .lowerLanes _ | .mask _ | .permute _ | .firstLane | .atLane _
  | .pickLane | .swapHalves => true
  | .lanes op => match op with
    | .bin _ | .reverse | .eq | .slt | .nonzero | .select | .wide .. | .mad _ | .addCarry ..
        | .firstOne
    | .vop1 _ | .vop2 _ | .vop3 _ | .sop2 _ | .carry _ | .vcmp _ | .scmp _ => true
    | _ => false
  | _ => false

/-- Any operation, one lane after the other. -/
def slow (op : Op) (args : List Nat) : Nat := Lanes.ofWords (op.eval blank (args.map words))

/-- The words that all lanes hold, if every operand holds one word. -/
def uniforms? : List Nat → Option (List Word)
  | [] => some []
  | value :: rest => match Lanes.uniform? value with
    | none => none
    | some word => (uniforms? rest).map (BitVec.ofNat 32 word :: ·)

/-- An operation on lanes with the same operands in every lane is computed once. -/
def lanewise (op : LaneOp) (args : List Nat) : Nat :=
  match uniforms? args with
  | some words => (op.eval words).toNat * Lanes.ones
  | none => slow (.lanes op) args

/-- `laneBit`. -/
def maskBits (low high : Nat) : Nat :=
  match Lanes.mask? low high with
  | some mask => bif mask.beq (2 ^ 64 - 1) then Lanes.ones else Lanes.bits mask
  | none => slow .laneBit [low, high]

/-- `firstLane`. -/
def firstLane (low high value : Nat) : Nat :=
  match Lanes.mask? low high with
  | some mask => Lanes.lane value (Lanes.firstOf mask) * Lanes.ones
  | none => slow .firstLane [low, high, value]

/-- An operation with known operands. The common ones work on all lanes at once. -/
def compute (op : Op) (args : List Nat) : Nat :=
  match op, args with
  | .const value, [] => value % 2 ^ 32 * Lanes.ones
  | .lanes (.bin .and), [a, b] => a &&& b
  | .lanes (.bin .or), [a, b] => a ||| b
  | .lanes (.bin .xor), [a, b] => a ^^^ b
  | .lanes (.bin .add), [a, b] => Lanes.add a b
  | .lanes (.bin .sub), [a, b] => Lanes.sub a b
  | .lanes (.bin .mul), [a, b] => Lanes.mul a b
  | .lanes (.bin .shl), [a, b] => Lanes.shl a b
  | .lanes (.bin .shr), [a, b] => Lanes.shr a b
  | .lanes .eq, [a, b] => Lanes.eq a b
  | .lanes .slt, [a, b] => Lanes.slt a b
  | .lanes .nonzero, [a] => Lanes.nonzero a
  | .lanes .select, [c, a, b] => Lanes.select c a b
  | .lanes (.vop3 (.bitop3 table)), [a, b, c] => Lanes.table3 table.toNat a b c
  | .lanes op, args => lanewise op args
  | .laneBit, [low, high] => maskBits low high
  | .firstLane, [low, high, a] => firstLane low high a
  | op, args => slow op args

def all? {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some value :: rest => (all? rest).map (value :: ·)

/-- The value of a node, if the values of its operands determine it. -/
def plain? (known : Known) (op : Op) (args : List (Option Nat)) : Option Nat :=
  bif pure op then (all? args).map (compute op) else bif args.isEmpty then known.get op else none

/-- The value of a node. A choice needs only the operand that every lane takes. -/
def node? (known : Known) (op : Op) (args : List (Option Nat)) : Option Nat :=
  match op, args with
  | .lanes .select, [some c, a, b] =>
    bif c.beq 0 then b
    else bif (Lanes.nonzero c).beq Lanes.ones then a
    else plain? known (.lanes .select) [some c, a, b]
  | op, args => plain? known op args

/-- Record a value and continue. The kernel computes the value before it goes on. -/
def record (index : Nat) (value : Option Nat) (next : Log (Option Nat) → Log (Option Nat))
    (log : Log (Option Nat)) : Log (Option Nat) :=
  match value with
  | none => next (log.push index none)
  | some value => force value fun value => next (log.push index (some value))

/-- Values of all nodes, each computed from the values before it. The fold runs through the recursor
of lists, which the kernel evaluates much faster than a definition by equations. -/
def scan (G : Graph) (compute : Node → List (Option Nat) → Option Nat) : Log (Option Nat) :=
  (List.range G.size).foldr (fun index next log =>
    record index ((G.get index).bind fun node =>
      compute node (node.args.map fun arg => (log.get arg).join)) next log) (fun log => log) .empty

def values (G : Graph) (known : Known) : Log (Option Nat) := scan G fun node => node? known node.op

/-- The value of a node, if it is known. -/
def value? (log : Log (Option Nat)) (id : Id) : Option Nat := (log.get id).join

/-! ### Bytes of each operation -/

/-- LDS addresses with the number of bytes at each, read and written. -/
structure Touched where
  reads : List (Nat × Nat)
  writes : List (Nat × Nat)

/-- `delta` bytes after the offset of each active lane, for each `delta`. -/
def spread (mask offset : Nat) (deltas : List Nat) (size : Nat) : List (Nat × Nat) :=
  (List.range 64).flatMap fun lane => bif mask.testBit lane then
    force (Lanes.lane offset lane) fun base => deltas.map fun delta => (base + delta, size) else []

/-- The bytes of LDS an operation touches, or none if its mask or address is not known. -/
def touched? (log : Log (Option Nat)) : SymOp → Option Touched
  | .vload _ low high (.lds offset) deltas => do
    let mask ← Lanes.mask? (← value? log low) (← value? log high)
    return ⟨spread mask (← value? log offset) deltas 4, []⟩
  | .nload form _ low high (.lds offset) delta _ => do
    let mask ← Lanes.mask? (← value? log low) (← value? log high)
    return ⟨spread mask (← value? log offset) [delta] form.size, []⟩
  | .tload _ _ offset delta | .bload _ _ offset delta => do
    return ⟨spread (2 ^ 64 - 1) (← value? log offset) [delta, delta + 4] 4, []⟩
  | .store low high (.lds offset) data _ => do
    let mask ← Lanes.mask? (← value? log low) (← value? log high)
    return ⟨[], spread mask (← value? log offset) (data.map Prod.fst) 4⟩
  | .nstore short low high (.lds offset) delta _ => do
    let mask ← Lanes.mask? (← value? log low) (← value? log high)
    return ⟨[], spread mask (← value? log offset) [delta] (bif short then 2 else 1)⟩
  | .rmw _ _ _ (.lds _) _ _ => none
  | _ => some ⟨[], []⟩

/-- The bytes that the events of one barrier interval touch. A load of LDS that reads stores of its
own wave in the same interval is not supported. -/
def gather (log : Log (Option Nat)) (interval : Nat) : List Event → Option Touched
  | [] => some ⟨[], []⟩
  | .access t op :: rest => bif t.beq interval then do
      let first ← touched? log op
      let rest ← gather log interval rest
      return ⟨first.reads ++ rest.reads, first.writes ++ rest.writes⟩
    else gather log interval rest
  | .readback _ op _ :: rest | .update _ op :: rest =>
    bif op.isGlobal then gather log interval rest else none
  | _ :: rest => gather log interval rest

/-- The bytes of an access as bits. -/
def bitsOf (entry : Nat × Nat) : Nat := (2 ^ entry.2 - 1) <<< entry.1

/-- An access is aligned and inside LDS. -/
def inside (limit : Nat) (entry : Nat × Nat) : Bool :=
  (entry.1 % entry.2).beq 0 && (entry.1 + entry.2).ble limit

/-- The bitmap of the bytes that one wave writes, on top of the bytes that waves before it write. It
exists if every store is inside LDS, no byte is written by two waves, and only with `twice` a byte
is stored twice. -/
def mark (limit : Nat) (twice : Bool) (others : Nat) (writes : List (Nat × Nat)) :
    Nat → Option Nat :=
  writes.foldr (fun entry next bitmap =>
    bif inside limit entry && (others &&& bitsOf entry).beq 0 &&
        (twice || (bitmap &&& bitsOf entry).beq 0) then
      force (bitmap ||| bitsOf entry) next
    else none) some

/-- The bitmap of the bytes that the waves write. -/
def markAll (limit : Nat) (twice : Bool) : List (List (Nat × Nat)) → Nat → Option Nat
  | [], others => some others
  | writes :: rest, others => match mark limit twice others writes 0 with
    | none => none
    | some bitmap => force (others ||| bitmap) fun others => markAll limit twice rest others

/-- In one interval, every access is inside LDS, no byte is written by two waves, and no byte that
is read is written. -/
def separate (limit : Nat) (twice : Bool) (touched : List Touched) : Bool :=
  match markAll limit twice (touched.map Touched.writes) 0 with
  | none => false
  | some bitmap => touched.all fun wave => wave.reads.all fun entry =>
    inside limit entry && (bitmap &&& bitsOf entry).beq 0

/-! ### Dependence on LDS -/

/-- The number of barrier intervals whose LDS a value may depend on, from those of its operands, or
none if it depends on the final global memory. -/
def depth? (node : Node) (args : List (Option Nat)) : Option Nat :=
  (all? args).bind fun args => match node.op with
    | .readGlobal true _ | .readBuffer true _ => none
    | .readLds interval _ | .readTransposed _ interval _ _ | .readBytes _ interval _ _ =>
      some (args.foldr Nat.max (interval + 1))
    | _ => some (args.foldr Nat.max 0)

def depends (G : Graph) : Log (Option Nat) := scan G depth?

/-- An operation is issued in one of the listed intervals and uses LDS only as it was up to then. -/
def early (depends : Log (Option Nat)) (intervals : Nat) : Event → Bool
  | .access interval op | .readback interval op _ | .update interval op =>
    interval.ble intervals && op.ids.all fun id => match value? depends id with
      | some count => count.ble (interval + 1)
      | none => false
  | _ => true

/-! ### The check -/

/-- An event that the known values decide. -/
def closed (log : Log (Option Nat)) : Event → Bool
  | .access _ (.deliver ..) => true
  | .access _ op => !op.isGlobal
  | .check (.full low high) => match value? log low, value? log high with
    | some low, some high => low.beq Lanes.full && high.beq Lanes.full
    | _, _ => false
  | .check (.raw word1 word3) => match value? log word1, value? log word3 with
    | some word1, some word3 => (Lanes.lane word1 0 / 2 ^ 16).beq 0 &&
        rawFormat (BitVec.ofNat 32 (Lanes.lane word3 0))
    | _, _ => false
  | .check (.aligned low high offset delta align) =>
    match value? log low, value? log high, value? log offset with
    | some low, some high, some offset => match Lanes.mask? low high with
      | some mask => (spread mask offset [delta] align).all fun entry => (entry.1 % entry.2).beq 0
      | none => false
    | _, _, _ => false
  | .decided condition taken => match value? log condition with
    | some value => (!(Lanes.lane value 0).beq 0) == taken
    | none => false
  | _ => false

/-- The events left to prove: accesses of global memory, and checks that depend on other values. -/
def remaining (known : List Known) (G : Graph) (events : List Event) : List Event :=
  let logs := known.map (values G)
  events.filter fun event => !logs.all fun log => closed log event

/-- For all waves of a workgroup, given what each one knows at launch: in every interval the
accesses of LDS are aligned, inside `limit` bytes and apart. In the intervals of `twice` one wave
may store to a byte more than once, and the equality of the stored values is left to prove. -/
def check (known : List Known) (G : Graph) (events : List Event) (intervals limit : Nat)
    (twice : List Nat) : Bool :=
  let logs := known.map (values G)
  let used := depends G
  events.all (early used intervals) && (List.range (intervals + 1)).all fun interval =>
    match all? (logs.map fun log => gather log interval events) with
    | none => false
    | some touched => separate limit (twice.contains interval) touched

end AMDGPU.Footprint
