import AMDGPU.AITER.AttnFwdShared.Contract
import AMDGPU.AITER.AttnFwdShared.Prologue
import AMDGPU.Reconstruct.Certified
import AMDGPU.Symbolic.MetaTheory.LdsTables

/-!
What the symbolic run of one tile of 128 queries is compared with. The generated files of a kernel object
name the nodes of its run. Every statement about them is decided by evaluation, so a wrong node makes a check
fail. All builds with 2 heads of size 128 and tiles of 128 queries share these checks, on gfx950 and gfx942.
-/

namespace AMDGPU.AITER.AttnFwdShared

open Symbolic

/-- The nodes of the operations on global memory. -/
structure Nodes where
  /-- The offsets of the loads of `Q`, `K` and `V`, 16 rows each, in the order of the rows. -/
  q : List Id
  k : List Id
  v : List Id
  /-- Whether 4 loads of `V` take every fourth row each. Otherwise a load has 16 rows without a gap. -/
  spread : Bool := false
  /-- The offsets of the stores of the output and the words of each. -/
  o : List (Id × List Id)
  /-- How many words a store of the output has, 2 or 4. -/
  width : Nat := 4
  /-- Whether a store of the output has 16 rows of 8 columns for each lane, like the loads. Tiles without a visible key
  store their zeros so. Otherwise a store has 2 lanes for each of 128 rows. -/
  rowwise : Bool := false
  /-- The offset and the word of the log-sum-exp. -/
  sum : Id × Id

/-- The run of the workgroups that compute one tile. -/
structure Run where
  last : SymPoint
  events : List Event
  /-- The use of LDS. What the waves know before the run does not matter here, see `tables`. -/
  lds : LdsTables
  nodes : Nodes

namespace Run

abbrev graph (run : Run) : Graph := run.last.regs.graph

/-- LDS addresses only depend on the work-item and on the group's second id. -/
def bare (tile wave : Nat) : Known where
  sgpr k := if k = 17 then some ⟨tile, []⟩ else none
  item := 64 * wave
  argument _ := none
  product _ _ := none

def tables (run : Run) (tile : Nat) : LdsTables :=
  { run.lds with waves := 4, bytes := 32768, known := bare tile }

/-- What wave `wave` of a group with ids `x` and `tile` knows. Atom 1 is the group's third id. Atoms 2 to 15
are the strides, and atom `20 + n` is the product of atoms 1 and `n`. -/
def known (x tile wave : Nat) : Known where
  sgpr k := match k with
    | 12 => some ⟨0, [(2, 1)]⟩ | 13 => some ⟨0, [(3, 1)]⟩ | 14 => some ⟨0, [(4, 1)]⟩
    | 15 => some ⟨0, [(5, 1)]⟩ | 16 => some ⟨x, []⟩ | 17 => some ⟨tile, []⟩ | 18 => some ⟨0, [(1, 1)]⟩
    | _ => none
  item := 64 * wave
  argument offset := match offset with
    | 56 => some ⟨0, [(6, 1)]⟩ | 60 => some ⟨0, [(7, 1)]⟩ | 64 => some ⟨0, [(8, 1)]⟩
    | 68 => some ⟨0, [(9, 1)]⟩ | 72 => some ⟨0, [(10, 1)]⟩ | 76 => some ⟨0, [(11, 1)]⟩
    | 80 => some ⟨0, [(12, 1)]⟩ | 84 => some ⟨0, [(13, 1)]⟩ | 128 => some ⟨0, [(14, 1)]⟩
    | 132 => some ⟨0, [(15, 1)]⟩ | _ => none
  product a b := if a = 1 ∧ b < 20 then some (20 + b) else if b = 1 ∧ a < 20 then some (20 + a) else none

/-- `scale` times the element `column` of row `row` of head `x`, with the strides `head`, `rows` and the
product `batch` of the group's third id with the batch stride. -/
def rowForm (scale head rows batch x row column : Nat) : Affine :=
  ⟨scale * column, [(head, scale * x), (rows, scale * row), (batch, scale)].filter fun term => !term.2.beq 0⟩

/-- The offset of a row that the tensor does not have, which is outside of every buffer. -/
def outside : Affine := ⟨2147483648, []⟩

/-- The row of load `k` that a lane loads if each load has 16 rows without a gap. -/
def stacked (k wave lane : Nat) : Nat := 16 * k + (4 * wave + lane / 16)

/-- The row of load `k` that a lane loads if 4 loads take every fourth row of 64 each. -/
def fourth (k wave lane : Nat) : Nat := 64 * (k / 4) + (4 * (4 * wave + lane / 16) + k % 4)

/-- Load `k` of 16 bytes by 256 lanes: one row for each `4 * wave + lane / 16`, 8 columns from
`8 * (lane % 16)`. -/
def loadForm (place : Nat → Nat → Nat → Nat) (limit first head rows batch x k wave lane : Nat) : Affine :=
  let row := first + place k wave lane
  if row.blt limit then rowForm 2 head rows batch x row (8 * (lane % 16)) else outside

/-- The row of the tile that a lane stores. -/
def storedRow (rowwise : Bool) (k wave lane : Nat) : Nat :=
  bif rowwise then stacked k wave lane else 32 * wave + lane % 32

/-- The first of the `2 * width` columns that a lane stores. -/
def storedColumn (rowwise : Bool) (width k lane : Nat) : Nat :=
  bif rowwise then 8 * (lane % 16) else 2 * (width * (2 * k + lane / 32))

/-- Store `k` of `width` words. -/
def storeForm (rowwise : Bool) (width limit first x k wave lane : Nat) : Affine :=
  let row := first + storedRow rowwise k wave lane
  if row.blt limit then rowForm 2 12 13 31 x row (storedColumn rowwise width k lane) else outside

/-- Waves 0 and 1 store the log-sum-exp. -/
def sumForm (limit first x wave lane : Nat) : Affine :=
  let row := first + (64 * wave + lane)
  if wave.ble 1 && row.blt limit then
    ⟨4 * row, [(15, 4 * x), (34, 4)].filter fun term => !term.2.beq 0⟩
  else outside

/-- The run's decision has the value of its condition. -/
def decisions (run : Run) : List (Id × Bool) :=
  run.events.filterMap fun
    | .decided condition taken => some (condition, taken)
    | _ => none

def valueRow (run : Run) : Nat → Nat → Nat → Nat := bif run.nodes.spread then fourth else stacked

def forms (run : Run) (group queries keys tile x : Nat) : Forms :=
  run.nodes.q.zipIdx.map (fun entry => (entry.1, loadForm stacked queries (128 * tile) 3 4 22 x entry.2)) ++
    (run.nodes.k.zipIdx.map (fun entry => (entry.1, loadForm stacked keys 0 6 7 25 (x / group) entry.2)) ++
      (run.nodes.v.zipIdx.map (fun entry => (entry.1, loadForm run.valueRow keys 0 9 10 28 (x / group) entry.2)) ++
        (run.nodes.o.zipIdx.map (fun entry => (entry.1.1, storeForm run.nodes.rowwise run.nodes.width queries (128 * tile) x entry.2)) ++
          ((run.nodes.sum.1, sumForm queries (128 * tile) x) ::
            run.decisions.map fun entry => (entry.1, fun _ _ => ⟨entry.2.toNat, []⟩)))))

/-! ### The kinds of events -/

/-- The high half of a pointer in register `index`, with its upper 16 bits cleared. -/
def isMasked (G : Graph) (index id : Nat) : Bool :=
  match G.get id with
  | some ⟨.lanes (.bin .and), [a, mask]⟩ => G.isSgpr index a &&
    match G.const? mask with
    | some value => value.beq 65535
    | none => false
  | _ => false

/-- The size that the kernel gives all its buffers. -/
def isRecords (G : Graph) (id : Nat) : Bool :=
  match G.const? id with
  | some value => value.beq 2147483646
  | none => false

/-- A load of 16 bytes at one of `offsets` from the pointer in registers `index` and `index + 1`. -/
def loadOk (G : Graph) (index : Nat) (offsets : List Id) : Event → Bool
  | .access _ (.vload _ _ _ (.buffer low high offset records) deltas) =>
    G.isSgpr index low && (isMasked G (index + 1) high && (isRecords G records &&
      (offsets.any offset.beq &&
        deltas.all fun delta => (List.range 4).any fun j => delta.beq (4 * j))))
  | _ => false

/-- A load of whole arguments. -/
def argumentOk (G : Graph) : Event → Bool
  | .access _ (.sload _ low high delta count) =>
    G.isSgpr 0 low && (G.isSgpr 1 high && ((delta % 4).beq 0 && (delta + 4 * count).ble 168))
  | _ => false

/-- The words of store `k` of the output. -/
def oWord (run : Run) (k j : Nat) : Id := (run.nodes.o.getD k (0, [])).2.getD j 0

def oOffset (run : Run) (k : Nat) : Id := (run.nodes.o.getD k (0, [])).1

/-- The number of stores of the output, which has 64 words for the two lanes of a row. -/
def stores (run : Run) : Nat := 32 / run.nodes.width

/-- Store `k` of the output. -/
def outputIs (run : Run) (k : Nat) : Event → Bool
  | .access _ (.store low high (.buffer base top offset records) data _) =>
    run.graph.isOnes low && (run.graph.isOnes high && (run.graph.isSgpr 10 base && (isMasked run.graph 11 top &&
      (isRecords run.graph records && (offset.beq (run.oOffset k) && decide (data =
        (List.range run.nodes.width).map fun j => (4 * j, run.oWord k j)))))))
  | _ => false

def sumIs (run : Run) : Event → Bool
  | .access _ (.store low high (.buffer base top offset records) data _) =>
    run.graph.isOnes low && (run.graph.isOnes high && (run.graph.isSgpr 8 base && (isMasked run.graph 9 top &&
      (isRecords run.graph records && (offset.beq run.nodes.sum.1 && decide (data = [(0, run.nodes.sum.2)]))))))
  | _ => false

def storeOk (run : Run) (event : Event) : Bool :=
  (List.range run.stores).any (fun k => run.outputIs k event) || run.sumIs event

def isDecided : Event → Bool
  | .decided .. => true
  | _ => false

/-- Every event is one of these. -/
def classified (run : Run) : Bool :=
  run.events.all fun event => LdsTables.covers event || (argumentOk run.graph event ||
    (loadOk run.graph 2 run.nodes.q event || (loadOk run.graph 4 run.nodes.k event ||
      (loadOk run.graph 6 run.nodes.v event || (run.storeOk event || isDecided event)))))

/-- Every word of the output and of the log-sum-exp is stored. -/
def complete (run : Run) : Bool :=
  ((List.range run.stores).all fun k => run.events.any (run.outputIs k)) && run.events.any run.sumIs

/-- One more than the largest node that the operations of a barrier interval use. -/
def boundOf (events : List Event) (interval : Nat) : Nat :=
  events.foldl (fun bound event => match event with
    | .access at_ op => if at_ = interval then op.ids.foldl (fun bound id => max bound (id + 1)) bound else bound
    | _ => bound) 0

/-- What the evaluation of a run decides. -/
structure Facts (code : Code) (group queries keys tile : Nat) (run : Run) : Prop where
  ends : Ends code AttnFwdShared.known 64 run.last run.events
  lds : (run.tables tile).sitesOk run.graph run.events = true
  forms : ∀ x < 2, formsOk run.graph (known x tile) 80 4 (run.forms group queries keys tile x) = true
  classified : run.classified = true
  width : run.nodes.width = 2 ∧ run.nodes.rowwise = false ∨ run.nodes.width = 4
  stored : run.nodes.o.length = run.stores
  complete : run.complete = true

end Run

/-- A kernel object with the run of each tile. -/
structure Object where
  target : AMDGPU.Target := .gfx950
  share : Sharing
  queries : Nat
  keys : Nat
  /-- Whether the strides of the log-sum-exp are multiples of 16. -/
  divide : Bool
  entries : List (Option (Instr × Nat))
  code : Code
  run : Nat → Run

/-- What is decided of a kernel object. -/
structure Object.Facts (object : Object) : Prop where
  code_of : object.code.Of (AMDGPU.Decode.program object.entries)
  /-- The loads of the arguments on firmware without preloading. -/
  entry : Symbolic.run object.code [64] 100 [] { regs := .launch [], pc := 0 } = .ok (prologue.1, prologue.2)
  /-- Every instruction that needs wait states after another one has them. -/
  spaced : ∃ length, (∀ pc, length ≤ pc → Decode.program object.entries pc = none) ∧
    Instr.unspaced object.target (Decode.program object.entries) length = []
  runs : ∀ tile < (object.queries + 127) / 128, (object.run tile).Facts object.code object.share.group object.queries object.keys tile

end AMDGPU.AITER.AttnFwdShared
