import AMDGPU.Symbolic.Heads
import AMDGPU.Symbolic.RowAccess

/-!
Which elements of tensors a run accesses. A tensor has a batch, a head, a row and, unless its elements are the
rows, a column. An access of block `block` of 64 rows has the offset

  `unit * (batch * batchStride + head * headStride + (64 * block + digit) * rowStride) + column`

with numbers `digit` and `column` for each lane. It only counts where `64 * block + tested` is below the number of rows, which
is a multiple of 16, and `tested` is a row of the same 16 as `digit`. `locate` finds the numbers, and `Event.placed` checks all events of a run.
-/

namespace AMDGPU.Symbolic

/-- A tensor of a launch. The numbers are atoms, but `unit` is the size of an element and `width` the bytes of a
row. -/
structure RowTensor where
  low : Nat
  high : Nat
  batch : Nat
  head : Nat
  /-- The stride of the rows. A tensor without one has consecutive elements. -/
  row : Option Nat
  rows : Nat
  unit : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- Atoms that count for the whole launch. -/
structure Coordinates where
  batch : Nat
  head : Nat
  /-- Comparisons of rows that registers hold from before. -/
  masks : List RowMask := []
  deriving DecidableEq, Repr

/-- An access, with `digit`, `column` and `tested` for all lanes. -/
structure Elements where
  buffer : RowTensor
  block : Nat
  digit : Nat
  column : Nat
  tested : Nat
  deriving DecidableEq, Repr

/-- The numbers of the rows of an offset in their blocks. `Graph.locate` checks them. -/
def RowTensor.digitOf (buffer : RowTensor) (offset : Wide) (tested : Nat) : Nat :=
  match buffer.row with
  | some stride => (offset.terms.lookup stride).getD 0 / buffer.unit
  | none => tested

namespace Elements

def termOf (atom coefficient : Nat) (x : Wide) : Wide := x.add ⟨0, Wide.insert atom coefficient []⟩

def product (a b : Nat) : Nat := (Separation.launchProduct a b).getD 0

/-- The offset of the place. -/
def offset (at_ : Coordinates) (place : Elements) : Wide :=
  let unit := place.buffer.unit
  let start := termOf (product at_.batch place.buffer.batch) (unit * Lanes.ones)
    (termOf (product at_.head place.buffer.head) (unit * Lanes.ones) ⟨place.column, []⟩)
  match place.buffer.row with
  | some stride => termOf (product place.block stride) (64 * unit * Lanes.ones)
      (termOf stride (Lanes.mul place.digit (unit * Lanes.ones)) start)
  | none => termOf place.block (64 * unit * Lanes.ones) start

/-- The words at the distances are in the row of each lane, and the tested row is in the same 16. Without a row stride they are in the same 16 elements as
the element whose number is compared, and the number of elements is a multiple of 16. -/
def inside (place : Elements) (deltas : List Nat) : Bool :=
  (List.range 64).all fun lane =>
    let digit := Lanes.lane place.digit lane
    let column := Lanes.lane place.column lane
    (digit.blt 64 && (Lanes.lane place.tested lane / 16).beq (digit / 16)) && deltas.all fun delta => ((column + delta) % 4).beq 0 && match place.buffer.row with
      | some _ => (column + delta + 4).ble place.buffer.width
      | none => (digit / 16 * 16 * place.buffer.unit).ble (column + delta) &&
        (column + delta + 4).ble ((digit / 16 + 1) * 16 * place.buffer.unit)

/-- The atoms are ones that have products, and the numbers are words. -/
def valid (at_ : Coordinates) (place : Elements) : Bool :=
  at_.batch.blt 256 && at_.head.blt 256 && place.block.blt 256 && place.buffer.batch.blt 256 &&
    place.buffer.head.blt 256 && place.buffer.unit.blt 256 && (place.buffer.row.all fun stride => stride.blt 256) &&
      ((⟨place.digit, []⟩ : Wide).packed && (⟨place.tested, []⟩ : Wide).packed) &&
        (⟨place.column, []⟩ : Wide).packed

end Elements

/-- The place of an access at some distances. -/
def Graph.locate (G : Graph) (forms : Log (Option Wide)) (at_ : Coordinates) (buffers : List RowTensor)
    (address : Address) (deltas : List Nat) : Option Elements :=
  (G.rowAccess at_.masks forms 16 address).bind fun access =>
    let atom (number : Nat) : Wide := Wide.same ⟨0, [(number, 1)]⟩
    (buffers.find? fun buffer => (forms.get access.low).join == some (atom buffer.low) &&
        (forms.get access.high).join == some (atom buffer.high)).bind fun buffer =>
      match access.row with
      | ⟨tested, [(block, rows)]⟩ =>
        let place : Elements := ⟨buffer, block, buffer.digitOf access.offset tested, access.offset.constant, tested⟩
        bif rows.beq (64 * Lanes.ones) && (access.limit == atom buffer.rows && ((2147483646).beq access.records &&
          (access.offset == place.offset at_ && (place.valid at_ && place.inside deltas)))) then some place else none
      | _ => none

/-- Whether a node is the same number in all lanes. -/
def constantIn (forms : Log (Option Wide)) (id : Id) (number : Nat) : Bool :=
  (forms.get id).join == some (Wide.same ⟨number, []⟩)

def fullMask (forms : Log (Option Wide)) (low high : Id) : Bool :=
  constantIn forms low 0xffffffff && constantIn forms high 0xffffffff

/-- What the forms show of a check. The atoms in `short` are below `2 ^ 16`. -/
def Check.placed (forms : Log (Option Wide)) (short : List Nat) : Check → Bool
  | .full low high => fullMask forms low high
  | .raw word1 word3 => constantIn forms word3 159744 &&
    short.any fun atom => (forms.get word1).join == some (Wide.same ⟨0, [(atom, 1)]⟩)
  | .aligned _ _ offset delta align => match (forms.get offset).join with
    | some ⟨numbers, []⟩ => (List.range 64).all fun lane => ((Lanes.lane numbers lane + delta) % align).beq 0
    | _ => false

/-- The words of a lane form accesses of `words` words, each in order from an address that is a multiple of its
width. -/
def cellsAligned (forms : Log (Option Wide)) (offset : Id) (data : List (Nat × Id)) (words : Nat) : Bool :=
  match (forms.get offset).join with
  | some ⟨numbers, []⟩ => (words.beq 2 || words.beq 4) && ((data.length % words).beq 0 &&
    (List.range (data.length / words)).all fun access =>
      let first := (data.getD (words * access) (0, 0)).1
      (List.range words).all (fun word => (data.getD (words * access + word) (0, 0)).1.beq (first + 4 * word)) &&
        (List.range 64).all fun lane => ((Lanes.lane numbers lane + first) % (4 * words)).beq 0)
  | _ => false

/-- Every global access has a place, except loads of the arguments through `s[0:1]`, and all checks hold. Accesses
that store several words to LDS are aligned. Tests are proved elsewhere. -/
def Event.placed (G : Graph) (forms : Log (Option Wide)) (at_ : Coordinates) (buffers : List RowTensor)
    (short : List Nat) (arguments : Nat) : Event → Bool
  | .access _ op => match op with
    | .sload _ low high delta count => G.isSgpr 0 low && G.isSgpr 1 high && (delta % 4).beq 0 &&
      (delta + 4 * count).ble arguments
    | .vload _ low high address deltas => match address with
      | .lds _ => true
      | _ => fullMask forms low high && (G.locate forms at_ buffers address deltas).isSome
    | .store low high address data words => match address with
      | .lds offset => words.beq 1 || cellsAligned forms offset data words
      | _ => fullMask forms low high && (G.locate forms at_ buffers address (data.map (·.1))).isSome
    | .nload _ _ _ _ address _ _ | .nstore _ _ _ address _ _ => match address with
      | .lds _ => true
      | _ => false
    | .tload .. | .bload .. | .deliver .. => true
    | .rmw .. => false
  | .check required => required.placed forms short
  | .decided .. => true
  | _ => false

/-- What a program takes for granted about its launch. -/
structure Setting where
  coordinates : Coordinates
  tensors : List RowTensor
  short : List Nat
  arguments : Nat

/-- Whether all events of a run have their places, and whether the registers reach the forms of each `next` after
its change. The forms are computed once. -/
def Heads.leads (heads : Heads) (names : List (Id × Nat)) (setting : Setting) (run : SymPoint × List Event)
    (next : List (Heads × (Wide → Option Wide))) : Bool :=
  let forms := heads.forms ⟨names, setting.short⟩ run.1.regs.graph
  run.2.all (fun event =>
    event.placed run.1.regs.graph forms setting.coordinates setting.tensors setting.short setting.arguments) &&
      next.all fun entry => entry.1.reached forms run.1.regs heads entry.2

end AMDGPU.Symbolic
