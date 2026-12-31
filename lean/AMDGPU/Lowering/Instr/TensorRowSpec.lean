import AMDGPU.Lowering.Instr.AsyncCopySpec

/-!
The transfers that PTX gives to a copy engine, as whole rows: `cp.async.bulk` in both directions,
`cp.async.bulk.tensor` in both directions with any swizzle, `tile::gather4`, and `cp.reduce.async.bulk`, also of a
tensor. The addresses are computed by the code, from coordinates that may be outside the tensor.

One lane does the transfer that one PTX thread asked for. If several lanes ask, their transfers take effect in the
order of the lanes, which PTX allows, because it leaves the order of transfers open.

A transfer is a list of pieces: bytes, or words for a reduction. A piece has one index for each dimension. PTX gives
element `i` of a box the indices `unflatten i` and the place `swizzle (i * size)` in shared memory. Both are known
when the code is written, and so is `Piece.out`. The bytes of an element are one more dimension of stride 1. A bulk
copy has one dimension, whose size is the length of the copy.
-/

namespace AMDGPU.Lowering.Rows

/-- An index in one dimension: `offset` plus a coordinate. The stride has 64 bits. -/
structure Axis where
  coord : VSrc
  size : VSrc
  strideLow : VSrc
  strideHigh : VSrc
  offset : Nat

/-- One byte or word, `out` bytes after the shared address of the transfer. -/
structure Piece where
  axes : List Axis
  out : Nat

/-- `low` and `high` are the global address, `shared` is the shared address. The code uses eight VGPRs from `v` and
ten SGPRs from `s`. -/
structure Transfer where
  low : VSrc
  high : VSrc
  shared : VSrc
  pieces : List Piece
  v : Nat
  s : Nat

variable (r : Regs) (lane : Fin 64)

def Axis.index (a : Axis) : Nat := (a.offset + (r.vsrc lane a.coord).toNat) % 2 ^ 32

def Axis.inside (a : Axis) : Bool := decide (a.index r lane < (r.vsrc lane a.size).toNat)

def Axis.stride (a : Axis) : Nat := (r.vsrc lane a.strideHigh ++ r.vsrc lane a.strideLow).toNat

/-- The piece is inside the tensor. -/
def Piece.inside (p : Piece) : Bool := p.axes.all fun a => a.inside r lane

namespace Transfer

variable (c : Transfer)

/-- The global address of a piece. -/
def outer (p : Piece) : Nat :=
  ((r.vsrc lane c.high ++ r.vsrc lane c.low).toNat + (p.axes.map fun a => a.index r lane * a.stride r lane).sum) % 2 ^ 64

/-- The shared address of a piece. -/
def inner (p : Piece) : Nat := (p.out + (r.vsrc lane c.shared).toNat) % 2 ^ 32

def entry : Nat := c.s
def saved : Nat := c.s + 2
def within : Nat := c.s + 4
def below : Nat := c.s + 6
def carry : Nat := c.s + 8

/-- Add an index times its stride to the address in `v` and `v + 1`, and check the index. -/
def axisCode (a : Axis) : List Instr :=
  [.vop2 .addU32 (c.v + 2) (.scalar (.lit (BitVec.ofNat 32 a.offset))) a.coord,
    .vcmp (.u32 .lt) c.below (.vgpr (c.v + 2)) a.size,
    .sand64 c.within (.reg c.within) (.reg c.below),
    .madU64 c.v c.carry (.vgpr (c.v + 2)) a.strideLow c.v,
    .vop2 .mulLoU32 (c.v + 3) (.vgpr (c.v + 2)) a.strideHigh,
    .vop2 .addU32 (c.v + 1) (.vgpr (c.v + 3)) (.vgpr (c.v + 1))]

/-- The addresses of a piece in one lane, and whether it is inside. Then `EXEC` is that lane if it is inside. The
value is 0 so far, and `saved` keeps the lane. -/
def addresses (lane : Fin 64) (p : Piece) : List Instr :=
  [.smov execReg (.lit ((BitVec.twoPow 64 lane.val).extractLsb' 0 32)),
    .smov (execReg + 1) (.lit ((BitVec.twoPow 64 lane.val).extractLsb' 32 32)),
    .sand64 execReg (.reg execReg) (.reg c.entry), .vop1 .mov c.v c.low, .vop1 .mov (c.v + 1) c.high,
    .smov64 c.within (.reg execReg)] ++ p.axes.flatMap c.axisCode ++
  [.vop2 .addU32 (c.v + 4) (.scalar (.lit (BitVec.ofNat 32 p.out))) c.shared,
    .vop1 .mov (c.v + 5) (.scalar (.lit 0)), .smov64 c.saved (.reg execReg),
    .sand64 execReg (.reg execReg) (.reg c.within)]

def outerAddress : Address := .global c.v 0
def innerAddress : Address := .lds (c.v + 4) 0

/-- `load` copies from global to shared memory. With `fill`, a piece outside the tensor is stored as 0, else it is
not stored. -/
def pieceCode (load fill : Bool) (item : Fin 64 × Piece) : List Instr :=
  c.addresses item.1 item.2 ++
    ([.narrowLoad ⟨false, false, .word⟩ (c.v + 5) (if load then c.outerAddress else c.innerAddress), waitAll] ++
      ((if fill then [.smov64 execReg (.reg c.saved)] else []) ++
        [.narrowStore false false (c.v + 5) (if load then c.innerAddress else c.outerAddress), waitAll]))

/-- Every piece of every lane, in order. -/
def items : List (Fin 64 × Piece) := (List.finRange 64).flatMap fun lane => c.pieces.map (lane, ·)

def code (load fill : Bool) : List Instr :=
  [.smov64 c.entry (.reg execReg)] ++ (c.items.flatMap (c.pieceCode load fill) ++ [.smov64 execReg (.reg c.entry)])

/-- A reduction of 32-bit words into global memory, by an atomic operation for each word. -/
def reduceCode (op : AtomicOp) : List Instr :=
  [.smov64 c.entry (.reg execReg)] ++ (c.items.flatMap (fun item => c.addresses item.1 item.2 ++
    ([.load 1 (c.v + 5) c.innerAddress, waitAll] ++ [.atomic op none c.outerAddress (c.v + 5) 0, waitAll])) ++
    [.smov64 execReg (.reg c.entry)])

def vregs : List Nat := (List.range 8).map (c.v + ·)
def sregs : List Nat := (List.range 10).map (c.s + ·) ++ [execReg, execReg + 1]

/-- The operands are not among the temporaries. -/
def Avoids (source : VSrc) : Prop :=
  (∀ index : Nat, source = .vgpr index → index < c.v ∨ c.v + 8 ≤ index) ∧
    ∀ index : Nat, source = .scalar (.reg index) → index < c.s

structure Apart : Prop where
  free : c.s + 10 ≤ execReg
  low : c.Avoids c.low
  high : c.Avoids c.high
  shared : c.Avoids c.shared
  axes : ∀ p ∈ c.pieces, ∀ a ∈ p.axes, c.Avoids a.coord ∧ c.Avoids a.size ∧ c.Avoids a.strideLow ∧ c.Avoids a.strideHigh

end Transfer

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- A load at some time from `start` to `m` may return `value`. -/
def Seen (program : Program) (g : Group) (start m : Machine Group waves) (space : Space) (place : Nat)
    (value : BitVec 8) : Prop :=
  ∃ seen : Machine Group waves, start.Reachable program seen ∧ seen.Reachable program m ∧
    seen.Visible g .vector space place value

/-- The value of a byte after the writes of `items` in order: the old one, or that of the last item that writes it. -/
def Landed {Item : Type} (items : List Item) (writes : Item → Nat → Prop) (value : Item → Nat → BitVec 8 → Prop)
    (byte : Nat) (before after : BitVec 8) : Prop :=
  ((∀ item ∈ items, ¬writes item byte) ∧ after = before) ∨
    ∃ done item rest, items = done ++ item :: rest ∧ writes item byte ∧ (∀ later ∈ rest, ¬writes later byte) ∧
      value item byte after

/-- The whole transfer. `own` holds the bytes that it writes. -/
def TensorRowExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (c : Transfer) (load fill : Bool), c.Apart →
    let r := (start.wave g i).regs
    let fromSpace := if load then Space.global else .lds
    let toSpace := if load then Space.lds else .global
    let source (item : Fin 64 × Piece) := if load then c.outer r item.1 item.2 else c.inner r item.1 item.2
    let target (item : Fin 64 × Piece) := if load then c.inner r item.1 item.2 else c.outer r item.1 item.2
    let writes (item : Fin 64 × Piece) (byte : Nat) :=
      r.exec[item.1] = true ∧ (fill = true ∨ item.2.inside r item.1 = true) ∧ byte = target item
    (∀ item ∈ c.items, ∀ byte, writes item byte → own toSpace byte) →
    Performs program g i own (c.code load fill) start fun m =>
      (∀ byte, own toSpace byte → Landed c.items writes
        (fun item _ value => if item.2.inside r item.1 then Seen program g start m fromSpace (source item) value
          else value = 0)
        byte (start.memory g toSpace byte) (m.memory g toSpace byte)) ∧
      (∀ byte, own fromSpace byte → m.memory g fromSpace byte = start.memory g fromSpace byte) ∧
      (m.wave g i).regs.exec = r.exec ∧ Keeps r (m.wave g i).regs c.vregs c.sregs

/-- The whole reduction into global memory. `value` is the word that was loaded for a piece. A word of global memory
is changed by the pieces that have its address, one after the other. Words do not overlap in part, because PTX
requires aligned addresses. -/
def TensorReduceExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (c : Transfer) (op : AtomicOp), c.Apart → op ≠ .cmpswap →
    let r := (start.wave g i).regs
    let writes (item : Fin 64 × Piece) := r.exec[item.1] = true ∧ item.2.inside r item.1 = true
    (∀ item ∈ c.items, writes item → c.outer r item.1 item.2 % 4 = 0 ∧
      ∀ k < 4, own .global (c.outer r item.1 item.2 + k)) →
    Performs program g i own (c.reduceCode op) start fun m =>
      (∃ value : List (Fin 64 × Piece × Word), value.map (fun item => (item.1, item.2.1)) =
          c.items.filter (fun item => r.exec[item.1] && item.2.inside r item.1) ∧
        (∀ item ∈ value, ∀ k < 4,
          Seen program g start m .lds (c.inner r item.1 item.2.1 + k) (wordByte item.2.2 k)) ∧
        ∀ place, place % 4 = 0 → (∀ k < 4, own .global (place + k)) →
          m.global.read place = (value.filter fun item => c.outer r item.1 item.2.1 = place).foldl
            (fun old item => op.eval old item.2.2 0) (start.global.read place)) ∧
      (∀ byte, own .lds byte → m.lds g byte = start.lds g byte) ∧
      (m.wave g i).regs.exec = r.exec ∧ Keeps r (m.wave g i).regs c.vregs c.sregs

/-- An index is inside when the signed coordinate plus the offset is in the dimension, which has at most `2 ^ 31`
elements. -/
def AxisInsideExpected : Prop :=
  ∀ (a : Axis) (r : Regs) (lane : Fin 64), a.offset < 2 ^ 31 → (r.vsrc lane a.size).toNat ≤ 2 ^ 31 →
    let index : Int := (r.vsrc lane a.coord).toInt + a.offset
    (a.inside r lane = true ↔ 0 ≤ index ∧ index < (r.vsrc lane a.size).toNat) ∧
      (a.inside r lane = true → (a.index r lane : Int) = index)

end AMDGPU.Lowering.Rows
