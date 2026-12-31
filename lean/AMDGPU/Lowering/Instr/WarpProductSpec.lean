import AMDGPU.Lowering.Instr.GatherSpec
import AMDGPU.Lowering.Instr.ProductSpec

/-!
`mma.sync` with binary32 accumulators as a whole row, for `m16n8k16` and `m16n8k8` with `f16` or `bf16` factors and
for `m16n8k8` with `tf32` factors. A wave holds two warps, each with a product of its own. For each warp the code
moves the fragments of the factors and of the accumulator to the layout of a 16x16 matrix instruction, runs it, and
moves the result back. Binary32 factors have a depth of 4 in one instruction, so they take two.

`tcgen05.ld` and `tcgen05.st` move an accumulator between tensor memory and the registers of a warp. On AMDGPU the
accumulator is in registers already, in the layout of the matrix instruction, and the same moves apply.
-/

namespace AMDGPU.Lowering.Rows

/-- `a`, `b`, `c` and `dst` name the registers of the operands and of the result. The code uses 16 VGPRs from `v` and
four SGPRs from `s`. -/
structure WarpProduct where
  shape : WarpMma
  /-- 16-bit factors are `bf16` rather than `f16`. -/
  brain : Bool
  /-- `FP16_OVFL`. -/
  clamp : Bool
  target : Target
  a : Nat → Nat
  b : Nat → Nat
  c : Nat → Nat
  dst : Nat → Nat
  v : Nat
  s : Nat

namespace WarpProduct

variable (p : WarpProduct)

def form : MatrixForm :=
  { format := match p.shape with
      | .k8Wide => .f32
      | _ => if p.brain then .bf16 else .f16
    large := false, clamp := p.clamp }

/-- Matrix instructions for each warp. -/
def steps : Nat := match p.shape with | .k8Wide => 2 | _ => 1

/-- Items of a factor in a register. -/
def packed : Nat := match p.shape with | .k8Wide => 1 | _ => 2

/-- Lane `lane` of warp `warp`. -/
def laneOf (warp lane : Nat) : Fin 64 := Fin.ofNat 64 (32 * warp + lane)

/-- The first `k` in word `word` of a factor, in lane `lane`. -/
def firstK (step word : Nat) (lane : Fin 64) : Nat :=
  p.form.depth * step + p.form.perLane * (lane.val / 16) + p.packed * word

def originA (warp step word : Nat) (lane : Fin 64) : Origin :=
  let k := p.firstK step word lane
  let place := p.shape.placeA (lane.val % 16) k
  if k < p.shape.depth then .of (p.a (place.2 / p.packed)) (laneOf warp place.1) else .word 0

/-- Columns 8 to 15 of B are not used. -/
def originB (warp step word : Nat) (lane : Fin 64) : Origin :=
  let k := p.firstK step word lane
  let place := p.shape.placeB k (lane.val % 16)
  if k < p.shape.depth ∧ lane.val % 16 < 8 then .of (p.b (place.2 / p.packed)) (laneOf warp place.1) else .word 0

def originC (warp reg : Nat) (lane : Fin 64) : Origin :=
  let place := WarpMma.placeC (4 * (lane.val / 16) + reg) (lane.val % 16)
  if lane.val % 16 < 8 then .of (p.c place.2) (laneOf warp place.1) else .word 0

/-- The accumulator of a warp. -/
def accumulator (warp : Nat) : Nat := p.v + 4 + 4 * warp

/-- Item `item` of the result for a lane. -/
def originD (item : Nat) (lane : Fin 64) : Origin :=
  let place := WarpMma.atC (lane.val % 32) item
  .of (p.accumulator (lane.val / 32) + outputReg (Fin.ofNat 16 place.1)) (outputLane (Fin.ofNat 16 place.1) (Fin.ofNat 16 place.2))

def stepCode (warp step : Nat) : List Instr :=
  gather p.s p.v p.form.inputRegs (p.originA warp step) ++ (gather p.s (p.v + 2) p.form.inputRegs (p.originB warp step) ++
    [.matrix p.target p.form (p.accumulator warp) p.v (p.v + 2) (.inl (p.accumulator warp))])

def warpCode (warp : Nat) : List Instr :=
  gather p.s (p.accumulator warp) 4 (p.originC warp) ++ (List.range p.steps).flatMap (p.stepCode warp)

/-- Matrix instructions need a full `EXEC`. -/
def code : List Instr :=
  [.smov64 (p.s + 2) (.reg execReg), .smov64 execReg (.lit (BitVec.allOnes 64))] ++ (p.warpCode 0 ++ (p.warpCode 1 ++
    (gather p.s (p.v + 12) 4 p.originD ++ ([.smov64 execReg (.reg (p.s + 2))] ++
      (List.range 4).map fun item => .vop1 .mov (p.dst item) (.vgpr (p.v + 12 + item))))))

structure Apart : Prop where
  free : p.s + 4 ≤ execReg
  a : ∀ k < 4, p.a k < p.v ∨ p.v + 16 ≤ p.a k
  b : ∀ k < 4, p.b k < p.v ∨ p.v + 16 ≤ p.b k
  c : ∀ k < 4, p.c k < p.v ∨ p.v + 16 ≤ p.c k
  result : ∀ k < 4, p.dst k < p.v ∨ p.v + 16 ≤ p.dst k
  /-- The result registers are different. They may be registers of the operands. -/
  dst : ∀ i < 4, ∀ j < 4, p.dst i = p.dst j → i = j

/-- Item `item` of a factor whose registers are `regs`, in a lane. -/
def item (r : Regs) (regs : Nat → Nat) (lane : Fin 64) (item : Nat) : Word :=
  match p.shape with
  | .k8Wide => (r.vgpr (regs item))[lane]
  | _ => (r.vgpr (regs (item / 2)))[lane] >>> (16 * (item % 2)) &&& 0xffff

/-- The sum of the products of one element. -/
def dot : List (Word × Word) → Word → Word :=
  (if p.clamp then (device p.target).clampedMatrix else (device p.target).matrix) p.form.format

end WarpProduct

/-- `A`, `B` and `C` are the matrices of the warp of `lane`, as PTX spreads them over the lanes and registers
(`WarpMma.atA`, `atB` and `atC`), with zeros from the depth of the shape on. Each active lane gets its four elements of
`C + A B`. The precision and the order of the sum are those of the matrix core (`AlignedMatrix`). -/
def WarpProductExpected : Prop :=
  ∀ (p : WarpProduct) (r : Regs), p.Apart →
    ∃ r', Run p.code r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ∀ (A B : Nat → Nat → Word) (C : Nat → Nat → Word),
        let warp := lane.val / 32
        (∀ l < 32, ∀ item < p.shape.itemsA, A (p.shape.atA l item).1 (p.shape.atA l item).2 =
          p.item r p.a (WarpProduct.laneOf warp l) item) →
        (∀ row k, p.shape.depth ≤ k → A row k = 0) →
        (∀ l < 32, ∀ item < p.shape.itemsB, B (p.shape.atB l item).1 (p.shape.atB l item).2 =
          p.item r p.b (WarpProduct.laneOf warp l) item) →
        (∀ k column, p.shape.depth ≤ k → B k column = 0) →
        (∀ l < 32, ∀ item < 4, C (WarpMma.atC l item).1 (WarpMma.atC l item).2 =
          (r.vgpr (p.c item))[WarpProduct.laneOf warp l]) →
        ∀ item < 4, (r'.vgpr (p.dst item))[lane] =
          let place := WarpMma.atC (lane.val % 32) item
          deepDot p.dot p.form.depth p.steps (A place.1) (B · place.2) (C place.1 place.2)) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → ∀ item < 4, (r'.vgpr (p.dst item))[lane] = (r.vgpr (p.dst item))[lane]) ∧
      r'.exec = r.exec ∧
      Keeps r r' ((List.range 16).map (p.v + ·) ++ (List.range 4).map p.dst) [p.s, p.s + 2, p.s + 3, execReg, execReg + 1]

/-! ### Tensor memory -/

/-- Moves between the registers of a warp and tiles of an accumulator. `place item lane` is the row and column that
PTX gives a register of a lane. `tiles p q` is the first register of the tile with rows from `side * p` and columns
from `side * q`. -/
structure TileMove where
  form : MatrixForm
  tiles : Nat → Nat → Nat
  count : Nat
  place : Nat → Fin 64 → Nat × Nat
  regs : Nat → Nat
  v : Nat
  s : Nat

namespace TileMove

variable (t : TileMove)

/-- The register and the lane that hold an element. -/
def holder (row column : Nat) : Nat × Fin 64 :=
  (t.tiles (row / t.form.side) (column / t.form.side) + tileReg t.form (row % t.form.side),
    tileLane t.form (row % t.form.side) (column % t.form.side))

/-- `tcgen05.ld`. -/
def loadCode : List Instr :=
  gather t.s t.v t.count (fun item lane => .of (t.holder (t.place item lane).1 (t.place item lane).2).1
    (t.holder (t.place item lane).1 (t.place item lane).2).2) ++
  (List.range t.count).map fun item => .vop1 .mov (t.regs item) (.vgpr (t.v + item))

/-- One element of `tcgen05.st`. -/
def storeLane (item : Nat) (lane : Fin 64) : List Instr :=
  gatherLane t.s (t.holder (t.place item lane).1 (t.place item lane).2).1 (t.holder (t.place item lane).1 (t.place item lane).2).2
    (.of (t.regs item) lane)

/-- `tcgen05.st` for the lanes `lanes`, all lanes of the warps that run it. -/
def storeCode (lanes : List (Fin 64)) : List Instr :=
  ((List.range t.count).flatMap fun item => lanes.map (item, ·)).flatMap fun entry => t.storeLane entry.1 entry.2

end TileMove

/-- `tcgen05.ld`: each active lane gets the elements that PTX gives it, for any layout of the elements in the warp. The
tiles are not among the temporaries. -/
def TileLoadExpected : Prop :=
  ∀ (t : TileMove) (r : Regs), t.s < execReg →
    (∀ item < t.count, ∀ lane, let register := (t.holder (t.place item lane).1 (t.place item lane).2).1
      register < t.v ∨ t.v + t.count ≤ register) →
    (∀ item < t.count, t.regs item < t.v ∨ t.v + t.count ≤ t.regs item) →
    (∀ i < t.count, ∀ j < t.count, t.regs i = t.regs j → i = j) →
    ∃ r', Run t.loadCode r r' ∧
      (∀ item < t.count, Writes r r' (t.regs item) fun lane =>
        let holder := t.holder (t.place item lane).1 (t.place item lane).2
        (r.vgpr holder.1)[holder.2]) ∧
      Keeps r r' ((List.range t.count).map (t.v + ·) ++ (List.range t.count).map t.regs) [t.s]

/-- `tcgen05.st`: each element that a lane stores is in the tiles, and all other elements and registers are
unchanged. PTX gives every element of the stored block to one register of one lane. The tiles do not overlap and are
not operands. -/
def TileStoreExpected : Prop :=
  ∀ (t : TileMove) (lanes : List (Fin 64)) (r : Regs), lanes.Nodup →
    let entry (index : Nat × Fin 64) := t.holder (t.place index.1 index.2).1 (t.place index.1 index.2).2
    let stored (index : Nat × Fin 64) := index.1 < t.count ∧ index.2 ∈ lanes
    (∀ i j, stored i → stored j → entry i = entry j → i = j) →
    (∀ i, stored i → ∀ item < t.count, (entry i).1 ≠ t.regs item) →
    ∃ r', Run (t.storeCode lanes) r r' ∧
      (∀ i, stored i → (r'.vgpr (entry i).1)[(entry i).2] = (r.vgpr (t.regs i.1))[i.2]) ∧
      (∀ (register : Nat) (lane : Fin 64), (∀ i, stored i → entry i ≠ (register, lane)) →
        (r'.vgpr register)[lane] = (r.vgpr register)[lane]) ∧
      ∀ index, index ≠ t.s → r'.sgpr index = r.sgpr index

/-- Different elements of the accumulator are in different registers or lanes when the tiles do not overlap. -/
def TileHolderExpected : Prop :=
  ∀ t : TileMove, (∀ p q p' q' : Nat, (p, q) ≠ (p', q') → t.tiles p q + t.form.outputRegs ≤ t.tiles p' q' ∨
      t.tiles p' q' + t.form.outputRegs ≤ t.tiles p q) →
    ∀ row column row' column', t.holder row column = t.holder row' column' → (row, column) = (row', column')

end AMDGPU.Lowering.Rows
