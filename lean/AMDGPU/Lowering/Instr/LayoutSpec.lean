import AMDGPU.Lowering.Instr.MemoryRowsSpec
import AMDGPU.Semantics.Matrix

/-!
The layouts of `ldmatrix`, `stmatrix` and `mma.sync` in terms of AMD instructions.

`ldmatrix` and `stmatrix` move 8x8 matrices of 16-bit items between LDS and the registers of a warp.
Lane `8 k + r` gives the address of row `r` of matrix `k`. An AMD lane has to know the address of the row
that it accesses, which another lane holds. `shfl.sync.idx` (`ShuffleRowExpected`) moves it. After that
each lane loads or stores its own 32 bits, by one 32-bit access or, with `.trans`, by two 16-bit ones.

`mma.sync` multiplies a 16x16 or 16x8 matrix by one with 8 columns, spread over the lanes of a warp. A matrix
instruction of the 16x16 form reads another layout. The statements say where each element is in both.
-/

namespace AMDGPU.Lowering.Rows

/-! ### `ldmatrix` and `stmatrix` -/

/-- The lane of the warp that holds the address for half `half` of the 32 bits of a lane, for matrix `k`. -/
def matrixRowLane (trans : Bool) (k : Nat) (lane : Fin 64) (half : Fin 2) : Nat :=
  8 * k + if trans then 2 * (lane.val % 4) + half.val else lane.val % 32 / 4

/-- The distance of that half from the start of the row. -/
def matrixDistance (trans : Bool) (lane : Fin 64) (half : Fin 2) : Nat :=
  2 * if trans then lane.val % 32 / 4 else 2 * (lane.val % 4) + half.val

/-- An address as the lane numbers `r` and columns `c` of `PtxSem` give it: `rows` are the row addresses that
the lanes of the warp hold, by their number in the warp. -/
def matrixItem (rows : Nat → Nat) (k r c : Nat) : Nat := rows (8 * k + r) + 2 * c

/-- Without `.trans` the two halves are one word: a lane gets items `2 (l % 4)` and `+ 1` of row `l / 4`. With
`.trans` it gets item `l / 4` of rows `2 (l % 4)` and `+ 1`. Every item of the `count` matrices belongs to one
half of one lane, so the stores of `stmatrix` do not overlap. -/
def MatrixLayoutExpected : Prop :=
  (∀ (rows : Nat → Nat) (k : Nat) (lane : Fin 64) (half : Fin 2),
    rows (matrixRowLane false k lane half) + matrixDistance false lane half =
      matrixItem rows k (lane.val % 32 / 4) (2 * (lane.val % 4) + half.val) ∧
    rows (matrixRowLane true k lane half) + matrixDistance true lane half =
      matrixItem rows k (2 * (lane.val % 4) + half.val) (lane.val % 32 / 4)) ∧
  (∀ (k : Nat) (lane : Fin 64), matrixRowLane false k lane 1 = matrixRowLane false k lane 0 ∧
    matrixDistance false lane 1 = matrixDistance false lane 0 + 2 ∧ matrixDistance false lane 0 % 4 = 0) ∧
  ∀ (trans : Bool) (count k r c : Nat), count ≤ 4 → k < count → r < 8 → c < 8 →
    ∃! at_ : Fin 32 × Fin 2, matrixRowLane trans k (at_.1.castLE (by decide)) at_.2 = 8 * k + r ∧
      matrixDistance trans (at_.1.castLE (by decide)) at_.2 = 2 * c

/-- The load of `ldmatrix` for one matrix, when `addr` holds the row address that the lane needs. The word
has the two items of the lane, the lower column first. -/
def MatrixLoadExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (addr dst next k : Nat) (rows : Fin 64 → Nat → Nat),
    (∀ lane : Fin 64, r.exec[lane] = true →
      (r.vgpr addr)[lane].toNat = rows lane (matrixRowLane false k lane 0) + matrixDistance false lane 0) →
    ∃ op, (Instr.load 1 dst (.lds addr 0)).effect r next = .memory .lgkm op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g op result →
        let m' := m.complete g i op rest result
        (∀ lane : Fin 64, r.exec[lane] = true → ∀ (half : Fin 2) (byte : Fin 2),
          m.Visible g .vector .lds
            (matrixItem (rows lane) k (lane.val % 32 / 4) (2 * (lane.val % 4) + half.val) + byte.val)
            (wordByte ((m'.wave g i).regs.vgpr dst)[lane] (2 * half.val + byte.val))) ∧
        Keeps rest.regs (m'.wave g i).regs [dst] [] ∧ m'.global = m.global ∧ m'.lds = m.lds

/-! ### `mma.sync` -/

/-- The shapes `m16n8k16`, `m16n8k8` with 16-bit factors, and `m16n8k8` with `tf32` factors. -/
inductive WarpMma | k16 | k8 | k8Wide
  deriving DecidableEq, Repr

def WarpMma.depth : WarpMma → Nat
  | .k16 => 16
  | _ => 8

/-- Items of A and of B in a lane. -/
def WarpMma.itemsA : WarpMma → Nat | .k16 => 8 | _ => 4
def WarpMma.itemsB : WarpMma → Nat | .k16 => 4 | _ => 2

/-- The row and column of item `i` of lane `l`, as in the PTX ISA and in `PtxSem`. -/
def WarpMma.atA : WarpMma → Nat → Nat → Nat × Nat
  | .k16, l, i => (l / 4 + 8 * (i / 2 % 2), 2 * (l % 4) + i % 2 + 8 * (i / 4))
  | .k8, l, i => (l / 4 + 8 * (i / 2), 2 * (l % 4) + i % 2)
  | .k8Wide, l, i => (l / 4 + 8 * (i % 2), l % 4 + 4 * (i / 2))

def WarpMma.atB : WarpMma → Nat → Nat → Nat × Nat
  | .k16, l, i => (2 * (l % 4) + i % 2 + 8 * (i / 2), l / 4)
  | .k8, l, i => (2 * (l % 4) + i, l / 4)
  | .k8Wide, l, i => (l % 4 + 4 * i, l / 4)

def WarpMma.atC (l i : Nat) : Nat × Nat := (l / 4 + 8 * (i / 2), 2 * (l % 4) + i % 2)

/-- The lane and the item that hold an element. -/
def WarpMma.placeA : WarpMma → Nat → Nat → Nat × Nat
  | .k16, r, k => (4 * (r % 8) + k % 8 / 2, k % 2 + 2 * (r / 8) + 4 * (k / 8))
  | .k8, r, k => (4 * (r % 8) + k / 2, k % 2 + 2 * (r / 8))
  | .k8Wide, r, k => (4 * (r % 8) + k % 4, r / 8 + 2 * (k / 4))

def WarpMma.placeB : WarpMma → Nat → Nat → Nat × Nat
  | .k16, k, c => (4 * c + k % 8 / 2, k % 2 + 2 * (k / 8))
  | .k8, k, c => (4 * c + k / 2, k % 2)
  | .k8Wide, k, c => (4 * c + k % 4, k / 4)

def WarpMma.placeC (r c : Nat) : Nat × Nat := (4 * (r % 8) + c / 2, c % 2 + 2 * (r / 8))

/-- Each element of the factors and of the accumulator is one item of one lane. -/
def WarpMmaLayoutExpected : Prop :=
  ∀ shape : WarpMma,
    (∀ (r : Fin 16) (k : Fin shape.depth), ∃! at_ : Fin 32 × Fin shape.itemsA,
      shape.atA at_.1 at_.2 = (r.val, k.val)) ∧
    (∀ (k : Fin shape.depth) (c : Fin 8), ∃! at_ : Fin 32 × Fin shape.itemsB,
      shape.atB at_.1 at_.2 = (k.val, c.val)) ∧
    ∀ (r : Fin 16) (c : Fin 8), ∃! at_ : Fin 32 × Fin 4, WarpMma.atC at_.1 at_.2 = (r.val, c.val)

/-- The output register and lane of element `(r, c)` in a matrix instruction of the 16x16 form. -/
def outputReg (r : Fin 16) : Nat := r.val % 4
def outputLane (r c : Fin 16) : Fin 64 := ⟨c.val + 16 * (r.val / 4), by omega⟩

/-- With the factors of the warp in the layout of the instruction, element `(r, c)` is the accumulator
plus the products of row `r` and column `c` in the order of `k`, as in `mma.sync`. The depth is 16. The shapes
with 8 leave the other 8 factors zero. Only columns 0 to 7 are used. The precision and the order of
the sum are those of the matrix core (`AlignedMatrix`). -/
def WarpMmaResultExpected : Prop :=
  ∀ (form : MatrixForm), form.large = false → form.depth = 16 →
    ∀ (dot : List (Word × Word) → Word → Word) (A : Fin 16 → Nat → Word) (B : Nat → Fin 16 → Word)
      (C : Fin 16 → Fin 16 → Word) (a b c : Nat → Lanes Word),
      (∀ (r : Fin 16), ∀ k < 16, form.factor a r k = A r k ∧ form.factor b r k = B k r) →
      (∀ r col : Fin 16, (c (outputReg r))[outputLane r col] = C r col) →
      ∀ r col : Fin 16, (form.result dot a b c (outputReg r))[outputLane r col] =
        dot ((List.range 16).map fun k => (A r k, B k col)) (C r col)

end AMDGPU.Lowering.Rows
