import AMDGPU.Semantics.Device

/-! Layout of BF16 matrix products over registers and lanes (CDNA3 and CDNA4, section 7.1.4). -/

namespace AMDGPU

abbrev Lanes (α : Type) := Vector α 64

/-- The BF16 shapes `M x N x K`. All have one block and `M = N`. -/
inductive MfmaShape | m32x32x16 | m32x32x8 | m16x16x16
  deriving DecidableEq, Repr

namespace MfmaShape

/-- `M`, which equals `N`. -/
def side : MfmaShape → Nat
  | .m32x32x16 | .m32x32x8 => 32
  | .m16x16x16 => 16

/-- `K`. -/
def depth : MfmaShape → Nat
  | .m32x32x16 | .m16x16x16 => 16
  | .m32x32x8 => 8

/-- `K_L`, the values of `k` that one lane holds. -/
def perLane (shape : MfmaShape) : Nat := shape.depth * shape.side / 64

def inputRegs (shape : MfmaShape) : Nat := shape.perLane / 2
def outputRegs (shape : MfmaShape) : Nat := shape.side * shape.side / 64

/-- Passes of 4 cycles, from table 28. -/
def passes : MfmaShape → Nat
  | .m32x32x16 | .m32x32x8 => 8
  | .m16x16x16 => 4

/-- `A[line, k]` or `B[k, line]`: item `k % K_L` of lane `line + M * (k / K_L)`. -/
def factor (shape : MfmaShape) (regs : Nat → Lanes Word) (line k : Nat) : Half :=
  let item := k % shape.perLane
  let lane := Fin.ofNat 64 (line + shape.side * (k / shape.perLane))
  (regs (item / 2))[lane].extractLsb' (16 * (item % 2)) 16

/-- `D[i, j]` is in register `i % 4 + 4 * (i / (4 * M_I))` of lane `j + N * (i / 4 % M_I)`, where
`M_I = 64 / N`. This is the inverse for the row. -/
def row (shape : MfmaShape) (reg : Nat) (lane : Fin 64) : Nat :=
  4 * (64 / shape.side) * (reg / 4) + 4 * (lane.val / shape.side) + reg % 4

/-- Register `reg` of `D = A * B + C`, where `dot` adds the products of one element to its addend. -/
def result (shape : MfmaShape) (dot : List (Half × Half) → Word → Word)
    (a b c : Nat → Lanes Word) (reg : Nat) : Lanes Word :=
  Vector.ofFn fun lane =>
    dot
      ((List.range shape.depth).map fun k =>
        (shape.factor a (shape.row reg lane) k, shape.factor b (lane.val % shape.side) k))
      (c reg)[lane]

/-- Every output element is stored once: `row` inverts the documented layout. -/
example : ∀ shape ∈ [m32x32x16, m32x32x8, m16x16x16], ∀ i < shape.side, ∀ j < shape.side,
    let group := 64 / shape.side
    let reg := i % 4 + 4 * (i / (4 * group))
    let lane := j + shape.side * (i / 4 % group)
    reg < shape.outputRegs ∧ shape.row reg (Fin.ofNat 64 lane) = i ∧ lane % shape.side = j := by
  decide +kernel

end MfmaShape

/-- A matrix product with one block. `large` selects 32 rows and columns over 16. `deep` selects the
shapes that only gfx950 has, with twice as many products for each element in 16-bit formats and for integers, and
four times as many in 8-bit floating-point formats. `clamp` is `FP16_OVFL`. -/
structure MatrixForm where
  format : MatrixFormat
  large : Bool
  deep : Bool := false
  clamp : Bool := false
  deriving DecidableEq, Repr

namespace MatrixForm

def side (form : MatrixForm) : Nat := if form.large then 32 else 16

def itemBits (form : MatrixForm) : Nat :=
  match form.format with
  | .f32 | .f32Flush => 32
  | .f16 | .bf16 => 16
  | .fp8 .. | .i8 => 8

/-- The values of `k` that one lane holds. -/
def perLane (form : MatrixForm) : Nat :=
  match form.format with
  | .f32 | .f32Flush => 1
  | .f16 | .bf16 => if form.deep then 8 else 4
  | .fp8 .. => if form.deep then 32 else 8
  | .i8 => if form.deep then 16 else 8

def depth (form : MatrixForm) : Nat := form.perLane * 64 / form.side
def inputRegs (form : MatrixForm) : Nat := form.perLane * form.itemBits / 32
def outputRegs (form : MatrixForm) : Nat := form.side * form.side / 64

/-- Passes of 4 cycles, from table 28. -/
def passes (form : MatrixForm) : Nat :=
  match form.format, form.large, form.deep with
  | .f32, true, _ | .f32Flush, true, _ | .fp8 .., true, true => 16
  | .f32, false, _ | .f32Flush, false, _ | .fp8 .., false, true | _, true, _ => 8
  | _, false, _ => 4

/-- Where a lane holds the value for `k`, and in which group of `side` lanes. The deep products of 8-bit formats
fill half of the registers of all groups first (section 7.1.5.1 of the CDNA4 manual). -/
def place (form : MatrixForm) (k : Nat) : Nat × Nat :=
  match form.format, form.deep with
  | .fp8 .., true => (k % 16 + 16 * (k / 16 / (64 / form.side)), k / 16 % (64 / form.side))
  | _, _ => (k % form.perLane, k / form.perLane)

/-- `A[line, k]` or `B[k, line]`, laid out as in `MfmaShape.factor`. -/
def factor (form : MatrixForm) (regs : Nat → Lanes Word) (line k : Nat) : Word :=
  let bit := (form.place k).1 * form.itemBits
  let lane := Fin.ofNat 64 (line + form.side * (form.place k).2)
  (regs (bit / 32))[lane] >>> (bit % 32) &&& BitVec.ofNat 32 (2 ^ form.itemBits - 1)

/-- The row of an element of the result, as in `MfmaShape.row`. -/
def row (form : MatrixForm) (reg : Nat) (lane : Fin 64) : Nat :=
  4 * (64 / form.side) * (reg / 4) + 4 * (lane.val / form.side) + reg % 4

/-- Register `reg` of `D = A * B + C`. -/
def result (form : MatrixForm) (dot : List (Word × Word) → Word → Word)
    (a b c : Nat → Lanes Word) (reg : Nat) : Lanes Word :=
  Vector.ofFn fun lane =>
    dot
      ((List.range form.depth).map fun k =>
        (form.factor a (form.row reg lane) k, form.factor b (lane.val % form.side) k))
      (c reg)[lane]

/-- The scale of row or column `line` for products `32 * block` to `32 * block + 31` (section 7.2.1 of the CDNA4
manual): byte `part` of a register. -/
def scale (form : MatrixForm) (source : Lanes Word) (part : Fin 4) (line block : Nat) : Word :=
  (source[Fin.ofNat 64 (line + form.side * block)].extractLsb' (8 * part.val) 8).setWidth 32

/-- `MatrixForm.result` for a product with block scales. -/
def scaledResult (form : MatrixForm) (dot : List (Word × Word) → List (Word × Word) → Word → Word)
    (a b c : Nat → Lanes Word) (scaleA scaleB : Lanes Word × Fin 4) (reg : Nat) : Lanes Word :=
  Vector.ofFn fun lane =>
    dot
      ((List.range form.depth).map fun k =>
        (form.factor a (form.row reg lane) k, form.factor b (lane.val % form.side) k))
      ((List.range (form.depth / 32)).map fun block =>
        (form.scale scaleA.1 scaleA.2 (form.row reg lane) block,
          form.scale scaleB.1 scaleB.2 (lane.val % form.side) block))
      (c reg)[lane]

end MatrixForm

end AMDGPU
