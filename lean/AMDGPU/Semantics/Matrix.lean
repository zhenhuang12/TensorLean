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
shapes of 16-bit formats that only gfx950 has, with twice as many products for each element. -/
structure MatrixForm where
  format : MatrixFormat
  large : Bool
  deep : Bool := false
  deriving DecidableEq, Repr

namespace MatrixForm

def side (form : MatrixForm) : Nat := if form.large then 32 else 16

def itemBits (form : MatrixForm) : Nat :=
  match form.format with
  | .f32 => 32
  | .f16 | .bf16 => 16
  | .fp8 .. => 8

/-- The values of `k` that one lane holds. -/
def perLane (form : MatrixForm) : Nat :=
  match form.format with
  | .f32 => 1
  | .f16 | .bf16 => if form.deep then 8 else 4
  | .fp8 .. => 8

def depth (form : MatrixForm) : Nat := form.perLane * 64 / form.side
def inputRegs (form : MatrixForm) : Nat := form.perLane * form.itemBits / 32
def outputRegs (form : MatrixForm) : Nat := form.side * form.side / 64

/-- Passes of 4 cycles, from table 28. -/
def passes (form : MatrixForm) : Nat :=
  match form.format, form.large with
  | .f32, true => 16
  | .f32, false | _, true => 8
  | _, false => 4

/-- `A[line, k]` or `B[k, line]`, laid out as in `MfmaShape.factor`. -/
def factor (form : MatrixForm) (regs : Nat → Lanes Word) (line k : Nat) : Word :=
  let bit := k % form.perLane * form.itemBits
  let lane := Fin.ofNat 64 (line + form.side * (k / form.perLane))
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

end MatrixForm

end AMDGPU
