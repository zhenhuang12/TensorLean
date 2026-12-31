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

end AMDGPU
