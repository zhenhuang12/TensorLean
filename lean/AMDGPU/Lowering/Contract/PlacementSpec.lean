import AMDGPU.Lowering.MemSpec
import AMDGPU.Lowering.Contract.LoweredSpecSpec

/-!
Expected placement of tensors, one kernel for each assumption of `Placed`. Each statement gives the
exact set of legal places in bytes. Asking less of the host admits a place the right side excludes,
and asking more excludes one it admits.
-/

namespace AMDGPU.Lowering.Contract

open Spec

/-- Bytes `a` to `a + n - 1` and `b` to `b + m - 1` are different bytes. -/
def Disjoint (a : ℤ) (n : ℕ) (b : ℤ) (m : ℕ) : Prop :=
  ∀ byte : ℤ, ¬(a ≤ byte ∧ byte < a + n ∧ b ≤ byte ∧ byte < b + m)

/-- `n` bytes from `a` lie in the 64-bit address space. -/
def InSpace (a : ℤ) (n : ℕ) : Prop := 0 ≤ a ∧ a + n ≤ 2 ^ 64

/-- One `i32` stored `place` elements after the pointer `name`. -/
def oneWord {T : Type} (name : String) (place : Layout.Expr) : TensorLayout T :=
  { shape := .scalar, tensor := fun _ => (0 : ℤ), var := .var name, f_layout := some place }

def word : SrcType := .int .w32 true

/-- The signed 32-bit argument at `offset`. -/
def signedArgument (L : Dispatch) (offset : ℕ) : ℤ := (L.kernarg.read offset).toInt

/-- The segment that holds `bytes` bytes of arguments. -/
def placementAbi (bytes : ℕ) : Abi :=
  { userSgprCount := 2, kernargBytes := bytes, kernargAlign := 8, mode := .standard }

/-! ### Elements -/

/-- Three elements of `Y` at a stride `s`, and one of `Z`. No view names a buffer. -/
def stridedLayout : Layout Unit Unit Unit where
  outputs := [
    { shape := .dim 3 fun _ => .scalar, tensor := fun _ _ => (0 : ℤ), var := fun _ => .var "Y"
      f_layout := some fun i => .mul (.lit (i : ℕ)) (.var "s") },
    oneWord "Z" (.lit 0)]

/-- Each element has bytes of its own, within one tensor and across two. The stride may be negative
and nothing is asked of the bytes between elements. -/
def ElementsApartExpected : Prop :=
  ∀ (L : Dispatch) (memory : Memory),
    let binding := Binding.ofVars [("Y", .kernarg 0 (.pointer word)), ("Z", .kernarg 8 (.pointer word)),
      ("s", .kernarg 16 (.int .w32 true))]
    let y (i : Fin 3) : ℤ := address L 0 + 4 * (i.val * signedArgument L 16)
    let z : ℤ := address L 8
    Placed ℚ binding L memory stridedLayout (placementAbi 24) {} ↔
      (∀ i, InSpace (y i) 4) ∧ InSpace z 4 ∧
      (∀ i j, i ≠ j → Disjoint (y i) 4 (y j) 4) ∧ (∀ i, Disjoint (y i) 4 z 4) ∧
      (∀ i, Disjoint (y i) 4 L.kernargBase 24) ∧ Disjoint z 4 L.kernargBase 24

/-! ### Buffers -/

/-- Elements 0 and 1 of `A`, a buffer of four, element 0 of `B`, a buffer of two, and one element of
`P`, which names no buffer. -/
def bufferLayout : Layout Unit Unit Unit where
  outputs := [
    { oneWord "A" (.lit 0) with buffer := some "A" }, { oneWord "A" (.lit 1) with buffer := some "A" },
    { oneWord "B" (.lit 0) with buffer := some "B" }, oneWord "P" (.lit 0)]

/-- Whole buffers of different tensors are apart, padding included. Two views of one buffer share it. -/
def BuffersApartExpected : Prop :=
  ∀ (L : Dispatch) (memory : Memory),
    let binding := Binding.ofVars [("A", .kernarg 0 (.pointer word)), ("B", .kernarg 8 (.pointer word)),
      ("P", .kernarg 16 (.pointer word)), ("A.shape[0]", .compileTime 4),
      ("A.stride[0]", .compileTime 1), ("B.shape[0]", .compileTime 2), ("B.stride[0]", .compileTime 1)]
    let a : ℤ := address L 0
    let b : ℤ := address L 8
    let p : ℤ := address L 16
    Placed ℚ binding L memory bufferLayout (placementAbi 24) {} ↔
      InSpace a 16 ∧ InSpace b 8 ∧ InSpace p 4 ∧
      Disjoint a 16 b 8 ∧ Disjoint a 16 p 4 ∧ Disjoint b 8 p 4 ∧
      Disjoint a 16 L.kernargBase 24 ∧ Disjoint b 8 L.kernargBase 24 ∧ Disjoint p 4 L.kernargBase 24

/-! ### Padding -/

/-- One element of `T`, a buffer of two rows of three. -/
def paddingLayout : Layout Unit Unit Unit where
  outputs := [{ oneWord "T" (.lit 0) with buffer := some "T" }]

/-- The coordinates of a buffer are different bytes, also those no view names. Rows may be in either
order and at any distance that keeps them apart. -/
def PaddingApartExpected : Prop :=
  ∀ (L : Dispatch) (memory : Memory),
    let binding := Binding.ofVars [("T", .kernarg 0 (.pointer word)), ("T.shape[0]", .compileTime 2),
      ("T.shape[1]", .compileTime 3), ("T.stride[0]", .kernarg 8 (.int .w32 true)),
      ("T.stride[1]", .compileTime 1)]
    let row (i : Fin 2) : ℤ := address L 0 + 4 * (i.val * signedArgument L 8)
    Placed ℚ binding L memory paddingLayout (placementAbi 16) {} ↔
      (∀ i, InSpace (row i) 12) ∧ Disjoint (row 0) 12 (row 1) 12 ∧
      ∀ i, Disjoint (row i) 12 L.kernargBase 16

/-! ### Cells read for addresses -/

/-- `X[offsets[0]]` is read and `Y[offsets[1]]` is written. `Y` is a buffer of two. -/
def indirectLayout : Layout Unit Unit Unit where
  inputs := [oneWord "X" (.get (.var "offsets") (.lit 0))]
  outputs := [{ oneWord "Y" (.get (.var "offsets") (.lit 1)) with buffer := some "Y" }]

/-- The stored element is apart from both offsets, the input's and its own, so storing it moves no
tensor. The rest of its buffer, which holds no result, may contain them. The offsets themselves
must be in the address space, and the input is apart from the element and its buffer. -/
def ReadsApartExpected : Prop :=
  ∀ (L : Dispatch) (memory : Memory),
    let binding := Binding.ofVars [("X", .kernarg 0 (.pointer word)), ("Y", .kernarg 8 (.pointer word)),
      ("offsets", .kernarg 16 (.pointer word)), ("Y.shape[0]", .compileTime 2),
      ("Y.stride[0]", .compileTime 1)]
    let offsets : ℕ := address L 16
    let x : ℤ := address L 0 + 4 * (memory.read offsets).toInt
    let y : ℤ := address L 8 + 4 * (memory.read (offsets + 4)).toInt
    let buffer : ℤ := address L 8
    Placed ℚ binding L memory indirectLayout (placementAbi 24) {} ↔
      InSpace x 4 ∧ InSpace y 4 ∧ InSpace buffer 8 ∧ InSpace offsets 8 ∧
      Disjoint y 4 offsets 8 ∧ Disjoint y 4 x 4 ∧ Disjoint buffer 8 x 4 ∧
      Disjoint y 4 L.kernargBase 24 ∧ Disjoint buffer 8 L.kernargBase 24

/-- An offset inside the output's buffer and outside its element is legal. The element is `Y[1]`, and
`Y[0]` holds its offset. -/
def OffsetsInPadding : Prop :=
  ∃ (L : Dispatch) (memory : Memory),
    let binding := Binding.ofVars [("X", .kernarg 0 (.pointer word)), ("Y", .kernarg 8 (.pointer word)),
      ("offsets", .kernarg 16 (.pointer word)), ("Y.shape[0]", .compileTime 2),
      ("Y.stride[0]", .compileTime 1)]
    address L 16 + 4 = address L 8 ∧ (memory.read (address L 8)).toInt = 1 ∧
      Placed ℚ binding L memory indirectLayout (placementAbi 24) {}

end AMDGPU.Lowering.Contract
