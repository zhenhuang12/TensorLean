import AMDGPU.Lowering.MemSpec
import AMDGPU.Lowering.Contract.LoweredSpecSpec

/-!
Expected proof obligations of a kernel, on one that copies a vector, one that updates a cell in
place and views with buffers. The statements name bytes of memory, arguments and machine states.
-/

namespace AMDGPU.Lowering.Contract

open Spec

/-! ### A kernel that copies `n` words from `X` to `Y` -/

def copySpec (n : ℕ) : KernelSpec (Fin n → ℤ) (Fin n → ℤ) where
  f_math _ x := x
  Layout := some
    { inputs := [wordsAt "X" n fun launch => launch.2,
        { shape := .scalar, tensor := fun _ => (n : ℤ), var := .var "n", f_layout := none }]
      outputs := [wordsAt "Y" n fun outcome => outcome.output] }

/-- Its size is an argument that the compiled kernel needs to be a multiple of 4. -/
def copyKernel : MemSpec where
  Sizes := ℕ
  State _ := Unit
  In n := Fin n → ℤ
  Out n := Fin n → ℤ
  spec := copySpec
  binding := .ofVars [("Y", .kernarg 0 (.pointer (.int .w32 true))),
    ("X", .kernarg 8 (.pointer (.int .w32 true))), ("n", .kernarg 16 (.int .w32 true))]
  abi := { userSgprCount := 2, kernargBytes := 24, kernargAlign := 8, mode := .standard }
  groupSize := ⟨64, 1, 1⟩
  divisibleBy := [("n", 4)]

/-- `byte` is one of the `count` bytes from `start`. -/
def InRange (start count byte : ℕ) : Prop := start ≤ byte ∧ byte < start + count

/-- The size argument. -/
def copySize (L : Dispatch) : ℤ := (L.kernarg.read 16).toInt

/-- A launch passes a size, tensors in the address space and an output that shares no byte with the
input or with the kernarg segment. The input needs no assumption on its values. -/
def PreExpected : Prop :=
  ∀ (L : Dispatch) (before : Memory), copyKernel.pre ℚ L before ↔
    L.groupSize = ⟨64, 1, 1⟩ ∧ L.Legal copyKernel.abi ∧ L.KernargIn copyKernel.abi before ∧
    (4 : ℤ) ∣ copySize L ∧ ∃ n : ℕ, copySize L = n ∧
      ∀ i < n, address L 8 + 4 * i + 4 ≤ 2 ^ 64 ∧ address L 0 + 4 * i + 4 ≤ 2 ^ 64 ∧
        ∀ byte, InRange (address L 0 + 4 * i) 4 byte →
          ¬InRange (address L 8) (4 * n) byte ∧ ¬InRange L.kernargBase 24 byte

/-- Every word of `Y` at exit is the word of `X` at launch. -/
def PostExpected : Prop :=
  ∀ (L : Dispatch) (before after : Memory) (n : ℕ), copySize L = n →
    (copyKernel.post ℚ L before after ↔
      ∀ i < n, after.read (address L 0 + 4 * i) = before.read (address L 8 + 4 * i))

/-- The kernel may write `Y` alone, may read `X`, `Y` and its arguments, and leaves every byte
outside `Y` as it was. -/
def FootprintExpected : Prop :=
  ∀ (L : Dispatch) (before after : Memory) (n : ℕ), copySize L = n →
    let access := copyKernel.access ℚ L before
    (∀ byte, access.writable byte ↔ InRange (address L 0) (4 * n) byte) ∧
    (∀ byte, access.readable byte ↔ InRange L.kernargBase 24 byte ∨
      InRange (address L 0) (4 * n) byte ∨ InRange (address L 8) (4 * n) byte) ∧
    access.ldsBytes = 0 ∧
    (copyKernel.frame ℚ L before after ↔
      ∀ byte, ¬InRange (address L 0) (4 * n) byte → after byte = before byte)

/-- Some launch that copies four words meets the assumptions. -/
def LaunchExists : Prop :=
  ∃ (L : Dispatch) (before : Memory), copySize L = 4 ∧ copyKernel.pre ℚ L before

/-! ### Places -/

/-- The cell `Y[0]` is increased. The state is the first input and the first output. -/
def incrementSpec : KernelSpec Unit Unit (Fin 1 → ℤ) where
  f_machine y _ i := y i + 1
  Layout := some
    { inputs := [wordsAt "Y" 1 fun launch => launch.1]
      outputs := [wordsAt "Y" 1 fun outcome => outcome.state] }

def incrementKernel (stateViews : StateViews) : MemSpec where
  Sizes := Unit
  State _ := Fin 1 → ℤ
  In _ := Unit
  Out _ := Unit
  spec _ := incrementSpec
  binding := .ofVars [("Y", .kernarg 0 (.pointer (.int .w32 true)))]
  abi := { userSgprCount := 2, kernargBytes := 8, kernargAlign := 8, mode := .standard }
  groupSize := ⟨64, 1, 1⟩
  stateViews

/-- An output may lie over an input only where both are declared the state. -/
def InPlaceExpected : Prop :=
  (∃ L before, (incrementKernel { inputs := [0], outputs := [0] }).pre ℚ L before) ∧
  ∀ L before, ¬(incrementKernel {}).pre ℚ L before

/-- A tensor with a shape and strides owns the padding between its rows. A tensor at a raw pointer
owns the elements the host allocates. A view that names neither has no buffer. -/
def BufferExpected : Prop :=
  ∀ (L : Dispatch) (a : ℤ) (width : Width),
    let binding := Binding.ofVars [("T", .kernarg 0 (.pointer (.float .bf16))),
      ("T.shape[0]", .compileTime 2), ("T.shape[1]", .compileTime 3),
      ("T.stride[0]", .kernarg 8 (.int .w32 true)), ("T.stride[1]", .compileTime 1),
      ("p", .kernarg 16 (.pointer (.int .w32 true))), ("n", .kernarg 24 (.int .w32 true))]
    let plain : TensorLayout Unit :=
      { shape := .scalar, tensor := fun _ => (0 : ℤ), var := .var "p", f_layout := some (.lit 0) }
    let cell (view : TensorLayout Unit) : Prop := BufferCell ℚ binding L view a width
    (cell { plain with buffer := some "T" } ↔ width = .w16 ∧ ∃ i j : ℤ, 0 ≤ i ∧ i < 2 ∧ 0 ≤ j ∧
      j < 3 ∧ a = address L 0 + 2 * (i * (L.kernarg.read 8).toInt + j)) ∧
    (cell { plain with allocated := some (.var "p", .var "n") } ↔ width = .w32 ∧
      ∃ k : ℤ, 0 ≤ k ∧ k < (L.kernarg.read 24).toInt ∧ a = address L 16 + 4 * k) ∧
    ¬cell plain ∧ ¬cell { plain with buffer := some "p" }

/-- An element whose place is read from an array depends on that array's cell. -/
def ReadCellExpected : Prop :=
  ∀ (L : Dispatch) (memory : Memory) (a : ℤ) (width : Width),
    let binding := Binding.ofVars [("X", .kernarg 0 (.pointer (.int .w32 true))),
      ("offsets", .kernarg 8 (.pointer (.int .w32 true)))]
    let view : TensorLayout ℤ := { shape := .scalar, tensor := id, var := .var "X"
                                   f_layout := some (.get (.var "offsets") (.lit 2)) }
    (ReadCell ℚ binding L memory view a width ↔ a = address L 8 + 8 ∧ width = .w32) ∧
    (CellAt ℚ binding L memory view () a width ↔
      a = address L 0 + 4 * (memory.read (address L 8 + 8)).toInt ∧ width = .w32)

/-! ### Verified programs -/

/-- What a verified copy kernel gives for any interleaving of any launch on any firmware: the wait
states of the target, no fault, no race but stores of one number to an LDS cell, an end, and at every end the copy with all other bytes
unchanged, in whatever order the L2 caches are written back. -/
def VerifiedExpected : Prop :=
  ∀ (target : Target) (program : Program) (entry : ℕ), copyKernel.Verified ℚ target program entry →
    ∀ (L : Dispatch) (before : Memory) (n : ℕ), copySize L = n → copyKernel.pre ℚ L before →
    ∀ firmware waves (start : Machine L.Group waves), L.Starts copyKernel.abi firmware entry before start →
      (∀ g i list m, start.Issued program g i list m → Instr.wellSpaced target list = true) ∧
      (∃ m, Machine.Reachable program start m ∧ m.Finished) ∧
      ∀ m, Machine.Reachable program start m → m.Harmless ∧
        (∀ g i, ¬(m.wave g i).Faulty program (copyKernel.access ℚ L before)) ∧
        (m.Finished → ∀ memory, m.Leaves memory →
          (∀ i < n, memory.read (address L 0 + 4 * i) = before.read (address L 8 + 4 * i)) ∧
          ∀ byte, ¬InRange (address L 0) (4 * n) byte → memory byte = before byte)

/-- A program that ends at once. -/
def exitProgram : Program := fun _ => some (.endpgm, 1)

/-- A kernel with no result, launched with any grid. -/
def emptyKernel : MemSpec where
  Sizes := Unit
  State _ := Unit
  In _ := Unit
  Out _ := Unit
  spec _ := { Layout := some {} }
  binding := .ofVars []
  abi := { userSgprCount := 2, kernargBytes := 8, kernargAlign := 8, mode := .standard }
  groupSize := ⟨64, 1, 1⟩

/-- Ending at once is right for a kernel with no result and wrong for the copy. -/
def ExitProgramExpected : Prop :=
  ∀ target entry, emptyKernel.Verified ℚ target exitProgram entry ∧
    ¬copyKernel.Verified ℚ target exitProgram entry

/-- A program that does right by memory but breaks a wait state is not verified: it is `exitProgram`
after a DPP move that follows the write of its source at once. -/
def UnspacedRejected : Prop :=
  let list : List Instr := [.vop1 .mov 0 (.scalar (.lit 0)), .movDpp 1 0 .rowHalfMirror, .endpgm]
  ∀ target, ¬emptyKernel.Verified ℚ target (fun pc => list[pc]?.map (·, 1)) 0

/-- No program is verified against assumptions that no launch meets: here an update in place whose
state is not declared. -/
def UnsatisfiableRejected : Prop :=
  ∀ target program entry, ¬(incrementKernel {}).Verified ℚ target program entry

end AMDGPU.Lowering.Contract
