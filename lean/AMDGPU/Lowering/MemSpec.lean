import AMDGPU.Lowering.LoweredSpec
import AMDGPU.Lowering.Unsupported
import AMDGPU.Reconstruct.OutcomeSpec

/-!
What a certificate assumes of a launch and the memory at launch (`pre`), what the kernel may touch
(`access`), and what it must establish of memory at exit (`post`, `frame`). `Verified` states these
obligations for every interleaved execution of a program on a target, together with the wait states
that the target requires. A specification with an entry that has no
AMDGPU counterpart is rejected with the entry's position (`MemSpec.check`).

The kernarg segment is global memory on AMDGPU, so `pre` also says that memory holds it and that no
output overlaps it. Inputs are read from bits, so their values lie in their formats' ranges without
an assumption (`load_in_range`).
-/

namespace AMDGPU.Lowering

open Spec Spec.Numerics

/-- Two ranges of bytes have no byte in common. -/
def Apart (a : ℤ) (widthA : Width) (b : ℤ) (widthB : Width) : Prop :=
  a + widthA.bytes ≤ b ∨ b + widthB.bytes ≤ a

/-- A cell lies in the 64-bit address space. -/
def Addressable (address : ℤ) (width : Width) : Prop :=
  0 ≤ address ∧ address + width.bytes ≤ 2 ^ 64

/-- The views of the state, by position in the layout's inputs and outputs. A tensor updated in
place is in both lists, and only such a pair may share cells. -/
structure StateViews where
  inputs : List ℕ := []
  outputs : List ℕ := []

def StateViews.Shared (stateViews : StateViews) (input output : ℕ) : Prop :=
  input ∈ stateViews.inputs ∧ output ∈ stateViews.outputs

section
variable (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (binding : Binding) (L : Dispatch)
  (memory : Memory)

/-- A source variable is a multiple of `k`: a specialization the launcher checks. -/
def DivisibleAt (name : String) (k : ℕ) : Prop :=
  ∃ value z, srcVar (𝕜 := 𝕜) binding L name = some value ∧ value.toInt = some z ∧ (k : ℤ) ∣ z

/-- Element `i` of a view is the cell of `width` bytes at `address`. -/
def CellAt {T : Type} (view : TensorLayout T) (i : Index view.shape) (address : ℤ)
    (width : Width) : Prop :=
  view.f_layout.isSome ∧ ∃ target,
    eval (𝕜 := 𝕜) binding L memory (elementExpr view i) = some (.pointer address target) ∧
    target.width? = some width

/-- Extent and stride of each dimension of a tensor argument, where the binding gives them. -/
def bufferDims (name : String) : Option (List (ℤ × ℤ)) :=
  let field (kind : String) (k : ℕ) : String := name ++ "." ++ kind ++ "[" ++ toString k ++ "]"
  let number (srcName : String) : Option ℤ :=
    (srcVar (𝕜 := 𝕜) binding L srcName).bind SrcValue.toInt
  let rank := ((List.range 8).takeWhile fun k => (binding (field "shape" k)).isSome).length
  if rank = 0 then none else
    (List.range rank).mapM fun k => do return (← number (field "shape" k), ← number (field "stride" k))

/-- The pointer, element type and element count of memory the host allocates for a view. They are
computed from the launch's arguments alone. -/
def allocation {T : Type} (view : TensorLayout T) : Option (ℤ × SrcType × ℤ) := do
  let (base, count) ← view.allocated
  let unread : Memory := fun _ => 0
  if cellsRead (𝕜 := 𝕜) binding L unread base ++ cellsRead (𝕜 := 𝕜) binding L unread count ≠ [] then
    none
  let .pointer address target ← eval (𝕜 := 𝕜) binding L unread base | none
  return (address, target, ← (eval (𝕜 := 𝕜) binding L unread count).bind SrcValue.toInt)

/-- The cell at coordinates `c` of the buffer a view lies in, padding included. -/
def BufferCellAt {T : Type} (view : TensorLayout T) (c : List ℤ) (address : ℤ) (width : Width) :
    Prop :=
  (∃ name base target dims, view.buffer = some name ∧
    srcVar (𝕜 := 𝕜) binding L name = some (.pointer base target) ∧ target.width? = some width ∧
    bufferDims 𝕜 binding L name = some dims ∧ List.Forall₂ (fun k dim => 0 ≤ k ∧ k < dim.1) c dims ∧
    address = base + (List.zipWith (fun k dim => k * dim.2) c dims).sum * width.bytes) ∨
  (∃ base target count k, allocation 𝕜 binding L view = some (base, target, count) ∧
    target.width? = some width ∧ c = [k] ∧ 0 ≤ k ∧ k < count ∧ address = base + k * width.bytes)

def BufferCell {T : Type} (view : TensorLayout T) (address : ℤ) (width : Width) : Prop :=
  ∃ c, BufferCellAt 𝕜 binding L view c address width

/-- A cell that evaluating some element's place or value loads. -/
def ReadCell {T : Type} (view : TensorLayout T) (address : ℤ) (width : Width) : Prop :=
  ∃ i, (address, width) ∈ cellsRead (𝕜 := 𝕜) binding L memory (elementExpr view i)

/-- A cell of an element or of the buffer around it. -/
def Occupies {T : Type} (view : TensorLayout T) (address : ℤ) (width : Width) : Prop :=
  (∃ i, CellAt 𝕜 binding L memory view i address width) ∨ BufferCell 𝕜 binding L view address width

/-- A cell of the kernarg segment. -/
def KernargCell (abi : Abi) (address : ℤ) (width : Width) : Prop :=
  width = .w8 ∧ ∃ k < abi.kernargBytes, address = L.kernargBase + k

/-- How the host places a kernel's tensors: in the address space, with outputs over cells of their
own. Inputs may overlap each other, and a state updated in place is both input and output. -/
structure Placed {State In Out : Type} (layout : Layout State In Out) (abi : Abi)
    (stateViews : StateViews) : Prop where
  inputs : ∀ view ∈ layout.inputs, ∀ a w, Occupies 𝕜 binding L memory view a w ∨
    ReadCell 𝕜 binding L memory view a w → Addressable a w
  outputs : ∀ view ∈ layout.outputs, ∀ a w, Occupies 𝕜 binding L memory view a w ∨
    ReadCell 𝕜 binding L memory view a w → Addressable a w
  /-- an output overlaps no input other than the state it updates -/
  apartInputs : ∀ (k j : ℕ) output input, layout.outputs[k]? = some output →
    layout.inputs[j]? = some input → ¬stateViews.Shared j k → ∀ a w b v,
    Occupies 𝕜 binding L memory output a w → Occupies 𝕜 binding L memory input b v → Apart a w b v
  /-- two elements are never stored in overlapping cells -/
  apartElements : ∀ (k l : ℕ) (one two : TensorLayout (Outcome State In Out)),
    layout.outputs[k]? = some one → layout.outputs[l]? = some two → ∀ i j a w b v,
    CellAt 𝕜 binding L memory one i a w → CellAt 𝕜 binding L memory two j b v →
    (k = l → ¬HEq i j) → Apart a w b v
  /-- the buffers of different tensors do not overlap, nor does a buffer overlap itself -/
  apartBuffers : ∀ one ∈ layout.outputs, ∀ two ∈ layout.outputs, two.buffer ≠ one.buffer →
    ∀ a w b v, BufferCell 𝕜 binding L one a w → Occupies 𝕜 binding L memory two b v → Apart a w b v
  apartPadding : ∀ view ∈ layout.outputs, ∀ c d a b w, BufferCellAt 𝕜 binding L view c a w →
    BufferCellAt 𝕜 binding L view d b w → c ≠ d → Apart a w b w
  /-- storing an output does not change where any tensor is -/
  apartReads : ∀ output ∈ layout.outputs, ∀ a w b v, (∃ i, CellAt 𝕜 binding L memory output i a w) →
    (∃ input ∈ layout.inputs, ReadCell 𝕜 binding L memory input b v) ∨
    (∃ other ∈ layout.outputs, ReadCell 𝕜 binding L memory other b v) → Apart a w b v
  /-- the runtime allocates the kernarg segment apart from every output -/
  apartKernarg : ∀ output ∈ layout.outputs, ∀ a w b v, Occupies 𝕜 binding L memory output a w →
    KernargCell L abi b v → Apart a w b v

end

/-- A kernel's specification at every size, with what its compilation and launch fix. -/
structure MemSpec where
  Sizes : Type
  State : Sizes → Type
  In : Sizes → Type
  Out : Sizes → Type
  spec : (sizes : Sizes) → KernelSpec (In sizes) (Out sizes) (State sizes)
  binding : Binding
  abi : Abi
  /-- the workgroup the kernel is launched with -/
  groupSize : Extent
  /-- values the compiled kernel is specialized on (Triton's `tt.divisibility`) -/
  divisibleBy : List (String × ℕ) := []
  stateViews : StateViews := {}

namespace MemSpec

variable (S : MemSpec) (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (L : Dispatch) (before : Memory)

/-- Rejects the entries of the specification at `sizes` that have no AMDGPU counterpart. -/
def check (sizes : S.Sizes) : Except (List Rejection) Unit :=
  match (S.spec sizes).Layout with
  | some layout => layout.check
  | none => .ok ()

def Holds (sizes : S.Sizes) (state : S.State sizes) (input : S.In sizes) : Prop :=
  LaunchHolds 𝕜 (S.spec sizes) S.binding L state input before

/-- What a launch assumes. Some size, state and input is in memory, and every one that is has its
tensors placed as the host places them. -/
structure pre : Prop where
  groupSize : L.groupSize = S.groupSize
  legal : L.Legal S.abi
  divisible : ∀ entry ∈ S.divisibleBy, DivisibleAt 𝕜 S.binding L entry.1 entry.2
  kernarg : L.KernargIn S.abi before
  holds : ∃ sizes state input, S.Holds 𝕜 L before sizes state input
  placed : ∀ sizes state input, S.Holds 𝕜 L before sizes state input →
    ∀ layout, (S.spec sizes).Layout = some layout →
      Placed 𝕜 S.binding L before layout S.abi S.stateViews

/-- Memory at exit holds the results for every size. -/
def post {μ : Type} [MemRead μ 𝕜] (after : μ) : Prop :=
  ∀ sizes, Computes 𝕜 (S.spec sizes) S.binding L before after

/-- `byte` is in a cell that satisfies `cell`, at some size the launch holds. -/
def ByteOf (cell : (sizes : S.Sizes) → Layout (S.State sizes) (S.In sizes) (S.Out sizes) →
    ℤ → Width → Prop) (byte : ℕ) : Prop :=
  ∃ sizes state input layout a w, S.Holds 𝕜 L before sizes state input ∧
    (S.spec sizes).Layout = some layout ∧ cell sizes layout a w ∧ a ≤ byte ∧ byte < a + w.bytes

/-- The bytes a launch gives the kernel to write: its outputs, their padding and its workspace. -/
def Writable (byte : ℕ) : Prop :=
  S.ByteOf 𝕜 L before (fun _ layout a w =>
    ∃ view ∈ layout.outputs, Occupies 𝕜 S.binding L before view a w) byte

/-- The bytes a launch gives the kernel to read: the kernarg segment, its tensors and the arrays
that say where they are. -/
def Readable (byte : ℕ) : Prop :=
  (∃ k < S.abi.kernargBytes, byte = L.kernargBase + k) ∨ S.Writable 𝕜 L before byte ∨
  S.ByteOf 𝕜 L before (fun _ layout a w =>
    (∃ view ∈ layout.inputs, Occupies 𝕜 S.binding L before view a w ∨
      ReadCell 𝕜 S.binding L before view a w) ∨
    ∃ view ∈ layout.outputs, ReadCell 𝕜 S.binding L before view a w) byte

def access : Access where
  readable := S.Readable 𝕜 L before
  writable := S.Writable 𝕜 L before
  ldsBytes := S.abi.ldsBytes

/-- No other byte changes. -/
def frame (after : Memory) : Prop := ∀ byte, ¬S.Writable 𝕜 L before byte → after byte = before byte

/-- A program meets the specification on `target`. Every entry has an AMDGPU counterpart, a launch
exists, and from every launch state, on either firmware, every execution respects the wait states, is
free of faults and deadlock, ends, and leaves right results and an unchanged frame. No execution has a
race, except that waves may store one number to one LDS word (`Pending.SameWord`), as PTX admits it.
Executions may end in different memories. -/
structure Verified (target : Target) (program : Program) (entry : ℕ) : Prop where
  supported : ∀ sizes, S.check sizes = .ok ()
  satisfiable : ∃ L before, S.pre 𝕜 L before
  correct : ∀ firmware L before, S.pre 𝕜 L before →
    ∀ waves (start : Machine L.Group waves), L.Starts S.abi firmware entry before start →
    start.Meets target program (S.access 𝕜 L before) (fun _ => False)
      (fun after => S.post 𝕜 L before after ∧ S.frame 𝕜 L before after) (fun _ _ => True)

end MemSpec

end AMDGPU.Lowering
