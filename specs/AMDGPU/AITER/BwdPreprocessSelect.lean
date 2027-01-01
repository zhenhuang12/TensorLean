import AMDGPU.Target
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
Which compiled `_bwd_preprocess` a call of AITER's `bwd` or `varlen_bwd` launches. Three choices are
made, with sources given for AITER `581579ab` (gfx950) and `e7d2453f` (gfx942) and Triton 3.8.0.

* The arguments, `flash_attn_triton_amd/bwd.py:4470-4790`: `HEAD_DIM_V` and `ACTUAL_HEAD_DIM_V`
  from the head size, `IS_VARLEN` from the layout, strides from `torch.Tensor.stride`, and `Delta`
  allocated contiguously by `interface_v2.py:284` and `:628`.
* Triton's specialisation of each argument, `triton/runtime/jit.py:414` and `native_specialize_impl`:
  the integer 1 becomes a constant, other integers are 32-bit if they fit and 64-bit otherwise, with
  `tt.divisibility = 16` where 16 divides them. A pointer has that attribute if 16 divides it, and
  `tt.pointer_range = 32` if its storage has at most `2^31 - 1` bytes
  (`triton/backends/amd/compiler.py:217`).
* The tuning config, `bwd.py:48-760`: with `FLASH_ATTENTION_TRITON_AMD_AUTOTUNE` on, its default,
  Triton times every config of the device and keeps the fastest, so each one may run.

Compiling every combination of argument kinds with 32-bit integers shows that the code object depends
on fewer properties, which are the fields of `Variant`. That is an observation about the compiler,
recorded with the digests in `docs/amdgpu/evidence/bwd-preprocess-variants.md`. What is proved here is
that every launch in the domain has a variant in the finite list `variants`.
-/

namespace AMDGPU.AITER.BwdPreprocess.Select

/-- How Triton passes an integer argument. -/
inductive IntKind where
  /-- The value 1 is compiled in. -/
  | one
  | int32 (divisible : Bool)
  | int64 (divisible : Bool)
  deriving DecidableEq, Repr

def IntKind.of (value : Int) : IntKind :=
  if value = 1 then .one
  else if -2 ^ 31 ≤ value ∧ value < 2 ^ 31 then .int32 (value % 16 = 0)
  else .int64 (value % 16 = 0)

/-- How Triton passes a pointer: `tt.divisibility` and `tt.pointer_range`. -/
structure PointerKind where
  divisible : Bool
  within2GB : Bool
  deriving DecidableEq, Repr

/-- A tensor as Triton sees it. -/
structure Pointer where
  address : Nat
  storageBytes : Nat

def PointerKind.of (pointer : Pointer) : PointerKind :=
  ⟨pointer.address % 16 = 0, pointer.storageBytes ≤ 2 ^ 31 - 1⟩

/-- Strides of `Out` or `DO` in elements, by batch, head and query. -/
structure Strides where
  batch : Int
  head : Int
  query : Int

/-- A call of `bwd`, or of `varlen_bwd` with its rows. -/
structure Call where
  batch : Nat
  heads : Nat
  headDim : Nat
  /-- `max_seqlen_q`, which is the common length of a dense batch. -/
  longest : Nat
  /-- For a varlen batch, the total of rows and `cu_seqlens_q`. -/
  packed : Option (Nat × Pointer)
  out : Pointer
  dOut : Pointer
  delta : Pointer
  outStrides : Strides
  dOutStrides : Strides

/-- The integer arguments of `_bwd_preprocess` that are not constants of the source. -/
structure Arguments where
  outStrides : Strides
  dOutStrides : Strides
  deltaBatch : Int
  deltaHead : Int
  longest : Int

/-- What `attention_backward_triton_impl` passes. A varlen batch has batch strides 0. `Delta` has shape
`(batch, heads, longest)` or `(heads, rows)`. -/
def Call.arguments (call : Call) : Arguments :=
  match call.packed with
  | none => ⟨call.outStrides, call.dOutStrides, call.heads * call.longest, call.longest, call.longest⟩
  | some (rows, _) => ⟨{ call.outStrides with batch := 0 }, { call.dOutStrides with batch := 0 }, 0,
      rows, call.longest⟩

/-- The domain of FA2's `flash_bwd_dot_do_o_kernel_spec` for the head-size instance 128, for the
arguments the two kernels share: head sizes that are multiples of 8 above 96, tensors whose rows are
aligned to 16 bytes, no negative strides, and a grid with a workgroup. A varlen batch may give
`max_seqlen_q` any value from its longest sequence on. -/
structure InDomain (call : Call) : Prop where
  headDim : 96 < call.headDim ∧ call.headDim ≤ 128 ∧ call.headDim % 8 = 0
  grid : 0 < call.batch ∧ 0 < call.heads ∧ 0 < call.longest
  aligned : call.out.address % 16 = 0 ∧ call.dOut.address % 16 = 0 ∧ call.delta.address % 16 = 0
  outStrides : ∀ s ∈ [call.outStrides.batch, call.outStrides.head, call.outStrides.query],
    0 ≤ s ∧ s % 8 = 0
  dOutStrides : ∀ s ∈ [call.dOutStrides.batch, call.dOutStrides.head, call.dOutStrides.query],
    0 ≤ s ∧ s % 8 = 0

/-- The strides of the inputs in the order of the signature. -/
def Arguments.strides (a : Arguments) : List Int :=
  [a.outStrides.batch, a.outStrides.head, a.outStrides.query, a.dOutStrides.batch, a.dOutStrides.head,
    a.dOutStrides.query]

/-- Which strides of the inputs are passed in 64 bits: bit `k` is set for stride `k` of the signature. -/
def wideBits : List Int → Nat
  | [] => 0
  | stride :: rest => (if 2 ^ 31 ≤ stride then 1 else 0) + 2 * wideBits rest

def Call.wide (call : Call) : Nat := wideBits call.arguments.strides

/-- The lengths and the strides of `Delta` fit 32 bits. Strides of the inputs may be larger. -/
def Arguments.LengthsFit (a : Arguments) : Prop :=
  ∀ value ∈ [a.deltaBatch, a.deltaHead, a.longest], -2 ^ 31 ≤ value ∧ value < 2 ^ 31

/-- Every integer argument fits 32 bits. -/
def Arguments.Fit (a : Arguments) : Prop :=
  ∀ value ∈ [a.outStrides.batch, a.outStrides.head, a.outStrides.query, a.dOutStrides.batch,
    a.dOutStrides.head, a.dOutStrides.query, a.deltaBatch, a.deltaHead, a.longest],
    -2 ^ 31 ≤ value ∧ value < 2 ^ 31

inductive HeadDim | d104 | d112 | d120 | d128
  deriving DecidableEq, Repr

def HeadDim.value : HeadDim → Nat
  | d104 => 104 | d112 => 112 | d120 => 120 | d128 => 128

/-- What the lengths of a batch change in the code. -/
inductive Lengths where
  /-- One query and one head, so all strides of `Delta` are constants. -/
  | single
  | oneQuery
  | general
  /-- 16 divides the length, which matters only if it divides no stride of either input. -/
  | multiple
  | packed (oneRow oneLongest offsetsWithin2GB : Bool)
  deriving DecidableEq, Repr

/-- The properties of a launch that its code object depends on, besides target and config. -/
structure Variant where
  headDim : HeadDim
  outWithin2GB : Bool
  dOutWithin2GB : Bool
  deltaWithin2GB : Bool
  /-- 16 divides every stride of `Out`, so that rows are loaded in vectors of 16 bytes. -/
  outDivisible : Bool
  dOutDivisible : Bool
  lengths : Lengths
  deriving DecidableEq, Repr

/-- Whether Triton knows every stride to be a multiple of 16. -/
def Strides.divisible (s : Strides) : Bool :=
  [s.batch, s.head, s.query].all fun stride =>
    decide (IntKind.of stride = .int32 true) || decide (IntKind.of stride = .int64 true)

def headDim? (value : Nat) : Option HeadDim :=
  if value = 104 then some .d104 else if value = 112 then some .d112
  else if value = 120 then some .d120 else if value = 128 then some .d128 else none

def Call.lengths (call : Call) : Lengths :=
  let a := call.arguments
  match call.packed with
  | some (_, offsets) => .packed (IntKind.of a.deltaHead = .one) (IntKind.of a.longest = .one)
      (PointerKind.of offsets).within2GB
  | none =>
    if IntKind.of a.deltaBatch = .one then .single
    else if IntKind.of a.longest = .one then .oneQuery
    else if a.outStrides.divisible = false ∧ a.dOutStrides.divisible = false ∧
        IntKind.of a.longest = .int32 true then .multiple
    else .general

/-- The variant of a call, if AITER has the head size and the lengths fit 32 bits. The code object of a call with
larger strides depends on `Call.wide` too. -/
def select (call : Call) : Option Variant :=
  let a := call.arguments
  (headDim? call.headDim).map fun headDim =>
    { headDim
      outWithin2GB := (PointerKind.of call.out).within2GB
      dOutWithin2GB := (PointerKind.of call.dOut).within2GB
      deltaWithin2GB := (PointerKind.of call.delta).within2GB
      outDivisible := a.outStrides.divisible
      dOutDivisible := a.dOutStrides.divisible
      lengths := call.lengths }

def bools : List Bool := [true, false]

/-- The lengths that occur with given alignment of the inputs. -/
def lengthsFor (outDivisible dOutDivisible : Bool) : List Lengths :=
  [.single, .oneQuery, .general] ++ (if outDivisible || dOutDivisible then [] else [.multiple]) ++
    bools.flatMap fun oneRow => bools.flatMap fun oneLongest => bools.map fun within =>
      .packed oneRow oneLongest within

/-- The finite list, in the order of the digests in the evidence file. -/
def variants : List Variant :=
  [HeadDim.d104, .d112, .d120, .d128].flatMap fun headDim =>
  bools.flatMap fun out => bools.flatMap fun dOut => bools.flatMap fun delta =>
  bools.flatMap fun outDivisible => bools.flatMap fun dOutDivisible =>
  (lengthsFor outDivisible dOutDivisible).map fun lengths =>
    ⟨headDim, out, dOut, delta, outDivisible, dOutDivisible, lengths⟩

/-- A tuning config: `PRE_BLOCK`, `waves_per_eu`, `num_stages` and `num_warps`. -/
structure Config where
  preBlock : Nat
  wavesPerEu : Nat
  numStages : Nat
  numWarps : Nat
  deriving DecidableEq, Repr

/-- The configs AITER may launch on a device with `cuCount` compute units, tuning on or off. -/
def configs : Target → (cuCount : Nat) → (tune : Bool) → List Config
  | .gfx942, cuCount, true =>
    if cuCount < 304 then [⟨64, 1, 1, 8⟩, ⟨64, 2, 2, 8⟩, ⟨128, 2, 1, 4⟩] else [⟨64, 2, 2, 8⟩, ⟨64, 1, 1, 4⟩]
  | .gfx942, cuCount, false => if cuCount < 304 then [⟨64, 1, 1, 8⟩] else [⟨64, 2, 2, 8⟩]
  | .gfx950, _, true => [⟨64, 2, 2, 8⟩, ⟨64, 2, 1, 8⟩, ⟨64, 2, 2, 4⟩]
  | .gfx950, _, false => [⟨64, 2, 2, 8⟩]

/-- Every config that a device of the target may use. -/
def allConfigs : Target → List Config
  | .gfx942 => [⟨64, 1, 1, 8⟩, ⟨64, 2, 2, 8⟩, ⟨128, 2, 1, 4⟩, ⟨64, 1, 1, 4⟩]
  | .gfx950 => [⟨64, 2, 2, 8⟩, ⟨64, 2, 1, 8⟩, ⟨64, 2, 2, 4⟩]

/-- Every launch in the domain selects a listed variant, and its config is listed too. -/
def Covers : Prop :=
  (∀ call, InDomain call → ∃ variant ∈ variants, select call = some variant) ∧
  ∀ target cuCount tune, ∀ config ∈ configs target cuCount tune, config ∈ allConfigs target

/-- No listed variant is superfluous: some launch in the domain selects it. -/
def Tight : Prop :=
  ∀ variant ∈ variants, ∃ call, InDomain call ∧ call.arguments.Fit ∧ select call = some variant

/-- An integer beyond 32 bits needs a storage beyond `2^31 - 1` bytes, except as the stride of a
dimension of size 1, which addresses nothing. -/
def WideStridesAreLarge : Prop :=
  ∀ (stride : Int) (size storageBytes : Nat), 1 < size → 2 ^ 31 ≤ stride →
    2 * ((size - 1) * stride + 1) ≤ storageBytes → ¬storageBytes ≤ 2 ^ 31 - 1

/-! ### Variants that the domain of the four PTX Goals reaches

`InDomain` leaves out what ties the sizes of a call together: the PTX launch has fewer than `2^16`
workgroups in `y` and `z` (`StructuralSummary.LaunchFits`), AITER allocates `Delta` itself, and the
storage of an input holds its view. -/

/-- Number of elements of the `Delta` that AITER allocates. -/
def Call.deltaElements (call : Call) : Nat :=
  match call.packed with
  | none => call.batch * call.heads * call.longest
  | some (rows, _) => call.heads * rows

/-- The storage holds every row of the tensor. Rows have `headDim` elements of two bytes. -/
def Call.Holds (call : Call) (pointer : Pointer) (strides : Strides) : Prop :=
  match call.packed with
  | none => 2 * ((call.batch - 1) * strides.batch + (call.heads - 1) * strides.head +
      (call.longest - 1) * strides.query + call.headDim) ≤ pointer.storageBytes
  | some (rows, _) => 0 < rows → 2 * ((call.heads - 1) * strides.head +
      ((rows : Int) - 1) * strides.query + call.headDim) ≤ pointer.storageBytes

/-- A call whose launch the PTX Goals would describe. -/
structure InPtxDomain (call : Call) : Prop extends InDomain call where
  gridLimit : call.batch < 2 ^ 16 ∧ call.heads < 2 ^ 16
  /-- PTX passes the lengths and `cu_seqlens_q`, which counts the rows, as signed 32-bit integers. -/
  lengths : call.longest < 2 ^ 31 ∧ ∀ packed ∈ call.packed, packed.1 < 2 ^ 31
  allocated : call.delta.storageBytes = 4 * call.deltaElements
  outHolds : call.Holds call.out call.outStrides
  dOutHolds : call.Holds call.dOut call.dOutStrides
  /-- `cu_seqlens_q` has `batch + 1` entries of four bytes. -/
  offsetsHold : ∀ packed ∈ call.packed, 4 * (call.batch + 1) ≤ packed.2.storageBytes

/-- `Delta` has one row per head, so fewer than `2^16` of them hold less than 2 GB. -/
def Lengths.oneRow : Lengths → Bool
  | .single | .packed true _ _ => true
  | _ => false

def reachable : List Variant := variants.filter fun variant =>
  variant.deltaWithin2GB || !variant.lengths.oneRow

/-- The variants for launches whose three tensors have at most `2^31 - 1` bytes of storage. -/
def served : List Variant := reachable.filter fun variant =>
  variant.outWithin2GB && variant.dOutWithin2GB && variant.deltaWithin2GB

/-- `reachable` is exactly the set of variants that the domain selects. -/
def ReachableExact : Prop :=
  ∀ variant, variant ∈ reachable ↔
    ∃ call, InPtxDomain call ∧ call.arguments.Fit ∧ select call = some variant

/-- A launch selects a served variant exactly if its three storages have at most `2^31 - 1` bytes. -/
def ServedExact : Prop :=
  ∀ call, InPtxDomain call → ∀ variant, select call = some variant →
    (variant ∈ served ↔ call.out.storageBytes ≤ 2 ^ 31 - 1 ∧ call.dOut.storageBytes ≤ 2 ^ 31 - 1 ∧
      call.delta.storageBytes ≤ 2 ^ 31 - 1)

end AMDGPU.AITER.BwdPreprocess.Select
