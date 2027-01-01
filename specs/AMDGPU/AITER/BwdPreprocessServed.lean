import AMDGPU.AITER.BwdPreprocess
import AMDGPU.AITER.BwdPreprocessSelect
import AMDGPU.Semantics.Float32NaN
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Spec.Numerics.InputRange

/-!
Statements about every code object that Triton compiles from `_bwd_preprocess`, dense or varlen, for
all head sizes, argument kinds and tuning configs. The launch is described by the call that AITER
receives (`Select.Call`), so one statement serves all variants and names no property of the code
object. A code object is said to serve the calls that select its variant.

The domain is split by the storages of `Out`, `DO` and `Delta`.

* `Served`: at most `2^31 - 1` bytes each. This is the claim to be proved for each code object.
* `IndexWraps`: some launch with a larger storage loads a row from the wrong place. It is proved for
  one dense and one varlen variant of each target, in the certificates that use `BwdPreprocessSplitWrap`.

A storage above `2^31 - 1` bytes is not wrong by itself: the defect needs an element index from `2^31`
on. `Launch.NoIndexWrap` is that condition, the counterpart of `NoDpsumInt32Overflow` in the four PTX
Goals. `ServedWithoutWrap` is the claim under it, which also concerns code objects for large storages.
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared

open AMDGPU.Lowering (Firmware)
open _root_.AMDGPU.AITER.BwdPreprocess.Select

/-- A call with the contents of memory at its launch. -/
structure Launch where
  call : Call
  kernarg : BitVec 64
  memory : Memory

namespace Launch

variable (l : Launch)

/-- `cu_seqlens_q[batch]`, or 0 for a dense batch. -/
def offset (batch : Nat) : Int :=
  match l.call.packed with
  | none => 0
  | some (_, offsets) => (l.memory.read (offsets.address + 4 * batch)).toInt

/-- Number of rows of a sequence. -/
def length (batch : Nat) : Int :=
  match l.call.packed with
  | none => l.call.longest
  | some _ => l.offset (batch + 1) - l.offset batch

/-- `Delta[batch, head, query]`, or row `query` of sequence `batch`. -/
structure Row where
  batch : Nat
  head : Nat
  query : Nat

def Active (t : Row) : Prop :=
  t.batch < l.call.batch ∧ t.head < l.call.heads ∧ (t.query : Int) < l.length t.batch

/-- Element index of the first element of a row, without wrapping. -/
def index (strides : Strides) (t : Row) : Int :=
  t.batch * strides.batch + t.head * strides.head + (l.offset t.batch + t.query) * strides.query

def deltaIndex (t : Row) : Int :=
  t.batch * l.call.arguments.deltaBatch + t.head * l.call.arguments.deltaHead + l.offset t.batch +
    t.query

def outAddress (t : Row) : Nat :=
  l.call.out.address + 2 * (l.index l.call.arguments.outStrides t).toNat
def dOutAddress (t : Row) : Nat :=
  l.call.dOut.address + 2 * (l.index l.call.arguments.dOutStrides t).toNat
def deltaAddress (t : Row) : Nat := l.call.delta.address + 4 * (l.deltaIndex t).toNat

/-- Size and value of an integer argument. The value 1 is compiled in, and values beyond 32 bits take 64. -/
def integer (value : Int) : Option (Nat × Nat) :=
  match IntKind.of value with
  | .one => none
  | .int32 _ => some (4, (BitVec.ofInt 32 value).toNat)
  | .int64 _ => some (8, (BitVec.ofInt 64 value).toNat)

/-- Size and value of the arguments in the order of the signature. -/
def fields : List (Nat × Nat) :=
  let a := l.call.arguments
  [(8, l.call.out.address), (8, l.call.dOut.address), (8, l.call.delta.address)] ++
    List.filterMap integer [a.outStrides.batch, a.outStrides.head, a.outStrides.query, a.dOutStrides.batch,
      a.dOutStrides.head, a.dOutStrides.query, a.deltaBatch, a.deltaHead] ++
    (l.call.packed.map fun packed => (8, packed.2.address)).toList ++ List.filterMap integer [a.longest]

/-- Memory holds every argument, little endian, at the offset that `kernargs` gives it. Two hidden
pointers follow, which the code does not use. -/
def Passed (kernargs : List (Nat × Nat)) : Prop :=
  kernargs.map Prod.snd = l.fields.map Prod.fst ++ [8, 8] ∧
  ∀ entry ∈ l.fields.zip kernargs, ∀ k < entry.1.1,
    (l.memory (l.kernarg.toNat + entry.2.1 + k)).toNat = entry.1.2 / 2 ^ (8 * k) % 2 ^ 8

def inside (pointer : Pointer) (byte : Nat) : Prop :=
  pointer.address ≤ byte ∧ byte < pointer.address + pointer.storageBytes

/-- `offs_m` covers `PRE_BLOCK` queries, and the grid is `(cdiv(max_seqlen_q, PRE_BLOCK), batch,
nheads_q)`. -/
def grid (preBlock : Nat) : Grid :=
  ⟨(l.call.longest + preBlock - 1) / preBlock, l.call.batch, l.call.heads⟩

/-- What holds of every launch AITER makes in the PTX domain, whatever the size of its storages. -/
structure Pre (kernargs : List (Nat × Nat)) (kernargBytes : Nat) : Prop where
  domain : InPtxDomain l.call
  /-- A stride of an input may take 64 bits. `passed` then asks for 8 bytes at its offset. -/
  fit : l.call.arguments.LengthsFit
  passed : l.Passed kernargs
  kernarg_aligned : l.kernarg.toNat % 8 = 0
  /-- Addresses have 48 bits. -/
  addresses : ∀ pointer ∈ [l.call.out, l.call.dOut, l.call.delta] ++ (l.call.packed.map (·.2)).toList,
    pointer.address + pointer.storageBytes ≤ 2 ^ 48
  /-- `cu_seqlens_q` is a tensor of 32-bit integers. Its sums do not decrease and end within the rows
  of the batch. No sequence is longer than `max_seqlen_q`. -/
  offsets : ∀ packed ∈ l.call.packed, packed.2.address % 4 = 0 ∧ ∀ b < l.call.batch,
    0 ≤ l.offset b ∧ l.offset b ≤ l.offset (b + 1) ∧ l.offset (b + 1) ≤ packed.1 ∧
      l.offset (b + 1) - l.offset b ≤ l.call.longest
  /-- Nothing the kernel reads lies in the `Delta` that AITER allocates. The inputs may overlap. -/
  separate : ∀ byte, inside l.call.delta byte → ¬inside l.call.out byte ∧ ¬inside l.call.dOut byte ∧
    (∀ packed ∈ l.call.packed, ¬inside packed.2 byte) ∧
    ¬(l.kernarg.toNat ≤ byte ∧ byte < l.kernarg.toNat + kernargBytes)

/-- The storage limit under which Triton sets `tt.pointer_range`. -/
def Within2GB : Prop :=
  l.call.out.storageBytes ≤ 2 ^ 31 - 1 ∧ l.call.dOut.storageBytes ≤ 2 ^ 31 - 1 ∧
    l.call.delta.storageBytes ≤ 2 ^ 31 - 1

/-- No element of an active row has an index from `2^31` on. -/
def NoIndexWrap : Prop :=
  ∀ t, l.Active t →
    l.index l.call.arguments.outStrides t + l.call.headDim ≤ 2 ^ 31 ∧
    l.index l.call.arguments.dOutStrides t + l.call.headDim ≤ 2 ^ 31 ∧
    l.deltaIndex t + 1 ≤ 2 ^ 31

/-- Bytes the kernel may read: the kernarg segment, `cu_seqlens_q` and the active input rows. -/
def Readable (kernargBytes : Nat) (byte : Nat) : Prop :=
  (l.kernarg.toNat ≤ byte ∧ byte < l.kernarg.toNat + kernargBytes) ∨
  (∃ packed ∈ l.call.packed, packed.2.address ≤ byte ∧
    byte < packed.2.address + 4 * (l.call.batch + 1)) ∨
  ∃ t, l.Active t ∧
    ((l.outAddress t ≤ byte ∧ byte < l.outAddress t + 2 * l.call.headDim) ∨
      (l.dOutAddress t ≤ byte ∧ byte < l.dOutAddress t + 2 * l.call.headDim))

/-- Bytes of the active `Delta` entries. -/
def Written (byte : Nat) : Prop :=
  ∃ t, l.Active t ∧ l.deltaAddress t ≤ byte ∧ byte < l.deltaAddress t + 4

def access (kernargBytes shared : Nat) : Access where
  readable := l.Readable kernargBytes
  writable := l.Written
  ldsBytes := shared

/-- Element `d` of a row. The kernel fills a row up to 128 elements with zeros. -/
def element (address d : Nat) : Word :=
  if d < l.call.headDim then bf16 l.memory (address + 2 * d) else 0

/-- What `Delta` holds after the launch: for each query the sum that its tree describes, up to the bits of a
NaN. -/
def IsResult (target : Target) (trees : Nat → DotTree) (final : Memory) : Prop :=
  (∀ t, l.Active t → F32.SameNumber (final.read (l.deltaAddress t))
    ((trees t.query).eval target (l.element (l.outAddress t)) (l.element (l.dOutAddress t)))) ∧
  ∀ byte, ¬l.Written byte → final byte = l.memory byte

end Launch

/-- Number of roundings between a product and the root. -/
def _root_.AMDGPU.AITER.BwdPreprocess.DotTree.roundings : DotTree → Nat
  | .product _ => 1
  | .fused _ rest => 1 + rest.roundings
  | .sum left right => 1 + max left.roundings right.roundings

/-- A reduction of the 128 products of a row: each once, with at most ten roundings on a path. -/
structure Reduces (tree : DotTree) : Prop where
  once : tree.indices.Perm (List.range 128)
  depth : tree.roundings ≤ 10

instance (tree : DotTree) : Decidable (Reduces tree) :=
  decidable_of_iff (tree.indices.Perm (List.range 128) ∧ tree.roundings ≤ 10)
    ⟨fun both => ⟨both.1, both.2⟩, fun reduces => ⟨reduces.once, reduces.depth⟩⟩

/-- The code object serves the calls that select `variant` and meet `limit`: on either firmware every
such launch keeps the wait states, has no fault, always progresses, ends within a bound, and leaves
`Delta` with the reduced sums and every other byte as it was. It has no race, except that waves may store one
binary32 number to one LDS cell (`Pending.SameWord`). The order of the reduction depends on the query at
most, and is the same for all launches. The wave count of the config is `num_warps`, and `shared` bytes of LDS
are allocated. -/
def Serves (limit : Launch → Prop) (variant : Variant) (config : Config) (target : Target)
    (words descriptor : List Nat) (kernargs : List (Nat × Nat)) (num_warps shared : Nat) : Prop :=
  config.numWarps = num_warps ∧
  ∃ entries abi trees, Decode.codeInMode target abi.mode words = .ok entries ∧
    launchAbi descriptor shared = .ok abi ∧ (∀ query, Reduces (trees query)) ∧
    ∀ firmware : Firmware,
      let path := executed (Decode.program entries) words.length (abi.firstPc 0 firmware)
      path.getLast? = some .endpgm ∧ Instr.wellSpaced target path = true ∧
      ∀ (l : Launch) (start : Machine (l.grid config.preBlock).Group num_warps),
        select l.call = some variant → l.Pre kernargs abi.kernargBytes → limit l →
        start.global = l.memory → Starts abi firmware l.kernarg start →
        start.Meets target (Decode.program entries) (l.access abi.kernargBytes shared)
          (fun _ => False) (l.IsResult target trees) (fun _ _ number => number = .fp32)

/-- **Served part.** The code object is one that a call with storages below 2 GB selects, for a config
AITER uses, and it computes `Delta` for all those calls. -/
def Served (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (num_warps shared : Nat) : Prop :=
  ∃ variant ∈ served, ∃ config ∈ allConfigs target,
    Serves Launch.Within2GB variant config target words descriptor kernargs num_warps shared

/-- The served part under the condition that the PTX Goals use, without a limit on storages. -/
def ServedWithoutWrap (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (num_warps shared : Nat) : Prop :=
  ∃ variant ∈ reachable, ∃ config ∈ allConfigs target,
    Serves Launch.NoIndexWrap variant config target words descriptor kernargs num_warps shared

/-- **Part with larger storages.** The code object serves a call with a storage above `2^31 - 1` bytes
whose launch is not correct: it loads an active row of `Out` from `2^32` elements before its place,
outside everything the launch may read. -/
def IndexWraps (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (num_warps shared : Nat) : Prop :=
  ∃ variant ∈ reachable, variant ∉ served ∧ ∃ config ∈ allConfigs target,
    config.numWarps = num_warps ∧
    ∃ entries abi, Decode.codeInMode target abi.mode words = .ok entries ∧ launchAbi descriptor shared = .ok abi ∧
      ∀ firmware : Firmware, ∃ (l : Launch) (start : Machine (l.grid config.preBlock).Group num_warps),
        select l.call = some variant ∧ l.Pre kernargs abi.kernargBytes ∧ ¬l.Within2GB ∧
        (dispatch num_warps (l.grid config.preBlock) l.kernarg start.global).Legal abi ∧
        start.global = l.memory ∧ Starts abi firmware l.kernarg start ∧
        (∃ m, Machine.Reachable (Decode.program entries) start m ∧ ∃ t, l.Active t ∧
          2 ^ 31 ≤ l.index l.call.arguments.outStrides t ∧
          ∃ g i, ∃ op ∈ (m.wave g i).outstanding, ∃ byte, op.ReadsAt .global byte ∧
            (byte : Int) = l.outAddress t - 2 * 2 ^ 32 ∧ ¬l.Readable abi.kernargBytes byte) ∧
        ¬∃ cells outcome bound joined, start.CorrectWith (Decode.program entries)
          (l.access abi.kernargBytes shared) cells outcome bound joined

/-- The served part of one target. `program` gives the code object that AITER launches for a config and a variant. -/
def ServedOn (target : Target) (program : Config → Variant → List Nat × List Nat × List (Nat × Nat) × Nat) :
    Prop :=
  ∀ config ∈ allConfigs target, ∀ variant ∈ served,
    let (words, descriptor, kernargs, shared) := program config variant
    Serves Launch.Within2GB variant config target words descriptor kernargs config.numWarps shared

/-- Every code object of the served part, one for each variant and config. `program` is the table of
captured code objects. -/
def AllServed (program : Target → Config → Variant →
    List Nat × List Nat × List (Nat × Nat) × Nat) : Prop :=
  ∀ target, ServedOn target (program target)

namespace Sample

/-- Byte `k` of the arguments, given by size and value with their offsets. -/
def argumentByte (arguments : List ((Nat × Nat) × (Nat × Nat))) (k : Nat) : BitVec 8 :=
  match arguments.find? fun entry => decide (entry.2.1 ≤ k ∧ k < entry.2.1 + entry.1.1) with
  | some entry => BitVec.ofNat 8 (entry.1.2 / 2 ^ (8 * (k - entry.2.1)))
  | none => 0

end Sample

end AMDGPU.AITER.BwdPreprocess.Shared
