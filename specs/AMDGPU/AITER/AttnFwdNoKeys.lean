import AMDGPU.AITER.BwdPreprocess
import AMDGPU.Frontend.Descriptor
import AMDGPU.Lowering.Contract.Launch
import AMDGPU.Reconstruct.Refute
import AMDGPU.Shared.KernelFlash2Fwd

/-!
`attn_fwd` stores `0` as the log-sum-exp of a query without a visible key, where FlashAttention-2 stores
`+∞` (`flash_fwd_kernel_spec`). A varlen batch has such queries when a sequence has no keys, and AITER
accepts it: `attention_forward_prefill_triton_impl` asks only for a positive `max_seqlens_k`
(`fwd_prefill.py`, "Write zeros to LSE"). This file states the difference for a compiled varlen kernel
with 2 heads of 128 numbers, `MAX_SEQLENS_Q = 130` and `MAX_SEQLENS_K = 77`, and gives a launch that shows it.
In the launch no sequence has a key. `MAX_SEQLENS_K` stays 77, because the caller passes it and AITER does
not compare it with `cu_seqlens_k`.
-/

namespace AMDGPU.AITER.AttnFwd.NoKeys

open AMDGPU.Lowering (Abi Firmware)
open BwdPreprocess (Grid dispatch Starts)

/-- The launch interface that a kernel descriptor asks for, with the kernarg alignment of 8 of the metadata
and the 32768 bytes of LDS that Triton asks for. A private segment needs no register, because both targets
have architected flat scratch. -/
def launchAbi (descriptor : List Nat) : Except String Abi := do
  let bits := descriptor.foldr (fun word rest => word + 2 ^ 32 * rest) 0
  let d ← Frontend.Descriptor.decode 0 bits
  if small : d.workItemDims < 3 then
    return {
      userSgprCount := d.userSgprs, dispatchPtr := d.dispatchPtr, queuePtr := d.queuePtr
      kernargPtr := d.kernargPtr, dispatchId := d.dispatchId
      privateSegmentSize := if d.privateSizeSgpr then some (BitVec.ofNat 32 d.privateBytes) else none
      privateBytes := d.privateBytes
      preloadLength := d.preloadWords, preloadOffset := d.preloadOffset
      groupIdX := d.groupIdX, groupIdY := d.groupIdY, groupIdZ := d.groupIdZ
      workItemId := ⟨d.workItemDims, small⟩, kernargBytes := d.kernargBytes
      kernargAlign := 8, ldsBytes := d.groupBytes + 32768, mode := d.mode }
  else .error "ENABLE_VGPR_WORKITEM_ID"

/-- The strides of a tensor between sequences, heads and rows, in elements. -/
structure Strides where
  batch : Word
  head : Word
  row : Word

/-- The arguments that the kernel uses. It has no bias, ALiBi slopes, scores or dropout. -/
structure Args where
  q : BitVec 64
  k : BitVec 64
  v : BitVec 64
  lse : BitVec 64
  out : BitVec 64
  strideQ : Strides
  strideK : Strides
  strideV : Strides
  strideOut : Strides
  strideLseBatch : Word
  strideLseHead : Word
  /-- `cu_seqlens_q` -/
  queryStarts : BitVec 64
  /-- `cu_seqlens_k` -/
  keyStarts : BitVec 64

def Strides.words (s : Strides) : List Word := [s.batch, s.head, s.row]

/-- Offset, size in bytes and value of each argument, as in the metadata of the code object. The ten
strides of the absent tensors, `dropout_p` and the seeds are zero. -/
def Args.fields (a : Args) : List (Nat × Nat × Nat) :=
  let strides := a.strideQ.words ++ a.strideK.words ++ a.strideV.words ++ a.strideOut.words ++
    List.replicate 10 0 ++ [a.strideLseBatch, a.strideLseHead]
  ([a.q, a.k, a.v, a.lse, a.out].zipIdx.map fun entry => (8 * entry.2, 8, entry.1.toNat)) ++
    (strides.zipIdx.map fun entry => (40 + 4 * entry.2, 4, entry.1.toNat)) ++
    [(136, 8, a.queryStarts.toNat), (144, 8, a.keyStarts.toNat), (152, 4, 0), (156, 4, 0), (160, 4, 0)]

/-- Memory holds every argument, little endian. -/
def Args.Passed (a : Args) (kernarg : BitVec 64) (memory : Memory) : Prop :=
  ∀ field ∈ a.fields, ∀ byte < field.2.1,
    (memory (kernarg.toNat + field.1 + byte)).toNat = field.2.2 / 2 ^ (8 * byte) % 2 ^ 8

/-- Entry `b` of an array of 32-bit row numbers. -/
def firstRow (memory : Memory) (array : BitVec 64) (b : Nat) : Nat :=
  (memory.read (array.toNat + 4 * b)).toNat

/-- Two ranges of bytes, each given by its base and length, have no byte in common. -/
def Apart (one two : Nat × Nat) : Prop := one.1 + one.2 ≤ two.1 ∨ two.1 + two.2 ≤ one.1

/-- What AITER passes for contiguous tensors: `Q` and `Out` of shape `(rows, 2, 128)`, `K` and `V` of
shape `(keyRows, 2, 128)`, `LSE` of shape `(2, rows)`, and the prefix sums of the sequence lengths. -/
structure Contiguous (a : Args) (kernarg : BitVec 64) (memory : Memory) {B : Nat}
    (seqlen_q seqlen_k : Fin B → Nat) (rows keyRows : Nat) : Prop where
  first : firstRow memory a.queryStarts 0 = 0 ∧ firstRow memory a.keyStarts 0 = 0
  lengths : ∀ b : Fin B,
    firstRow memory a.queryStarts (b + 1) = firstRow memory a.queryStarts b + seqlen_q b ∧
    firstRow memory a.keyStarts (b + 1) = firstRow memory a.keyStarts b + seqlen_k b
  last : firstRow memory a.queryStarts B = rows ∧ firstRow memory a.keyStarts B = keyRows
  longest : ∀ b, seqlen_q b ≤ 130 ∧ seqlen_k b ≤ 77
  strides : ∀ s ∈ [a.strideQ, a.strideK, a.strideV, a.strideOut],
    s.batch.toNat = 0 ∧ s.head.toNat = 128 ∧ s.row.toNat = 2 * 128
  strideLse : a.strideLseBatch.toNat = 0 ∧ a.strideLseHead.toNat = rows
  aligned : ∀ pointer ∈ [a.q, a.k, a.v, a.lse, a.out], pointer.toNat % 16 = 0
  /-- No buffer overlaps another one or the kernarg segment. -/
  apart : [(kernarg.toNat, 184), (a.queryStarts.toNat, 4 * (B + 1)), (a.keyStarts.toNat, 4 * (B + 1)),
    (a.q.toNat, rows * 512), (a.k.toNat, keyRows * 512), (a.v.toNat, keyRows * 512),
    (a.lse.toNat, 2 * rows * 4), (a.out.toNat, rows * 512)].Pairwise Apart

/-- Where the kernel stores the log-sum-exp of query `i` of sequence `b` and head `h`. -/
def Args.lseCell (a : Args) (memory : Memory) (b h i : Nat) : Nat :=
  a.lse.toNat + 4 * (h * a.strideLseHead.toNat + firstRow memory a.queryStarts b + i)

open Shared.Flash2 Lowering in
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template in
/-- The cell holds this log-sum-exp to the tolerance of `flash_fwd_kernel_spec`. -/
def LseHolds (memory : Memory) (cell : Nat) (value : WithTop ℝ) : Prop :=
  ToleranceHolds (𝕜 := ℝ) (ι := Unit) (some logSumTolerance)
    (fun _ => read memory cell (.float .fp32)) (fun _ => srcValue value) (fun _ => none) fun _ => none

open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template in
/-- On either firmware some launch with contiguous tensors has a query `i` of a sequence `b` without keys
for which the specification asks for `+∞`, whatever the inputs hold, and the kernel ends with the bits of
`0.0` there. No launch is correct with a final memory that the specification accepts. -/
def StoresZero (target : Target) (words descriptor : List Nat) : Prop :=
  ∃ entries abi, Decode.codeInMode target abi.mode words = .ok entries ∧ launchAbi descriptor = .ok abi ∧
    ∀ firmware : Firmware,
      ∃ (B : Nat) (seqlen_q seqlen_k : Fin B → Nat) (rows keyRows : Nat) (a : Args) (kernarg : BitVec 64)
        (start : Machine (Grid.Group ⟨2, 2, B⟩) 4) (b : Fin B) (h : Fin (2 * 1)) (i : Fin (seqlen_q b)),
        (dispatch 4 ⟨2, 2, B⟩ kernarg start.global).Legal abi ∧
        Starts abi firmware kernarg start ∧ a.Passed kernarg start.global ∧
        Contiguous a kernarg start.global seqlen_q seqlen_k rows keyRows ∧ seqlen_k b = 0 ∧
        (∃ m, Machine.Reachable (Decode.program entries) start m ∧ m.Finished ∧
          m.global.read (a.lseCell start.global b h i) = 0) ∧
        ∀ input, ((flash_fwd_kernel_spec (𝕜 := ℝ) B 2 1 128 seqlen_q seqlen_k).f_math () input).softmax_lse
            b h i = ⊤ ∧
          ¬∃ access final bound, start.Correct (Decode.program entries) access final bound ∧
            LseHolds final (a.lseCell start.global b h i)
              (((flash_fwd_kernel_spec (𝕜 := ℝ) B 2 1 128 seqlen_q seqlen_k).f_math () input).softmax_lse
                b h i)

/-! ### The launch: one sequence with 130 queries and no keys -/

namespace Launch

def grid : Grid := ⟨2, 2, 1⟩

def strides : Strides := ⟨0, 128, 256⟩

/-- `K` and `V` have no element, so PyTorch gives them the null pointer. -/
def args : Args where
  q := 0x10000000000
  k := 0
  v := 0
  lse := 0x40000000000
  out := 0x50000000000
  strideQ := strides
  strideK := strides
  strideV := strides
  strideOut := strides
  strideLseBatch := 0
  strideLseHead := 130
  queryStarts := 0x2000
  keyStarts := 0x3000

def kernarg : BitVec 64 := 0x1000

/-- The argument that covers an offset, if one does. -/
def argumentByte (offset : Nat) : BitVec 8 :=
  match args.fields.find? fun field => field.1 ≤ offset && offset < field.1 + field.2.1 with
  | some (first, _, value) => BitVec.ofNat 8 (value / 2 ^ (8 * (offset - first)))
  | none => 0

/-- The arguments, `cu_seqlens_q = [0, 130]`, and zero everywhere else, `cu_seqlens_k` included. -/
def memory : Memory := fun byte =>
  if 0x1000 ≤ byte ∧ byte < 0x10b8 then argumentByte (byte - 0x1000)
  else if byte = 0x2004 then 130 else 0

def start (abi : Abi) (firmware : Firmware) : Machine grid.Group 4 :=
  Lowering.Contract.launchState abi firmware (dispatch 4 grid kernarg memory) 0 memory fun _ => 0

/-! A schedule that ends the launch: each wave first runs alone, completing its scalar loads as soon as it
cannot go on. Afterwards each one completes its stores and ends. Nothing is loaded after a store lands. -/

/-- Take the first possible of these steps until none is possible. -/
def advance (program : Program) (agents : List (Machine.Agent grid.Group 4)) :
    Nat → Machine grid.Group 4 → Machine grid.Group 4
  | 0, m => m
  | fuel + 1, m =>
    match agents.findSome? fun agent => m.act? program agent with
    | some next => advance program agents fuel next
    | none => m

/-- All waves. The one with the first query of head 0 is the last. -/
def waves : List (grid.Group × Fin 4) :=
  ([1, 0] : List (Fin 2)).flatMap fun head => ([1, 0] : List (Fin 2)).flatMap fun tile =>
    [3, 2, 1, 0].map fun wave => ((head, tile, (0 : Fin 1)), wave)

def final (program : Program) (abi : Abi) (firmware : Firmware) : Machine grid.Group 4 :=
  let issued := waves.foldl (fun m entry =>
    advance program [.issue entry.1 entry.2, .lgkm entry.1 entry.2 0] 400 m) (start abi firmware)
  waves.foldl (fun m entry =>
    advance program [.issue entry.1 entry.2, .vm entry.1 entry.2] 20 m) issued

/-- Every wave has ended and the first log-sum-exp is zero. -/
def endsWithZero (program : Program) (abi : Abi) (firmware : Firmware) : Bool :=
  let m := final program abi firmware
  (waves.all fun entry => (m.wave entry.1 entry.2).status == .done) &&
    m.global.read args.lse.toNat == 0

end Launch

end AMDGPU.AITER.AttnFwd.NoKeys
