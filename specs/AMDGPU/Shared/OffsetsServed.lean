import AMDGPU.Shared.KernelLayout

/-!
The launches of the PTX attention kernels whose offsets fit the integers of the official AMD kernels
(`docs/amdgpu/differences/offsets.md`). The assembly kernels of AITER add parts of an address in 32-bit registers,
and Composable Kernel steps through a view with `int32_t`. Every condition is sufficient, and some are stronger than
the kernels need.
-/

namespace AMDGPU.Shared

/-- A count of bytes that one 32-bit register holds. -/
def FitsWord (bytes : ℤ) : Prop := 0 ≤ bytes ∧ bytes < 2 ^ 32

/-- A count of elements that `ck_tile::index_t`, an `int32_t`, holds. -/
def FitsInt (elements : ℤ) : Prop := 0 ≤ elements ∧ elements < 2 ^ 31

/-- A tensor of a launch: `bytes` an element, its strides in elements, and the element where the first row of each
problem starts. `batch` is `0` when the kernel finds the problems by an array of rows. -/
structure Operand where
  bytes : ℤ
  row : ℤ
  head : ℤ
  batch : ℤ
  first : ℕ → ℤ

namespace Operand

variable (x : Operand)

/-- The host passes these strides as `int32_t` elements, and the assembly kernels as 32-bit bytes. -/
def StridesFit : Prop :=
  ∀ stride ∈ [x.row, x.head, x.batch], FitsInt stride ∧ FitsWord (x.bytes * stride)

/-- The bytes from the first row of a problem and head past its last one. -/
def extent (rows : ℤ) : ℤ := x.bytes * (rows * x.row)

/-- The bytes before the first row of problem `b`. -/
def start (b : ℕ) : ℤ := x.bytes * x.first b

/-- The bytes from head `0` to head `h`. -/
def headStart (h : ℕ) : ℤ := x.bytes * (h * x.head)

/-- Problems and heads are added with a carry, only the heads have 32 bits. -/
def HeadsFit (B H : ℕ) (rows : ℕ → ℤ) : Prop :=
  x.StridesFit ∧ ∀ b < B, ∀ h < H, FitsWord (x.headStart h) ∧ FitsWord (x.extent (rows b))

/-- The carry out of the low words of the problem's and the head's bytes is lost. -/
def LowWordsFit (B H : ℕ) (rows : ℕ → ℤ) : Prop :=
  x.StridesFit ∧ ∀ b < B, ∀ h < H,
    FitsWord (x.start b % 2 ^ 32 + x.headStart h) ∧ FitsWord (x.extent (rows b))

/-- The problem's and the head's bytes each have 32 bits, and are added to the pointer one by one. -/
def PartsFit (B H : ℕ) (rows : ℕ → ℤ) : Prop :=
  x.StridesFit ∧ ∀ b < B, ∀ h < H,
    FitsWord (x.start b) ∧ FitsWord (x.headStart h) ∧ FitsWord (x.extent (rows b))

/-- The bytes of the problem and the head have 32 bits together. -/
def StartsFit (B H : ℕ) (rows : ℕ → ℤ) : Prop :=
  x.StridesFit ∧ ∀ b < B, ∀ h < H,
    FitsWord (x.start b + x.headStart h) ∧ FitsWord (x.extent (rows b))

/-- Problems, heads and blocks of 128 rows are added with a carry, only the bytes inside a block have 32 bits. -/
def BlockRowsFit : Prop := x.StridesFit ∧ FitsWord (x.extent 128)

/-- The bytes of the problem, the head and the rows have 32 bits together. -/
def SumFits (B H : ℕ) (rows : ℕ → ℤ) : Prop :=
  x.StridesFit ∧ ∀ b < B, ∀ h < H, FitsWord (x.start b + x.headStart h + x.extent (rows b))

/-- The bytes of the head and the rows have 32 bits together, the problem's are added with a carry. -/
def BlocksFit (B H : ℕ) (rows : ℕ → ℤ) : Prop :=
  x.StridesFit ∧ ∀ b < B, ∀ h < H, FitsWord (x.headStart h + x.extent (rows b))

/-- Composable Kernel: strides and the offsets inside one problem and head are `int32_t`, the rest 64 bits. -/
def ViewFits (B : ℕ) (rows : ℕ → ℤ) : Prop :=
  (∀ stride ∈ [x.row, x.head, x.batch], FitsInt stride) ∧ ∀ b < B, FitsInt (rows b * x.row)

end Operand

/-- Values with one element a row, in FP32: the log-sum-exp or `dO · O` of a problem, head and row. Without an array
of lengths the rows of a head are `length` and a problem has `heads` of them. With one, the rows of all problems are
together and a head has `length` of them. -/
def rowValues (heads length : ℤ) (starts : Option (ℕ → ℤ)) : Operand where
  bytes := 4
  row := 1
  head := length
  batch := if starts.isSome then 0 else heads * length
  first := starts.getD fun b => b * (heads * length)

namespace Flash2

variable (env : SourceEnv)

/-- An optional array of first rows, `none` for a null pointer. -/
def given (array : String) : Option (ℕ → ℤ) :=
  if env.value array ≠ 0 then some fun b => env.array array b else none

/-- A tensor of `elementBytes` whose fields start with `name`, its problems placed by `seqlens` if given. -/
def operand (elementBytes : ℤ) (name seqlens : String) : Operand where
  bytes := elementBytes
  row := env.value (name ++ "_row_stride")
  head := env.value (name ++ "_head_stride")
  batch := if env.value seqlens ≠ 0 then 0 else env.value (name ++ "_batch_stride")
  first := fun b =>
    if env.value seqlens ≠ 0 then env.array seqlens b * env.value (name ++ "_row_stride")
    else b * env.value (name ++ "_batch_stride")

/-- The keys or values of the forward kernel, which start after `leftpad_k` rows. -/
def keyOperand (name : String) : Operand :=
  let x := operand env 2 name "params.cu_seqlens_k"
  { x with first := fun b => x.first b +
      (if env.value "params.leftpad_k" ≠ 0 then env.array "params.leftpad_k" b else 0) * x.row }

/-- The log-sum-exp of the forward pass, and both it and `dO · O` in the backward pass of AITER. -/
def rowOperand : Operand :=
  let starts := given env "params.cu_seqlens_q"
  rowValues (env.value "params.h")
    (env.value (if starts.isSome then "params.total_q" else "params.seqlen_q")) starts

/-- `flash_fwd_kernel` by `fmha_fwd_hd128_bf16`. -/
def AsmForwardOffsets (B Hk G : ℕ) (seqlen_q seqlen_k : ℕ → ℤ) : Prop :=
  (operand env 2 "params.q" "params.cu_seqlens_q").LowWordsFit B (Hk * G) seqlen_q ∧
  (operand env 2 "params.o" "params.cu_seqlens_q").LowWordsFit B (Hk * G) seqlen_q ∧
  (keyOperand env "params.k").LowWordsFit B Hk seqlen_k ∧
  (keyOperand env "params.v").LowWordsFit B Hk seqlen_k ∧
  (rowOperand env).StartsFit B (Hk * G) seqlen_q

/-- `flash_fwd_kernel` by `FmhaFwdKernel`. -/
def CkForwardOffsets (B : ℕ) (seqlen_q seqlen_k : ℕ → ℤ) : Prop :=
  (operand env 2 "params.q" "params.cu_seqlens_q").ViewFits B seqlen_q ∧
  (operand env 2 "params.o" "params.cu_seqlens_q").ViewFits B seqlen_q ∧
  (keyOperand env "params.k").ViewFits B seqlen_k ∧ (keyOperand env "params.v").ViewFits B seqlen_k ∧
  (rowOperand env).ViewFits B seqlen_q

/-- `flash_fwd_splitkv_kernel` by `FmhaFwdSplitKVKernel`: as `FmhaFwdKernel`, and the product of a split's index and
its stride is an `int32_t`, as is the place of a problem's row in the page table. The rows are those of the cache. With
several splits there is no output yet. -/
def CkSplitOffsets (B H Nsplit : ℕ) (seqlen_q cacheRows : ℕ → ℤ) : Prop :=
  let rows := env.value "params.seqlen_q"
  (operand env 2 "params.q" "params.cu_seqlens_q").ViewFits B seqlen_q ∧
  (Nsplit = 1 → (operand env 2 "params.o" "params.cu_seqlens_q").ViewFits B seqlen_q) ∧
  (keyOperand env "params.k").ViewFits B cacheRows ∧ (keyOperand env "params.v").ViewFits B cacheRows ∧
  (rowOperand env).ViewFits B seqlen_q ∧
  FitsInt ((Nsplit - 1) * (B * H * rows * env.value "params.d_rounded")) ∧
  FitsInt (B * H * rows * env.value "params.d_rounded") ∧
  (env.value "params.block_table" ≠ 0 → FitsInt (B * env.value "params.block_table_batch_stride"))

/-- `flash_bwd_dot_do_o_kernel` by `odo` of gfx950. -/
def DotOffsetsGfx950 (B H : ℕ) (seqlen_q : ℕ → ℤ) : Prop :=
  (operand env 2 "params.o" "params.cu_seqlens_q").BlockRowsFit ∧
  (operand env 2 "params.do" "params.cu_seqlens_q").BlockRowsFit ∧
  (rowOperand env).BlocksFit B H seqlen_q

/-- `flash_bwd_dot_do_o_kernel` by `odo` of gfx942, which has 32 bits for every offset. -/
def DotOffsetsGfx942 (B H : ℕ) (seqlen_q : ℕ → ℤ) : Prop :=
  (operand env 2 "params.o" "params.cu_seqlens_q").SumFits B H seqlen_q ∧
  (operand env 2 "params.do" "params.cu_seqlens_q").SumFits B H seqlen_q ∧
  (rowOperand env).SumFits B H seqlen_q

/-- `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` by `dqdkdv`. The accumulator of a problem and head has
`seqlen_q` rows of `D` FP32 elements. -/
def BackwardOffsets (B Hk G D : ℕ) (seqlen_q seqlen_k : ℕ → ℤ) : Prop :=
  (∀ name ∈ ["params.q", "params.do"],
    (operand env 2 name "params.cu_seqlens_q").HeadsFit B (Hk * G) seqlen_q) ∧
  (∀ name ∈ ["params.k", "params.v"],
    (operand env 2 name "params.cu_seqlens_k").BlocksFit B Hk seqlen_k) ∧
  (∀ name ∈ ["params.dk", "params.dv"],
    (operand env 2 name "params.cu_seqlens_k").BlocksFit B (Hk * G) seqlen_k) ∧
  (rowOperand env).SumFits B (Hk * G) seqlen_q ∧ ∀ b < B, FitsWord (4 * (seqlen_q b * D))

/-- `flash_bwd_convert_dq_kernel` by `FmhaBwdConvertQGradKernel`. Rows of its accumulator have up to 128 columns,
and the splits of a problem and head follow each other. -/
def ConvertOffsets (B Nsplit : ℕ) (seqlen_q : ℕ → ℤ) : Prop :=
  (operand env 2 "params.dq" "params.cu_seqlens_q").ViewFits B seqlen_q ∧
  ∀ b < B, FitsInt (Nsplit * (seqlen_q b * 128))

end Flash2

namespace Flash3

variable (env : SourceEnv)

/-- A tensor whose strides are an array: those of its rows, heads and problems at the given dimensions. -/
def operand (elementBytes : ℤ) (stride : String) (rowDim headDim batchDim : ℤ)
    (starts : Option (ℕ → ℤ) := none) : Operand where
  bytes := elementBytes
  row := env.array stride rowDim
  head := env.array stride headDim
  batch := if starts.isSome then 0 else env.array stride batchDim
  first := fun b => match starts with
    | some first => first b * env.array stride rowDim
    | none => b * env.array stride batchDim

/-- `FlashAttnBwdPreprocess` by `odo` of gfx950. -/
def DotOffsetsGfx950 (B H Lq : ℕ) : Prop :=
  (∀ stride ∈ ["stride_O", "stride_dO"], (operand env 2 stride 0 2 3).BlockRowsFit) ∧
  (rowValues H Lq none).BlocksFit B H fun _ => Lq

/-- `FlashAttnBwdPreprocess` by `odo` of gfx942. -/
def DotOffsetsGfx942 (B H Lq : ℕ) : Prop :=
  (∀ stride ∈ ["stride_O", "stride_dO"], (operand env 2 stride 0 2 3).SumFits B H fun _ => Lq) ∧
  (rowValues H Lq none).SumFits B H fun _ => Lq

/-- A queries' tensor of `FlashAttnBwdSm90`, read through its tensor map. -/
def mapped (tensor : String) : Operand :=
  operand env 2 ("mainloop.tma_load_" ++ tensor ++ ".stride") 1 2 3

/-- The nondeterministic `FlashAttnBwdSm90` by `dqdkdv`, which writes `dK` and `dV` once for every query head,
at strides the host chooses. -/
def BackwardOffsets (B Hk G D Lq Lk : ℕ) (dK dV : Operand) : Prop :=
  (∀ tensor ∈ ["Q", "dO"], (mapped env tensor).HeadsFit B (Hk * G) fun _ => Lq) ∧
  (∀ tensor ∈ ["K", "V"], (mapped env tensor).BlocksFit B Hk fun _ => Lk) ∧
  (∀ x ∈ [dK, dV], x.BlocksFit B (Hk * G) fun _ => Lk) ∧
  (rowValues (Hk * G) Lq none).SumFits B (Hk * G) (fun _ => Lq) ∧ FitsWord (4 * (Lq * D))

/-- The deterministic `FlashAttnBwdSm90` by `FmhaBwdDQDKDVKernel`. -/
def CkBackwardOffsets (B Hk G Lq Lk : ℕ) (dK dV : Operand) : Prop :=
  (∀ tensor ∈ ["Q", "dO"], (mapped env tensor).ViewFits B fun _ => Lq) ∧
  (∀ tensor ∈ ["K", "V"], (mapped env tensor).ViewFits B fun _ => Lk) ∧
  (∀ x ∈ [dK, dV], x.ViewFits B fun _ => Lk) ∧
  (rowValues (Hk * G) Lq none).ViewFits B (fun _ => Lq) ∧ FitsInt (Lq * 128)

/-- `FlashAttnBwdPostprocessConvertdQ` by `FmhaBwdConvertQGradKernel`, with one split. -/
def ConvertOffsets (B : ℕ) (seqlen_q : ℕ → ℤ) : Prop :=
  (operand env 2 "stride_dQ" 0 2 3 (Flash2.given env "cu_seqlens")).ViewFits B seqlen_q ∧
  ∀ b < B, FitsInt (seqlen_q b * 128)

/-- `FlashAttnFwdSm90` on FP8 by `fmha_fwd_hd128_fp8` of gfx942. Scales of a problem and head are FP32. -/
def Fp8OffsetsGfx942 (B Hk G Lq Lk : ℕ) : Prop :=
  (operand env 1 "mainloop.stride_Q" 0 2 3).LowWordsFit B (Hk * G) (fun _ => Lq) ∧
  (operand env 2 "epilogue.stride_O" 0 2 3).LowWordsFit B (Hk * G) (fun _ => Lq) ∧
  (∀ stride ∈ ["mainloop.stride_K", "mainloop.stride_V"],
    (operand env 1 stride 0 2 3).LowWordsFit B Hk fun _ => Lk) ∧
  (rowValues (Hk * G) Lq none).StartsFit B (Hk * G) (fun _ => Lq) ∧
  ∀ tensor ∈ ["q", "k", "v"], ∀ b < B, ∀ h < Hk,
    let stride := env.array ("mainloop.stride_" ++ tensor ++ "_descale")
    FitsInt (stride 0) ∧ FitsInt (stride 1) ∧ FitsWord (4 * (b * stride 0 + h * stride 1))

/-- `FlashAttnFwdSm90` on FP8 by `fmha_fwd_hd128_fp8` of gfx950, which has 32 bits for a problem's bytes too. -/
def Fp8OffsetsGfx950 (B Hk G Lq Lk : ℕ) : Prop :=
  (operand env 1 "mainloop.stride_Q" 0 2 3).StartsFit B (Hk * G) (fun _ => Lq) ∧
  (operand env 2 "epilogue.stride_O" 0 2 3).StartsFit B (Hk * G) (fun _ => Lq) ∧
  (∀ stride ∈ ["mainloop.stride_K", "mainloop.stride_V"],
    (operand env 1 stride 0 2 3).PartsFit B Hk fun _ => Lk) ∧
  (rowValues (Hk * G) Lq none).StartsFit B (Hk * G) fun _ => Lq

end Flash3

end AMDGPU.Shared
