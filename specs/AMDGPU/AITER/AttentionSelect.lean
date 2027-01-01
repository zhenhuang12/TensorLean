import AMDGPU.AITER.AttnFwdBuilds
import AMDGPU.AITER.BwdNoncausal
import AMDGPU.AITER.BwdPreprocessSelect

/-!
Which compiled attention kernel a call of AITER's FlashAttention-2 interface launches, and how the
launches of the PTX kernels divide between them. Sources are AITER `581579ab` (gfx950), whose lines are
given, `e7d2453f` (gfx942) and Triton 3.8.0.

* `interface_v2.py` rejects a softcap in `fwd` (`:53`), `bwd` (`:242`), `varlen_fwd` (`:385`) and
  `varlen_bwd` (`:582`). For a varlen batch, `fwd_prefill.py:1411` and `:1415` ask for a longest sequence
  of queries and one of keys that are not empty.
* The forward is `attn_fwd`. The gradients are `bwd_kernel_fused_causal` when the call is causal, else
  `bwd_kernel_fused_noncausal` (`bwd.py:4808`), in the default mode `fused` (`utils.py:176`).
* A parameter annotated `tl.constexpr` is compiled in. `attn_fwd` has the lengths and the scale among them.
* Triton compiles an integer argument 1 in, and distinguishes the others by their width and by whether 16
  divides them. It distinguishes pointers by whether 16 divides them and whether their storage has at most
  `2 ^ 31 - 1` bytes. An argument `None` is compiled in.
* The tuning config is a choice of the host among `forwardConfigs` or `backwardConfigs`.

`Served` launches select a captured code object. Every other launch that AITER accepts selects a `Variant`
that is not captured. The rest is `Rejected`.
-/

noncomputable section

namespace AMDGPU.AITER.AttentionSelect

open Spec Spec.Numerics AMDGPU.Lowering AMDGPU.Shared
open BwdPreprocess.Select (IntKind PointerKind)
open CUDA.flash_attention_2.src.csrc.flash_attn.src

inductive Kernel where
  | attnFwd
  | bwdNoncausal
  | bwdCausal
  deriving DecidableEq, Repr

namespace Kernel

/-- The `tl.constexpr` parameters that are integers or flags, without those of the tuning config. `FP8_MAX`
is `None` in this interface. -/
def constants : Kernel → List String
  | .attnFwd => ["HQ", "HK", "ACTUAL_BLOCK_DMODEL_QK", "ACTUAL_BLOCK_DMODEL_V", "MAX_SEQLENS_Q",
      "MAX_SEQLENS_K", "IS_VARLEN", "IS_CAUSAL", "USE_SLIDING_WINDOW", "WINDOW_SIZE_LEFT",
      "WINDOW_SIZE_RIGHT", "BLOCK_DMODEL_QK", "BLOCK_DMODEL_V", "USE_BIAS", "ENABLE_DROPOUT",
      "RETURN_SCORES", "USE_ALIBI", "USE_EXP2", "IS_FP8", "FP8_P_DESCALE", "USE_SEQUSED", "FORCE_MASKING",
      "NUM_XCD", "HEAD_STRIDE_ALIGNED_8"]
  | .bwdNoncausal | .bwdCausal => ["HQ", "HK", "HEAD_DIM_QK", "HEAD_DIM_V", "ACTUAL_HEAD_DIM_QK",
      "ACTUAL_HEAD_DIM_V", "ENABLE_DROPOUT", "IS_VARLEN", "USE_ALIBI", "USE_EXP2", "IS_FP8", "USE_SEQUSED",
      "USE_SLIDING_WINDOW", "WINDOW_SIZE_LEFT", "WINDOW_SIZE_RIGHT", "DEBUG_TRITON", "DEBUG_TRITON_DETAIL",
      "NUM_XCD"]

def pointers : Kernel → List String
  | .attnFwd => ["Q", "K", "V", "bias", "Q_Descale", "K_Descale", "V_Descale", "LSE", "Out", "SD_MASK",
      "ALIBI_SLOPES", "cu_seqlens_q", "cu_seqlens_k", "seqused_q", "seqused_k"]
  | .bwdNoncausal | .bwdCausal => ["Q", "K", "V", "DO", "DQ", "DK", "DV", "M", "Delta", "cu_seqlens_q",
      "cu_seqlens_k", "seqused_q", "seqused_k", "Dropout_mask", "Alibi_slopes", "Descale_q", "Descale_k",
      "Descale_v"]

def integers : Kernel → List String
  | .attnFwd => ["stride_q_descale_z", "stride_k_descale_z", "stride_v_descale_z", "stride_qz", "stride_qh",
      "stride_qm", "stride_qk", "stride_kz", "stride_kh", "stride_kn", "stride_kk", "stride_vz",
      "stride_vh", "stride_vk", "stride_vn", "stride_oz", "stride_oh", "stride_om", "stride_on",
      "stride_bz", "stride_bh", "stride_bm", "stride_bn", "stride_az", "stride_ah", "stride_sz",
      "stride_sh", "stride_sm", "stride_sn", "stride_lse_z", "stride_lse_h", "stride_lse_m", "philox_seed",
      "philox_offset_base"]
  | .bwdNoncausal | .bwdCausal => ["stride_qb", "stride_qh", "stride_qm", "stride_qd", "stride_kb",
      "stride_kh", "stride_kn", "stride_kd", "stride_vb", "stride_vh", "stride_vn", "stride_vd",
      "stride_dqb", "stride_dqh", "stride_dqm", "stride_dqd", "stride_dkb", "stride_dkh", "stride_dkn",
      "stride_dkd", "stride_dvb", "stride_dvh", "stride_dvn", "stride_dvd", "stride_lse_b", "stride_lse_h",
      "stride_lse_m", "stride_delta_b", "stride_delta_h", "stride_delta_m", "stride_dob", "stride_doh",
      "stride_dom", "stride_dod", "stride_dropoutb", "stride_dropouth", "stride_dropoutm",
      "stride_dropoutn", "stride_descale_q_z", "stride_descale_k_z", "stride_descale_v_z", "stride_az",
      "stride_ah", "max_seqlen_q", "max_seqlen_k", "philox_seed", "philox_offset_base"]

def queryLength : Kernel → String
  | .attnFwd => "MAX_SEQLENS_Q"
  | .bwdNoncausal | .bwdCausal => "max_seqlen_q"

def keyLength : Kernel → String
  | .attnFwd => "MAX_SEQLENS_K"
  | .bwdNoncausal | .bwdCausal => "max_seqlen_k"

def headDims : Kernel → List String
  | .attnFwd => ["ACTUAL_BLOCK_DMODEL_QK", "ACTUAL_BLOCK_DMODEL_V"]
  | .bwdNoncausal | .bwdCausal => ["ACTUAL_HEAD_DIM_QK", "ACTUAL_HEAD_DIM_V"]

/-- Options that FlashAttention-2's kernels lack. -/
def absent : Kernel → List String
  | .attnFwd => ["IS_FP8", "USE_BIAS", "ENABLE_DROPOUT", "RETURN_SCORES"]
  | .bwdNoncausal | .bwdCausal => ["IS_FP8", "ENABLE_DROPOUT"]

end Kernel

/-- A call of `fwd`, `varlen_fwd`, `bwd` or `varlen_bwd`, by what its `attention_*_triton_impl` passes to the
kernel. `env` has the integers, the flags as 0 and 1, and the addresses. -/
structure Call where
  /-- The type of the elements of `Q`, `K`, `V` and the tensors of their shapes -/
  format : FloatFormat
  env : SourceEnv
  storageBytes : String → ℕ
  /-- The pointers and integers that are not `None` -/
  given : List String
  causal : Bool
  /-- `softmax_scale` as an fp32 number -/
  scale : ℚ
  /-- `softcap != 0.0` -/
  softcapped : Bool

/-- What Triton compiles a kernel for, besides the target and the tuning config. -/
structure Variant where
  kernel : Kernel
  format : FloatFormat
  constants : List (String × ℤ)
  /-- `SM_SCALE`, which only `attn_fwd` has compiled in -/
  scale : Option ℚ
  pointers : List (String × PointerKind)
  integers : List (String × IntKind)
  deriving DecidableEq

def Call.pointerKind (call : Call) (name : String) : PointerKind :=
  .of ⟨(call.env.value name).toNat, call.storageBytes name⟩

def Call.variant (call : Call) (kernel : Kernel) : Variant where
  kernel
  format := call.format
  constants := kernel.constants.map fun name => (name, call.env.value name)
  scale := if kernel = .attnFwd then some call.scale else none
  pointers := (kernel.pointers.filter (· ∈ call.given)).map fun name => (name, call.pointerKind name)
  integers := (kernel.integers.filter (· ∈ call.given)).map fun name =>
    (name, IntKind.of (call.env.value name))

/-- A varlen batch without queries or without keys. -/
def Call.EmptyVarlen (call : Call) : Prop :=
  call.env.value "IS_VARLEN" ≠ 0 ∧
    (call.env.value "MAX_SEQLENS_Q" ≤ 0 ∨ call.env.value "MAX_SEQLENS_K" ≤ 0)

instance (call : Call) : Decidable call.EmptyVarlen := by unfold Call.EmptyVarlen; infer_instance

/-- The variant that `fwd` or `varlen_fwd` launches, none where they raise. -/
def forward (call : Call) : Option Variant :=
  if call.softcapped = true ∨ call.EmptyVarlen then none else some (call.variant .attnFwd)

/-- The variant that `bwd` or `varlen_bwd` launches, none where they raise. -/
def backward (call : Call) : Option Variant :=
  if call.softcapped = true then none
  else some (call.variant (if call.causal = true then .bwdCausal else .bwdNoncausal))

/-! ### Tuning configs -/

/-- `BLOCK_M`, `BLOCK_N`, `waves_per_eu`, `num_stages` and `num_warps`. -/
structure ForwardConfig where
  blockM : ℕ
  blockN : ℕ
  wavesPerEu : ℕ
  numStages : ℕ
  numWarps : ℕ
  deriving DecidableEq, Repr

/-- `BLOCK_M1`, `BLOCK_N1`, which is `BLOCK_M2`, `BLOCK_N2`, `waves_per_eu`, `num_stages` and `num_warps`. -/
structure BackwardConfig where
  blockM1 : ℕ
  blockN1 : ℕ
  blockN2 : ℕ
  wavesPerEu : ℕ
  numStages : ℕ
  numWarps : ℕ
  deriving DecidableEq, Repr

/-- `get_fwd_prefill_configs` (`fwd_prefill.py:39`), tuning on or off. -/
def forwardConfigs : Target → (tune : Bool) → List ForwardConfig
  | .gfx950, true => [⟨128, 64, 2, 1, 4⟩, ⟨128, 64, 2, 1, 2⟩, ⟨128, 64, 2, 2, 4⟩, ⟨128, 128, 2, 2, 4⟩]
  | .gfx950, false | .gfx942, _ => [⟨128, 64, 2, 1, 4⟩]

/-- The configs of `bwd_kernel_fused_noncausal` from `get_bwd_configs` (`bwd.py:48`) on a device with
`cuCount` compute units, tuning on or off. -/
def backwardConfigs : Target → (cuCount : ℕ) → (tune : Bool) → List BackwardConfig
  | .gfx950, _, true => [⟨64, 128, 64, 1, 1, 4⟩, ⟨64, 128, 128, 1, 1, 4⟩, ⟨64, 64, 64, 1, 1, 4⟩,
      ⟨16, 64, 64, 2, 1, 4⟩, ⟨32, 256, 64, 1, 2, 8⟩, ⟨32, 256, 64, 2, 2, 8⟩, ⟨32, 128, 64, 2, 2, 4⟩]
  | .gfx950, _, false => [⟨64, 128, 64, 1, 1, 4⟩]
  | .gfx942, cuCount, true =>
    if cuCount < 304 then [⟨32, 128, 64, 1, 1, 4⟩, ⟨64, 128, 64, 1, 1, 4⟩, ⟨32, 128, 32, 2, 1, 8⟩,
      ⟨32, 128, 32, 1, 1, 8⟩]
    else [⟨32, 128, 64, 1, 1, 4⟩, ⟨64, 64, 64, 1, 1, 4⟩, ⟨32, 64, 64, 2, 1, 4⟩]
  | .gfx942, _, false => [⟨32, 128, 64, 1, 1, 4⟩]

/-! ### The captured code objects -/

/-- All pointers are multiples of 16 with storages of at most `2 ^ 31 - 1` bytes. -/
def alignedSmall (names : List String) : List (String × PointerKind) := names.map (·, ⟨true, true⟩)

/-- What each integer that `names` lists is compiled as: 1, a multiple of 16, or any other 32-bit number. -/
def integerKinds (ones multiples names : List String) : List (String × IntKind) :=
  names.map fun name => (name, if name ∈ ones then .one else .int32 (name ∈ multiples))

/-- The variant of the captured `attn_fwd` of a build. The capturing devices have 8 XCDs. -/
def forwardCapture (build : AttnFwd.Build) : Variant where
  kernel := .attnFwd
  format := .bf16
  constants := [("HQ", build.heads), ("HK", build.keyHeads), ("ACTUAL_BLOCK_DMODEL_QK", build.headDim),
    ("ACTUAL_BLOCK_DMODEL_V", build.headDim), ("MAX_SEQLENS_Q", build.queries),
    ("MAX_SEQLENS_K", build.keys), ("IS_VARLEN", 0), ("IS_CAUSAL", 0), ("USE_SLIDING_WINDOW", 0),
    ("WINDOW_SIZE_LEFT", -1), ("WINDOW_SIZE_RIGHT", -1), ("BLOCK_DMODEL_QK", 128), ("BLOCK_DMODEL_V", 128),
    ("USE_BIAS", 0), ("ENABLE_DROPOUT", 0), ("RETURN_SCORES", 0), ("USE_ALIBI", 0), ("USE_EXP2", 1),
    ("IS_FP8", 0), ("FP8_P_DESCALE", 0), ("USE_SEQUSED", 0), ("FORCE_MASKING", 0), ("NUM_XCD", 8),
    ("HEAD_STRIDE_ALIGNED_8", 1)]
  scale := some build.scale
  pointers := alignedSmall ["Q", "K", "V", "LSE", "Out"]
  integers := integerKinds ["stride_qk", "stride_kk", "stride_vn", "stride_on", "stride_lse_m"]
    (build.divisibleBy.map Prod.fst)
    ["stride_qz", "stride_qh", "stride_qm", "stride_qk", "stride_kz", "stride_kh", "stride_kn", "stride_kk",
      "stride_vz", "stride_vh", "stride_vk", "stride_vn", "stride_oz", "stride_oh", "stride_om",
      "stride_on", "stride_bz", "stride_bh", "stride_bm", "stride_bn", "stride_az", "stride_ah",
      "stride_sz", "stride_sh", "stride_sm", "stride_sn", "stride_lse_z", "stride_lse_h", "stride_lse_m",
      "philox_seed", "philox_offset_base"]

/-- The builds of the captured `attn_fwd`, on both targets. -/
def forwardBuilds : List AttnFwd.Build :=
  [AttnFwd.Build.square, AttnFwd.Build.tiled, AttnFwd.Build.sharedHeads]

/-- The variant of the captured `bwd_kernel_fused_noncausal`, `811b8721…` and `365b305c…`. Its call had no
`rng_state`, so no seed. -/
def backwardCapture : Variant where
  kernel := .bwdNoncausal
  format := .bf16
  constants := [("HQ", 2), ("HK", 2), ("HEAD_DIM_QK", 128), ("HEAD_DIM_V", 128), ("ACTUAL_HEAD_DIM_QK", 128),
    ("ACTUAL_HEAD_DIM_V", 128), ("ENABLE_DROPOUT", 0), ("IS_VARLEN", 0), ("USE_ALIBI", 0), ("USE_EXP2", 1),
    ("IS_FP8", 0), ("USE_SEQUSED", 0), ("USE_SLIDING_WINDOW", 0), ("WINDOW_SIZE_LEFT", -1),
    ("WINDOW_SIZE_RIGHT", -1), ("DEBUG_TRITON", 0), ("DEBUG_TRITON_DETAIL", 0), ("NUM_XCD", 8)]
  scale := none
  pointers := alignedSmall ["Q", "K", "V", "DO", "DQ", "DK", "DV", "M", "Delta"]
  integers := integerKinds ["stride_qd", "stride_kd", "stride_vd", "stride_dqd", "stride_dkd", "stride_dvd",
      "stride_lse_m", "stride_delta_m", "stride_dod"] (BwdNoncausal.divisibleBy.map Prod.fst)
    ["stride_qb", "stride_qh", "stride_qm", "stride_qd", "stride_kb", "stride_kh", "stride_kn", "stride_kd",
      "stride_vb", "stride_vh", "stride_vn", "stride_vd", "stride_dqb", "stride_dqh", "stride_dqm",
      "stride_dqd", "stride_dkb", "stride_dkh", "stride_dkn", "stride_dkd", "stride_dvb", "stride_dvh",
      "stride_dvn", "stride_dvd", "stride_lse_b", "stride_lse_h", "stride_lse_m", "stride_delta_b",
      "stride_delta_h", "stride_delta_m", "stride_dob", "stride_doh", "stride_dom", "stride_dod",
      "stride_dropoutb", "stride_dropouth", "stride_dropoutm", "stride_dropoutn", "stride_az", "stride_ah",
      "max_seqlen_q", "max_seqlen_k"]

/-! ### Launches of the PTX kernels -/

/-- The call has the problem of a PTX launch: its sizes, window, slopes, scale and softcap, and none of the
options that FlashAttention-2's kernels lack. A causal call sees the keys up to the query whatever right
window it names, and a varlen batch may name lengths above its longest. -/
structure Call.Of (call : Call) (kernel : Kernel) {B Hk G D : ℕ} {seqlen_q seqlen_k : Fin B → ℕ}
    (input : flash.BatchAttn ℝ B Hk G D seqlen_q seqlen_k) : Prop where
  heads : call.env.value "HQ" = (Hk * G : ℕ) ∧ call.env.value "HK" = Hk
  headDim : ∀ name ∈ kernel.headDims, call.env.value name = D
  longest : ∀ b, seqlen_q b ≤ call.env.value kernel.queryLength ∧
    seqlen_k b ≤ call.env.value kernel.keyLength
  dense : call.env.value "IS_VARLEN" = 0 → ∀ b, seqlen_q b = call.env.value kernel.queryLength ∧
    seqlen_k b = call.env.value kernel.keyLength
  window : call.env.value "WINDOW_SIZE_LEFT" = input.window_size_left ∧
    (if call.causal = true then 0 else call.env.value "WINDOW_SIZE_RIGHT") = input.window_size_right
  causal : kernel = .attnFwd → Flag (call.env.value "IS_CAUSAL") call.causal
  slopes : Flag (call.env.value "USE_ALIBI") input.alibi_slopes.isSome
  scale : (call.scale : ℝ) = input.scale_softmax
  softcap : call.softcapped = true ↔ input.softcap ≠ 0
  absent : Unused call.env kernel.absent

/-- Some captured code object is what `select` gives. -/
def Served (select : Call → Option Variant) (captures : List Variant) (call : Call) : Prop :=
  ∃ variant ∈ captures, select call = some variant

/-- AITER launches a code object that is not captured. -/
def Uncaptured (select : Call → Option Variant) (captures : List Variant) (call : Call) : Prop :=
  ∃ variant, variant ∉ captures ∧ select call = some variant

/-- AITER raises instead of launching. -/
def Rejected (select : Call → Option Variant) (call : Call) : Prop := select call = none

/-- Every call is in exactly one of the three parts. -/
def Parts (select : Call → Option Variant) (captures : List Variant) (call : Call) : Prop :=
  (Served select captures call ∨ Uncaptured select captures call ∨ Rejected select call) ∧
    ¬(Served select captures call ∧ Uncaptured select captures call) ∧
    ¬(Served select captures call ∧ Rejected select call) ∧
    ¬(Uncaptured select captures call ∧ Rejected select call)

/-! ### Expected statements -/

/-- Every launch of `flash_fwd_kernel` has a variant of `attn_fwd`, unless it has a softcap or is a varlen
batch without queries or without keys. -/
def ForwardCoversExpected : Prop :=
  ∀ (B Hk G D : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) (input : flash.BatchAttn ℝ B Hk G D seqlen_q seqlen_k)
    (call : Call), call.Of .attnFwd input →
    Parts forward (forwardBuilds.map forwardCapture) call ∧
    (Rejected forward call ↔ input.softcap ≠ 0 ∨ call.EmptyVarlen) ∧
    ∀ variant, forward call = some variant → variant = call.variant .attnFwd

/-- Every launch of `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` has a variant of one of the two kernels,
unless it has a softcap. -/
def BackwardCoversExpected : Prop :=
  ∀ (B Hk G D Lk Nsplit : ℕ) (seqlen_q seqlen_k : Fin B → ℕ)
    (input : flash_bwd_launch_template.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In ℝ B Hk G D Lk Nsplit
      seqlen_q seqlen_k) (call : Call),
    call.Of (if call.causal = true then .bwdCausal else .bwdNoncausal) input.toBatchAttn →
    Parts backward [backwardCapture] call ∧ (Rejected backward call ↔ input.softcap ≠ 0) ∧
    ∀ variant, backward call = some variant →
      variant = call.variant (if call.causal = true then .bwdCausal else .bwdNoncausal)

/-- The pointer is a multiple of 16 and its storage has at most `2 ^ 31 - 1` bytes. -/
def Call.AlignedSmall (call : Call) (name : String) : Prop :=
  (call.env.value name).toNat % 16 = 0 ∧ call.storageBytes name ≤ 2 ^ 31 - 1

/-- The integer is 1 when it is one of `ones`, else a 32-bit number other than 1 that 16 divides exactly
when it is one of `multiples`. -/
def Call.IntegerAs (call : Call) (ones multiples : List String) (name : String) : Prop :=
  if name ∈ ones then call.env.value name = 1
  else call.env.value name ≠ 1 ∧ (-2 ^ 31 ≤ call.env.value name ∧ call.env.value name < 2 ^ 31) ∧
    (call.env.value name % 16 = 0 ↔ name ∈ multiples)

/-- The calls that launch the captured `attn_fwd` of a build: dense bf16 batches of its sizes, heads and
scale, with contiguous rows, addresses and strides that 16 divides, storages below 2 GiB, no option, on a
device with 8 XCDs. Its seeds are 32-bit numbers that 16 does not divide. -/
def ForwardServedExpected : Prop :=
  ∀ (build : AttnFwd.Build) (call : Call),
    forward call = some (forwardCapture build) ↔
      call.softcapped = false ∧ call.format = .bf16 ∧ call.scale = build.scale ∧
      (call.env.value "HQ" = build.heads ∧ call.env.value "HK" = build.keyHeads) ∧
      (∀ name ∈ ["ACTUAL_BLOCK_DMODEL_QK", "ACTUAL_BLOCK_DMODEL_V"], call.env.value name = build.headDim) ∧
      (call.env.value "MAX_SEQLENS_Q" = build.queries ∧ call.env.value "MAX_SEQLENS_K" = build.keys) ∧
      (∀ name ∈ ["BLOCK_DMODEL_QK", "BLOCK_DMODEL_V"], call.env.value name = 128) ∧
      (∀ name ∈ ["WINDOW_SIZE_LEFT", "WINDOW_SIZE_RIGHT"], call.env.value name = -1) ∧
      (∀ name ∈ ["IS_VARLEN", "IS_CAUSAL", "USE_SLIDING_WINDOW", "USE_BIAS", "ENABLE_DROPOUT",
        "RETURN_SCORES", "USE_ALIBI", "IS_FP8", "FP8_P_DESCALE", "USE_SEQUSED", "FORCE_MASKING"],
        call.env.value name = 0) ∧
      (∀ name ∈ ["USE_EXP2", "HEAD_STRIDE_ALIGNED_8"], call.env.value name = 1) ∧
      call.env.value "NUM_XCD" = 8 ∧
      Kernel.attnFwd.pointers.filter (· ∈ call.given) = ["Q", "K", "V", "LSE", "Out"] ∧
      (∀ name ∈ ["Q", "K", "V", "LSE", "Out"], call.AlignedSmall name) ∧
      Kernel.attnFwd.integers.filter (· ∈ call.given) = Kernel.attnFwd.integers.drop 3 ∧
      ∀ name ∈ Kernel.attnFwd.integers.drop 3,
        call.IntegerAs ["stride_qk", "stride_kk", "stride_vn", "stride_on", "stride_lse_m"]
          (build.divisibleBy.map Prod.fst) name

/-- The calls that launch the captured `bwd_kernel_fused_noncausal`: dense bf16 batches of 2 heads of 128
numbers that are not causal, with contiguous rows, addresses, strides and lengths that 16 divides, storages
below 2 GiB, no option and no `rng_state`, on a device with 8 XCDs. -/
def BackwardServedExpected : Prop :=
  ∀ call : Call,
    backward call = some backwardCapture ↔
      call.softcapped = false ∧ call.causal = false ∧ call.format = .bf16 ∧
      (∀ name ∈ ["HQ", "HK"], call.env.value name = 2) ∧
      (∀ name ∈ ["HEAD_DIM_QK", "HEAD_DIM_V", "ACTUAL_HEAD_DIM_QK", "ACTUAL_HEAD_DIM_V"],
        call.env.value name = 128) ∧
      (∀ name ∈ ["WINDOW_SIZE_LEFT", "WINDOW_SIZE_RIGHT"], call.env.value name = -1) ∧
      (∀ name ∈ ["ENABLE_DROPOUT", "IS_VARLEN", "USE_ALIBI", "IS_FP8", "USE_SEQUSED", "USE_SLIDING_WINDOW",
        "DEBUG_TRITON", "DEBUG_TRITON_DETAIL"], call.env.value name = 0) ∧
      call.env.value "USE_EXP2" = 1 ∧ call.env.value "NUM_XCD" = 8 ∧
      Kernel.bwdNoncausal.pointers.filter (· ∈ call.given) = Kernel.bwdNoncausal.pointers.take 9 ∧
      (∀ name ∈ Kernel.bwdNoncausal.pointers.take 9, call.AlignedSmall name) ∧
      (let names := Kernel.bwdNoncausal.integers.filter
        (· ∉ ["stride_descale_q_z", "stride_descale_k_z", "stride_descale_v_z", "philox_seed",
          "philox_offset_base"])
      Kernel.bwdNoncausal.integers.filter (· ∈ call.given) = names ∧
        ∀ name ∈ names, call.IntegerAs ["stride_qd", "stride_kd", "stride_vd", "stride_dqd", "stride_dkd",
          "stride_dvd", "stride_lse_m", "stride_delta_m", "stride_dod"]
          (BwdNoncausal.divisibleBy.map Prod.fst) name)

/-- What the host provides with every dense call: `torch` has no negative strides, a storage holds its
tensor, addresses have 48 bits, and the grid is that of the config. -/
structure HostForward (call : Call) (B D Lq Lk : ℕ) : Prop where
  lengths : call.env.value "MAX_SEQLENS_Q" = Lq ∧ call.env.value "MAX_SEQLENS_K" = Lk
  strides : ∀ stride ∈ ["qz", "qh", "qm", "kz", "kh", "kn", "vz", "vh", "vk", "oz", "oh", "om", "lse_z",
    "lse_h"], 0 ≤ call.env.value ("stride_" ++ stride)
  addresses : ∀ pointer ∈ ["Q", "K", "V", "LSE", "Out"],
    0 ≤ call.env.value pointer ∧ call.env.value pointer < 2 ^ 48
  holds : ∀ tensor ∈ [("Q", "qz", "qh", "qm", "HQ", Lq), ("K", "kz", "kh", "kn", "HK", Lk),
      ("V", "vz", "vh", "vk", "HK", Lk), ("Out", "oz", "oh", "om", "HQ", Lq)],
    let (pointer, batch, head, row, heads, length) := tensor
    (AttnFwd.rowPlace call.env batch head row (B - 1) (call.env.value heads - 1) (length - 1) + D) * 2 ≤
      call.storageBytes pointer
  sumsHold : ((B - 1) * call.env.value "stride_lse_z" +
    (call.env.value "HQ" - 1) * call.env.value "stride_lse_h" + Lq) * 4 ≤ call.storageBytes "LSE"
  tile : call.env.value "BLOCK_M" = 128
  grid : GridIs call.env (call.env.value "HQ") (tileCount (call.env.value "MAX_SEQLENS_Q") 128) B

/-- The config of the captured `bwd_kernel_fused_noncausal` on both targets. -/
def backwardCaptureConfig : BackwardConfig := ⟨64, 64, 64, 1, 1, 4⟩

/-- What the host provides with every dense call of `bwd_kernel_fused_noncausal` in a config. `BLOCK_N1` is
the config's, and the grid is `bwd.py`'s (`:4817`) for it. -/
structure HostBackward (call : Call) (config : BackwardConfig) (B D Lq Lk : ℕ) : Prop where
  lengths : call.env.value "max_seqlen_q" = Lq ∧ call.env.value "max_seqlen_k" = Lk
  strides : ∀ stride ∈ ["qb", "qh", "qm", "kb", "kh", "kn", "vb", "vh", "vn", "dqb", "dqh", "dqm", "dkb",
    "dkh", "dkn", "dvb", "dvh", "dvn", "dob", "doh", "dom", "lse_b", "lse_h", "delta_b", "delta_h"],
    0 ≤ call.env.value ("stride_" ++ stride)
  addresses : ∀ pointer ∈ ["Q", "K", "V", "DO", "DQ", "DK", "DV", "M", "Delta"],
    0 ≤ call.env.value pointer ∧ call.env.value pointer < 2 ^ 48
  holds : ∀ tensor ∈ [("Q", "qb", "qh", "qm", "HQ", Lq), ("K", "kb", "kh", "kn", "HK", Lk),
      ("V", "vb", "vh", "vn", "HK", Lk), ("DQ", "dqb", "dqh", "dqm", "HQ", Lq),
      ("DK", "dkb", "dkh", "dkn", "HK", Lk), ("DV", "dvb", "dvh", "dvn", "HK", Lk),
      ("DO", "dob", "doh", "dom", "HQ", Lq)],
    let (pointer, batch, head, row, heads, length) := tensor
    (AttnFwd.rowPlace call.env batch head row (B - 1) (call.env.value heads - 1) (length - 1) + D) * 2 ≤
      call.storageBytes pointer
  sumsHold : ∀ tensor ∈ [("M", "stride_lse"), ("Delta", "stride_delta")],
    ((B - 1) * call.env.value (tensor.2 ++ "_b") +
      (call.env.value "HQ" - 1) * call.env.value (tensor.2 ++ "_h") + Lq) * 4 ≤ call.storageBytes tensor.1
  tile : call.env.value "BLOCK_N1" = config.blockN1
  grid : GridIs call.env (call.env.value "HK")
    (tileCount (max (call.env.value "max_seqlen_q") (call.env.value "max_seqlen_k")) config.blockN1) B

/-- The arguments of the call are the values that a build fixes, and multiples of the numbers it names. -/
def Meets (call : Call) (vars : List (String × SrcVar)) (divisibleBy : List (String × ℕ)) : Prop :=
  (∀ entry ∈ vars, ∀ value, entry.2 = .compileTime value → call.env.value entry.1 = value) ∧
    ∀ entry ∈ divisibleBy, (entry.2 : ℤ) ∣ call.env.value entry.1

/-- A call that launches a captured `attn_fwd` is one of the launches its contract is about, and its inputs
are in the domain of the PTX kernel exactly when they are in the contract's. -/
def ForwardContractExpected : Prop :=
  ∀ build ∈ forwardBuilds, ∀ (B Hk G D Lq Lk : ℕ) (input : AttnFwd.Inputs ℝ B Hk G D Lq Lk) (call : Call)
    (layout), (AttnFwd.spec (𝕜 := ℝ) B Hk G D Lq Lk).Layout = some layout →
    call.Of .attnFwd input → HostForward call B D Lq Lk → forward call = some (forwardCapture build) →
    Launches layout call.env () input ∧ Meets call build.vars build.divisibleBy ∧
    input.softcap = 0 ∧ input.scale_softmax = build.scale ∧
    ((flash_fwd_launch_template.flash_fwd_kernel_spec (𝕜 := ℝ) B Hk G D (fun _ => Lq) fun _ => Lk).Pre ()
      input ↔ (AttnFwd.spec B Hk G D Lq Lk).Pre () input)

/-- The same for the captured `bwd_kernel_fused_noncausal`, which AITER launches for its variant in its config.
A batch without queries or without keys is one of the launches too. -/
def BackwardContractExpected : Prop :=
  ∀ (B Hk G D Lq Lk : ℕ) (input : BwdNoncausal.Inputs ℝ B Hk G D Lq Lk) (call : Call) (layout),
    (BwdNoncausal.spec (𝕜 := ℝ) B Hk G D Lq Lk).Layout = some layout →
    call.Of .bwdNoncausal input.flash.toBatchAttn → HostBackward call backwardCaptureConfig B D Lq Lk →
    backward call = some backwardCapture →
    Launches layout call.env () input ∧ Meets call BwdNoncausal.vars BwdNoncausal.divisibleBy ∧
    input.softcap = 0 ∧
    ((BwdNoncausal.flashSpec B Hk G D Lq Lk).Pre (fun _ _ _ _ _ => 0) input.flash ↔
      (BwdNoncausal.spec B Hk G D Lq Lk).Pre () input)

/-! ### Launches on either side of each condition -/

/-- The call with one argument changed. -/
def Call.set (call : Call) (name : String) (value : ℤ) : Call :=
  { call with env.value := fun other => if other = name then value else call.env.value other }

/-- The tensors of the captured call: 1 batch of 2 heads and 128 contiguous rows of 128 numbers, at address
0. -/
def sampleStrides (names : List (String × String × String)) : List (String × ℤ) :=
  names.flatMap fun (batch, head, row) =>
    [("stride_" ++ batch, 32768), ("stride_" ++ head, 256 * 64), ("stride_" ++ row, 128)]

def forwardSample : Call where
  format := .bf16
  env := {
    value := fun name => (((forwardCapture .square).constants ++
      sampleStrides [("qz", "qh", "qm"), ("kz", "kh", "kn"), ("vz", "vh", "vk"), ("oz", "oh", "om")] ++
      [("stride_qk", 1), ("stride_kk", 1), ("stride_vn", 1), ("stride_on", 1), ("stride_lse_z", 256),
        ("stride_lse_h", 128), ("stride_lse_m", 1), ("philox_seed", 0x1BF58),
        ("philox_offset_base", 0x1D4B49)]).lookup name).getD 0
    array := fun _ _ => 0 }
  storageBytes _ := 65536
  given := ["Q", "K", "V", "LSE", "Out"] ++ Kernel.attnFwd.integers.drop 3
  causal := false
  scale := AttnFwd.Build.square.scale
  softcapped := false

def backwardSample : Call where
  format := .bf16
  env := {
    value := fun name => ((backwardCapture.constants ++
      sampleStrides [("qb", "qh", "qm"), ("kb", "kh", "kn"), ("vb", "vh", "vn"), ("dqb", "dqh", "dqm"),
        ("dkb", "dkh", "dkn"), ("dvb", "dvh", "dvn"), ("dob", "doh", "dom")] ++
      [("stride_qd", 1), ("stride_kd", 1), ("stride_vd", 1), ("stride_dqd", 1), ("stride_dkd", 1),
        ("stride_dvd", 1), ("stride_dod", 1), ("stride_lse_b", 256), ("stride_lse_h", 128),
        ("stride_lse_m", 1), ("stride_delta_b", 256), ("stride_delta_h", 128), ("stride_delta_m", 1),
        ("max_seqlen_q", 128), ("max_seqlen_k", 128)]).lookup name).getD 0
    array := fun _ _ => 0 }
  storageBytes _ := 65536
  given := backwardCapture.pointers.map Prod.fst ++ backwardCapture.integers.map Prod.fst
  causal := false
  scale := AttnFwd.Build.square.scale
  softcapped := false

/-- A larger storage, an address or stride that 16 does not divide, other heads, head sizes, lengths,
scales and formats, a varlen batch, a causal mask and a window each select another variant of `attn_fwd`,
and a softcap none. -/
def ForwardBoundaryExpected : Prop :=
  Served forward (forwardBuilds.map forwardCapture) forwardSample ∧
    (∀ call ∈ [{ forwardSample with storageBytes := fun _ => 2 ^ 31 }, forwardSample.set "Q" 8,
        forwardSample.set "stride_qh" 16392, forwardSample.set "HQ" 4, forwardSample.set "HK" 1,
        forwardSample.set "ACTUAL_BLOCK_DMODEL_QK" 64, forwardSample.set "MAX_SEQLENS_Q" 256,
        forwardSample.set "MAX_SEQLENS_K" 256, { forwardSample with scale := 1 },
        { forwardSample with format := .fp16 }, forwardSample.set "IS_VARLEN" 1,
        forwardSample.set "IS_CAUSAL" 1, forwardSample.set "WINDOW_SIZE_LEFT" 64],
      Uncaptured forward (forwardBuilds.map forwardCapture) call) ∧
    Rejected forward { forwardSample with softcapped := true }

/-- The same for the gradients. The scale is an argument, so another one has the same code object. A call
with `rng_state` passes a seed. -/
def BackwardBoundaryExpected : Prop :=
  Served backward [backwardCapture] backwardSample ∧
    Served backward [backwardCapture] { backwardSample with scale := 1 } ∧
    Served backward [backwardCapture] (backwardSample.set "max_seqlen_k" 131072) ∧
    (∀ call ∈ [{ backwardSample with storageBytes := fun _ => 2 ^ 31 }, backwardSample.set "Q" 8,
        backwardSample.set "stride_qh" 16392, backwardSample.set "max_seqlen_q" 201,
        backwardSample.set "HQ" 4, backwardSample.set "ACTUAL_HEAD_DIM_QK" 64,
        { backwardSample with format := .fp16 }, backwardSample.set "IS_VARLEN" 1,
        { backwardSample with causal := true }, backwardSample.set "WINDOW_SIZE_LEFT" 64,
        { backwardSample with given := "philox_seed" :: backwardSample.given }],
      Uncaptured backward [backwardCapture] call) ∧
    Rejected backward { backwardSample with softcapped := true }

/-- The captured configs are among those AITER may launch, and every config of `attn_fwd` has tiles of 128
queries. -/
def ConfigsExpected : Prop :=
  (⟨128, 64, 2, 2, 4⟩ ∈ forwardConfigs .gfx950 true ∧ ⟨128, 64, 2, 1, 4⟩ ∈ forwardConfigs .gfx942 true) ∧
    (∀ target tune, ∀ config ∈ forwardConfigs target tune, config.blockM = 128) ∧
    ∀ target, backwardCaptureConfig ∈ backwardConfigs target 304 true

end AMDGPU.AITER.AttentionSelect

end
