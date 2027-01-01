import AMDGPU.AITER.AttnFwd
import AMDGPU.AITER.BwdNoncausalShape
import AMDGPU.Shared.ProbabilityServed

/-!
# `aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py`

## `bwd_kernel_fused_noncausal` (`:3978`, AITER `581579ab`; `:3956`, `e7d2453f`)

The gradients of `O = softmax(S) V`, with `S = sm_scale * Q Kᵀ`, `P = exp(S - M)` and
`dS = P * (dO Vᵀ - Delta)`:

```
dQ = sm_scale * dS @ K,   dK = sm_scale * dSᵀ @ Q,   dV = Pᵀ @ dO
```

`dK` and `dV` add the query heads that share a key-value head. The build is the captured one: a dense
batch of bf16 tensors, without a causal mask, a window, dropout or ALiBi. The layout is written from
the function's signature and offsets and from its host `attention_backward_triton_impl`, not from the
machine code. Line numbers are those of `581579ab`.

`P` and `dS` are `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel`'s (`PdS`), and so are the magnitudes,
the input ranges and the tolerances. The kernel keeps no accumulator: it stores `dQ` itself, where
FlashAttention adds `dQ / scale` to `dq_accum` and another kernel multiplies by the scale.
-/

noncomputable section

namespace AMDGPU.AITER.BwdNoncausal

open Spec Spec.Numerics AMDGPU.Lowering
open CUDA.flash_attention_2.src.csrc.flash_attn.src
open flash_bwd_launch_template flash_fwd_launch_template

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

/-- The batch, every problem with the same lengths, its output's gradient, and what `attn_fwd` and
`_bwd_preprocess` stored for it. -/
structure Inputs (𝕜 : Type) (B Hk G D Lq Lk : ℕ) extends AttnFwd.Inputs 𝕜 B Hk G D Lq Lk where
  /-- `DO` -/
  dout : Tensor 𝕜 [B, Lq, Hk * G, D]
  /-- `M`, the log-sum-exp of the scores -/
  softmax_lse : Tensor 𝕜 [B, Hk * G, Lq]
  /-- `Delta`, `∑ d, O * dO` -/
  delta : Tensor 𝕜 [B, Hk * G, Lq]

structure Outputs (𝕜 : Type) (B Hk G D Lq Lk : ℕ) where
  dq : Tensor 𝕜 [B, Lq, Hk * G, D]
  dk : Tensor 𝕜 [B, Lk, Hk, D]
  dv : Tensor 𝕜 [B, Lk, Hk, D]

section
variable {B Hk G D Lq Lk : ℕ}

/-- The same problem as the FlashAttention-2 kernel takes it, in one split. -/
def Inputs.flash (input : Inputs 𝕜 B Hk G D Lq Lk) :
    flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In 𝕜 B Hk G D Lk 1 (fun _ => Lq) (fun _ => Lk) :=
  { input.toBatchAttn with
    dout := input.dout
    softmax_lse := input.softmax_lse
    dsoftmax_sum := input.delta
    keySplit := fun _ => 0 }

/-- Query head `r` of those that key-value head `g` serves. -/
def queryHead (g : Fin Hk) (r : Fin G) : Fin (Hk * G) := finProdFinEquiv (g, r)

/-- The three products of the gradients. `terms` holds `dO`, `P` and `dS`, or their magnitudes. -/
def products
    (terms : (b : Fin B) → Tensor 𝕜 [Hk * G, Lq, D] × Tensor 𝕜 [Hk * G, Lq, Lk] × Tensor 𝕜 [Hk * G, Lq, Lk])
    (q : (b : Fin B) → Tensor 𝕜 [Hk * G, Lq, D]) (k : (b : Fin B) → Tensor 𝕜 [Hk, Lk, D]) :
    Outputs 𝕜 B Hk G D Lq Lk where
  dq b i h d := ((terms b).2.2 @ Tensor.repeat_interleave(k b, G)) h i d
  dk b j g d := ∑ r, ((terms b).2.2ᵀ @ q b) (queryHead g r) j d
  dv b j g d := ∑ r, ((terms b).2.1ᵀ @ (terms b).1) (queryHead g r) j d

def Inputs.gradients (input : Inputs 𝕜 B Hk G D Lq Lk) : Outputs 𝕜 B Hk G D Lq Lk :=
  products input.flash.PdS (fun b => (input.problem b).q) fun b => (input.problem b).k

/-- The gradients with every term by its magnitude, which cancellation does not shrink. -/
def Inputs.scale (input : Inputs 𝕜 B Hk G D Lq Lk) : Outputs 𝕜 B Hk G D Lq Lk :=
  products input.flash.PdSScale (fun b => |(input.problem b).q|) fun b => |(input.problem b).k|

/-- Every entry of `P` is at most `1 + 2 ^ -10`. The PTX certificates of the FlashAttention-2 gradients
assume this of the exact value of `exp` in their tolerance proofs, beside the specification's `Pre`
(`assumedFloatRanges`, `KernelNumericsSummary.AssumedFloatRangesHold`). -/
def Inputs.ProbabilityInRange (input : Inputs 𝕜 B Hk G D Lq Lk) : Prop :=
  ∀ b h i j, (input.flash.PdS b).2.1 h i j ≤ 1025 / 1024

end

section
variable (B Hk G D Lq Lk : ℕ)

-- the layout's entries elaborate past the default limit
set_option maxHeartbeats 1600000 in
@[kernel "bwd_kernel_fused_noncausal" in "aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py"]
def spec : KernelSpec (Inputs 𝕜 B Hk G D Lq Lk) (Outputs 𝕜 B Hk G D Lq Lk) where
  -- the ranges of `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec` (`DomainExpected`)
  Pre _ input :=
    (∀ b i h d, |input.q b i h d| ≤ sigmaRange) ∧ (∀ b j g d, |input.k b j g d| ≤ sigmaRange) ∧
    (∀ b j g d, |input.v b j g d| ≤ sigmaRange) ∧
    (1 / 2 ^ 126 ≤ input.scale_softmax ∧ input.scale_softmax ≤ 1) ∧
    (∀ b i h d, |input.dout b i h d| ≤ sigmaRange) ∧
    (∀ b h i, |input.delta b h i| ≤ 256 * sigmaRange * sigmaRange) ∧
    (∀ b h i, -(16 * sigmaRange * sigmaRange + 3 / 10 * 2048) ≤ input.softmax_lse b h i ∧
      input.softmax_lse b h i ≤ 16 * sigmaRange * sigmaRange + 8) ∧
    ∀ _ : Fin B, Lq ≤ 131072 ∧ Lk ≤ 131072
  f_math _ input := input.gradients
  Layout := with (Q, K, V, sm_scale, DO, DQ, DK, DV, M, Delta, stride_qb, stride_qh, stride_qm, stride_qd,
                  stride_kb, stride_kh, stride_kn, stride_kd, stride_vb, stride_vh, stride_vn, stride_vd,
                  stride_dqb, stride_dqh, stride_dqm, stride_dqd, stride_dkb, stride_dkh, stride_dkn,
                  stride_dkd, stride_dvb, stride_dvh, stride_dvn, stride_dvd, stride_lse_b, stride_lse_h,
                  stride_lse_m, stride_delta_b, stride_delta_h, stride_delta_m, stride_dob, stride_doh,
                  stride_dom, stride_dod, max_seqlen_q, max_seqlen_k, HQ, HK, ACTUAL_HEAD_DIM_QK,
                  ACTUAL_HEAD_DIM_V, WINDOW_SIZE_LEFT, WINDOW_SIZE_RIGHT, USE_SLIDING_WINDOW, IS_VARLEN,
                  IS_FP8, USE_ALIBI, ENABLE_DROPOUT, BLOCK_N1)
    { inputs := [
        -- `adj_q` and `offs_q` (`:4283`, `:4276`), `adj_k` and `adj_v` (`:4130`, `:4137`)
        { tensor := input.q[b, i, h, d]
          var    := Q
          layout := b * stride_qb + h * stride_qh + i * stride_qm + d * stride_qd },
        { tensor := input.k[b, j, g, d]
          var    := K
          layout := b * stride_kb + g * stride_kh + j * stride_kn + d * stride_kd },
        { tensor := input.v[b, j, g, d]
          var    := V
          layout := b * stride_vb + g * stride_vh + j * stride_vn + d * stride_vd },
        { tensor := input.dout[b, i, h, d]
          var    := DO
          layout := b * stride_dob + h * stride_doh + i * stride_dom + d * stride_dod },
        { tensor := input.softmax_lse[b, h, i]
          var    := M
          layout := b * stride_lse_b + h * stride_lse_h + i * stride_lse_m },
        { tensor := input.delta[b, h, i]
          var    := Delta
          layout := b * stride_delta_b + h * stride_delta_h + i * stride_delta_m },
        { tensor := input.scale_softmax
          var    := sm_scale },
        -- the kernel has no softcap
        { tensor := input.softcap
          var    := 0 },
        { tensor := input.alibi_slopes.isSome
          var    := USE_ALIBI },
        { tensor := input.window_size_left
          var    := WINDOW_SIZE_LEFT },
        { tensor := input.window_size_right
          var    := WINDOW_SIZE_RIGHT },
        { tensor := (Hk * G)
          var    := HQ },
        { tensor := Hk
          var    := HK },
        { tensor := D
          var    := ACTUAL_HEAD_DIM_QK },
        { tensor := D
          var    := ACTUAL_HEAD_DIM_V },
        { tensor := Lq
          var    := max_seqlen_q },
        { tensor := Lk
          var    := max_seqlen_k },
        -- `grid` (`:4817`): `(nheads_k, cdiv(max(max_seqlen_q, max_seqlen_k), BLOCK_N1), batch)`
        { grid := (HK, ((if max_seqlen_q < max_seqlen_k then max_seqlen_k else max_seqlen_q) + BLOCK_N1 - 1) / BLOCK_N1, B) },
        { holds := USE_SLIDING_WINDOW = 0 ∧ IS_VARLEN = 0 ∧ IS_FP8 = 0 ∧ ENABLE_DROPOUT = 0 },
        -- `torch` has no negative strides
        { holds := 0 ≤ stride_qb ∧ 0 ≤ stride_qh ∧ 0 ≤ stride_qm ∧ 0 ≤ stride_kb ∧ 0 ≤ stride_kh
                   ∧ 0 ≤ stride_kn ∧ 0 ≤ stride_vb ∧ 0 ≤ stride_vh ∧ 0 ≤ stride_vn ∧ 0 ≤ stride_dqb
                   ∧ 0 ≤ stride_dqh ∧ 0 ≤ stride_dqm ∧ 0 ≤ stride_dkb ∧ 0 ≤ stride_dkh ∧ 0 ≤ stride_dkn
                   ∧ 0 ≤ stride_dvb ∧ 0 ≤ stride_dvh ∧ 0 ≤ stride_dvn ∧ 0 ≤ stride_dob ∧ 0 ≤ stride_doh
                   ∧ 0 ≤ stride_dom ∧ 0 ≤ stride_lse_b ∧ 0 ≤ stride_lse_h ∧ 0 ≤ stride_delta_b
                   ∧ 0 ≤ stride_delta_h },
        -- `tt.pointer_range = 32`: Triton compiles this variant for storages of at most `2^31 - 1`
        -- bytes, which hold every element
        { holds := ((B - 1) * stride_qb + (HQ - 1) * stride_qh + (Lq - 1) * stride_qm + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_kb + (HK - 1) * stride_kh + (Lk - 1) * stride_kn + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_vb + (HK - 1) * stride_vh + (Lk - 1) * stride_vn + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_dqb + (HQ - 1) * stride_dqh + (Lq - 1) * stride_dqm + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_dkb + (HK - 1) * stride_dkh + (Lk - 1) * stride_dkn + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_dvb + (HK - 1) * stride_dvh + (Lk - 1) * stride_dvn + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_dob + (HQ - 1) * stride_doh + (Lq - 1) * stride_dom + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_lse_b + (HQ - 1) * stride_lse_h + Lq) * 4 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_delta_b + (HQ - 1) * stride_delta_h + Lq) * 4 < 2 ^ (31 : Layout.Expr) },
        -- addresses have 48 bits, as the base of a buffer resource
        { holds := Q < 2 ^ (48 : Layout.Expr) ∧ K < 2 ^ (48 : Layout.Expr) ∧ V < 2 ^ (48 : Layout.Expr)
                   ∧ DO < 2 ^ (48 : Layout.Expr) ∧ DQ < 2 ^ (48 : Layout.Expr) ∧ DK < 2 ^ (48 : Layout.Expr)
                   ∧ DV < 2 ^ (48 : Layout.Expr) ∧ M < 2 ^ (48 : Layout.Expr) ∧ Delta < 2 ^ (48 : Layout.Expr) } ]
      -- the tolerance of the FlashAttention-2 gradients, which their PTX certificates prove
      outputs := [
        -- `adj_dq` and `offs_dq` (`:4393`), `adj_dk` and `adj_dv` (`:4258`, `:4254`)
        { tensor := output.dq[b, i, h, d]
          tolerance := (.scaled (7 / 100) (1 / 100000))
          scale  := input.scale.dq[b, i, h, d]
          var    := DQ
          layout := b * stride_dqb + h * stride_dqh + i * stride_dqm + d * stride_dqd },
        { tensor := output.dk[b, j, g, d]
          tolerance := (.scaled (7 / 100) (1 / 100000))
          scale  := input.scale.dk[b, j, g, d]
          var    := DK
          layout := b * stride_dkb + g * stride_dkh + j * stride_dkn + d * stride_dkd },
        { tensor := output.dv[b, j, g, d]
          tolerance := (.scaled (7 / 100) (1 / 100000))
          scale  := input.scale.dv[b, j, g, d]
          var    := DV
          layout := b * stride_dvb + g * stride_dvh + j * stride_dvn + d * stride_dvd } ] }

/-- `spec` on the inputs for which the PTX certificates prove the tolerance. -/
def toleranceSpec : KernelSpec (Inputs 𝕜 B Hk G D Lq Lk) (Outputs 𝕜 B Hk G D Lq Lk) :=
  { spec B Hk G D Lq Lk with
    Pre := fun state input => (spec B Hk G D Lq Lk).Pre state input ∧ input.ProbabilityInRange }

end

/-! ### The captured build -/

private def i32 (offset : ℕ) : SrcVar := .kernarg offset (.int .w32 true)
private def tensorAt (offset : ℕ) (format : FloatFormat) : SrcVar := .kernarg offset (.pointer (.float format))

/-- The compiled signature (`kernel.ttir`, the same for both targets) at the offsets of the code
objects' metadata, and the values the build fixes: two heads, head size 128 and key blocks of 64. -/
def vars : List (String × SrcVar) :=
  [("Q", tensorAt 0 .bf16), ("K", tensorAt 8 .bf16), ("V", tensorAt 16 .bf16),
   ("sm_scale", .kernarg 24 (.float .fp32)), ("DO", tensorAt 32 .bf16), ("DQ", tensorAt 40 .bf16),
   ("DK", tensorAt 48 .bf16), ("DV", tensorAt 56 .bf16), ("M", tensorAt 64 .fp32),
   ("Delta", tensorAt 72 .fp32), ("stride_qb", i32 80), ("stride_qh", i32 84), ("stride_qm", i32 88),
   ("stride_kb", i32 92), ("stride_kh", i32 96), ("stride_kn", i32 100), ("stride_vb", i32 104),
   ("stride_vh", i32 108), ("stride_vn", i32 112), ("stride_dqb", i32 116), ("stride_dqh", i32 120),
   ("stride_dqm", i32 124), ("stride_dkb", i32 128), ("stride_dkh", i32 132), ("stride_dkn", i32 136),
   ("stride_dvb", i32 140), ("stride_dvh", i32 144), ("stride_dvn", i32 148), ("stride_lse_b", i32 152),
   ("stride_lse_h", i32 156), ("stride_delta_b", i32 160), ("stride_delta_h", i32 164),
   ("stride_dob", i32 168), ("stride_doh", i32 172), ("stride_dom", i32 176), ("stride_dropoutb", i32 180),
   ("stride_dropouth", i32 184), ("stride_dropoutm", i32 188), ("stride_dropoutn", i32 192),
   ("stride_az", i32 196), ("stride_ah", i32 200), ("max_seqlen_q", i32 204), ("max_seqlen_k", i32 208),
   ("dropout_p", .kernarg 212 (.float .fp32)), ("stride_qd", .compileTime 1), ("stride_kd", .compileTime 1),
   ("stride_vd", .compileTime 1), ("stride_dqd", .compileTime 1), ("stride_dkd", .compileTime 1),
   ("stride_dvd", .compileTime 1), ("stride_lse_m", .compileTime 1), ("stride_delta_m", .compileTime 1),
   ("stride_dod", .compileTime 1), ("HQ", .compileTime 2), ("HK", .compileTime 2),
   ("ACTUAL_HEAD_DIM_QK", .compileTime 128), ("ACTUAL_HEAD_DIM_V", .compileTime 128),
   ("WINDOW_SIZE_LEFT", .compileTime (-1)), ("WINDOW_SIZE_RIGHT", .compileTime (-1)),
   ("USE_SLIDING_WINDOW", .compileTime 0), ("IS_VARLEN", .compileTime 0), ("IS_FP8", .compileTime 0),
   ("USE_ALIBI", .compileTime 0), ("ENABLE_DROPOUT", .compileTime 0), ("BLOCK_N1", .compileTime 64)]

/-- The names `kernel.ttir` gives `tt.divisibility = 16`: the pointers, the strides and the lengths. -/
def divisibleBy : List (String × ℕ) :=
  ["Q", "K", "V", "DO", "DQ", "DK", "DV", "M", "Delta", "stride_qb", "stride_qh", "stride_qm", "stride_kb",
    "stride_kh", "stride_kn", "stride_vb", "stride_vh", "stride_vn", "stride_dqb", "stride_dqh",
    "stride_dqm", "stride_dkb", "stride_dkh", "stride_dkn", "stride_dvb", "stride_dvh", "stride_dvn",
    "stride_lse_b", "stride_lse_h", "stride_delta_b", "stride_delta_h", "stride_dob", "stride_doh",
    "stride_dom", "stride_dropoutb", "stride_dropouth", "stride_dropoutm", "stride_dropoutn", "stride_az",
    "stride_ah", "max_seqlen_q", "max_seqlen_k"].map (·, 16)

/-- Two user SGPRs for the kernarg pointer and 14 preloaded words, a kernarg segment of 232 bytes, and
the 16384 bytes of LDS Triton launches the kernel with. -/
def abi : Abi where
  userSgprCount := 16
  mode := .standard
  preloadLength := 14
  kernargBytes := 232
  kernargAlign := 8
  ldsBytes := 16384

/-- The kernel at every batch size and length, in workgroups of 4 full waves. -/
def memSpec (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] : MemSpec where
  Sizes := AttnFwd.Sizes
  State _ := Unit
  In sizes := Inputs 𝕜 sizes.batch sizes.keyHeads sizes.group sizes.headDim sizes.queries sizes.keys
  Out sizes := Outputs 𝕜 sizes.batch sizes.keyHeads sizes.group sizes.headDim sizes.queries sizes.keys
  spec sizes := spec sizes.batch sizes.keyHeads sizes.group sizes.headDim sizes.queries sizes.keys
  binding := .ofVars vars
  abi
  groupSize := ⟨256, 1, 1⟩
  divisibleBy

/-- The same kernel, for the certificate of its results. -/
def toleranceMemSpec (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] : MemSpec :=
  { memSpec 𝕜 with
    spec := fun sizes =>
      toleranceSpec sizes.batch sizes.keyHeads sizes.group sizes.headDim sizes.queries sizes.keys }

/-- What a certificate of a program proves, on the domains of the PTX certificates. On all of `memSpec`'s
launches, those without keys included, every execution keeps the wait states of `target`, meets no fault or
deadlock, ends, and changes no byte outside the outputs. Its waves conflict only by storing equal bytes to one
LDS address with one width, as PTX admits it (`Pending.SameWord`). On `toleranceMemSpec`'s launches the results are right too. -/
structure Certified (target : Target) (program : Program) (entry : ℕ) : Prop where
  safe : ∀ firmware L before, (memSpec ℝ).pre ℝ L before →
    ∀ waves (start : Machine L.Group waves), L.Starts abi firmware entry before start →
    start.Meets target program ((memSpec ℝ).access ℝ L before) (fun _ => False)
      ((memSpec ℝ).frame ℝ L before) (fun _ _ number => number = .bits)
  results : (toleranceMemSpec ℝ).Verified ℝ target program entry

/-! ### Expected statements -/

/-- The words of `bwd_kernel_fused_noncausal.kd` in the captured code objects, `811b8721…` and
`365b305c…`. -/
def descriptor : Target → List ℕ
  | .gfx950 =>
    [0x0, 0x0, 0xe8, 0x0, 0x1040, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3f, 0xaf036e, 0x3a0, 0xe0008, 0x0]
  | .gfx942 =>
    [0x0, 0x0, 0xe8, 0x0, 0x1040, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3f, 0xaf0375, 0x3a0, 0xe0008, 0x0]

/-- The explicit and hidden arguments of the metadata note, the same for both targets. -/
def arguments : List Launch.Arg :=
  [⟨0, 8⟩, ⟨8, 8⟩, ⟨16, 8⟩, ⟨24, 4⟩] ++ (List.range 6).map (fun k => ⟨32 + 8 * k, 8⟩) ++
    (List.range 34).map (fun k => ⟨80 + 4 * k, 4⟩) ++ [⟨216, 8⟩, ⟨224, 8⟩]

/-- Both descriptors ask for `abi`. -/
def DescriptorExpected : Prop :=
  ∀ target, Abi.ofDescriptor (descriptor target) 8 16384 = .ok abi

/-- Every argument is one of the code object's, and every one of its explicit arguments has a name. -/
def VarsFit : Prop :=
  (vars.all fun entry => entry.2.fits arguments) = true ∧
    vars.filterMap (fun entry => match entry.2 with
      | .kernarg offset type => type.width?.map fun width => (⟨offset, width.bytes⟩ : Launch.Arg)
      | _ => none) = arguments.take 44

open AttnFwd (pointers floats integers BoundInOrder Fixed)

/-- The function of `kernel.ttir`, the same for both targets. -/
def parameters : List (String × SrcType) :=
  pointers .bf16 ["Q", "K", "V"] ++ floats ["sm_scale"] ++ pointers .bf16 ["DO", "DQ", "DK", "DV"] ++
    pointers .fp32 ["M", "Delta"] ++ integers ["stride_qb", "stride_qh", "stride_qm", "stride_kb",
    "stride_kh", "stride_kn", "stride_vb", "stride_vh", "stride_vn", "stride_dqb", "stride_dqh",
    "stride_dqm", "stride_dkb", "stride_dkh", "stride_dkn", "stride_dvb", "stride_dvh", "stride_dvn",
    "stride_lse_b", "stride_lse_h", "stride_delta_b", "stride_delta_h", "stride_dob", "stride_doh",
    "stride_dom", "stride_dropoutb", "stride_dropouth", "stride_dropoutm", "stride_dropoutn",
    "stride_az", "stride_ah", "max_seqlen_q", "max_seqlen_k"] ++ floats ["dropout_p"]

def BindingExpected : Prop := BoundInOrder vars parameters arguments

/-- `kernel.ttir` marks every pointer, every stride and both lengths with `tt.divisibility = 16`: all
parameters but the two floats. -/
def DivisibilityExpected : Prop :=
  divisibleBy = (parameters.filter fun parameter => parameter.1 ∉ ["sm_scale", "dropout_p"]).map
    fun parameter => (parameter.1, 16)

/-- The rows of every tensor are contiguous, there are 2 heads of 128 numbers and blocks of 64 keys, and
no window, mask or option. The kernel is launched as `num_warps = 4` waves of 64 work-items. -/
def BuildExpected : Prop :=
  Fixed vars ["stride_qd", "stride_kd", "stride_vd", "stride_dqd", "stride_dkd", "stride_dvd",
      "stride_lse_m", "stride_delta_m", "stride_dod"] 1 ∧
    Fixed vars ["HQ", "HK"] 2 ∧ Fixed vars ["ACTUAL_HEAD_DIM_QK", "ACTUAL_HEAD_DIM_V"] 128 ∧
    Fixed vars ["WINDOW_SIZE_LEFT", "WINDOW_SIZE_RIGHT"] (-1) ∧
    Fixed vars ["USE_SLIDING_WINDOW", "IS_VARLEN", "IS_FP8", "USE_ALIBI", "ENABLE_DROPOUT"] 0 ∧
    Fixed vars ["BLOCK_N1"] 64 ∧ (memSpec ℝ).groupSize = ⟨4 * 64, 1, 1⟩

/-- Both specifications have the interface of either target's descriptor, the bindings and the divisibility
of `kernel.ttir`, 4 waves of 64 work-items, and no tensor of a state. -/
def MemSpecExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜],
    ∀ contract ∈ [memSpec 𝕜, toleranceMemSpec 𝕜],
      (∀ target, Abi.ofDescriptor (descriptor target) 8 16384 = .ok contract.abi) ∧
      contract.binding = .ofVars vars ∧
      contract.divisibleBy = (parameters.filter fun parameter =>
        parameter.1 ∉ ["sm_scale", "dropout_p"]).map (fun parameter => (parameter.1, 16)) ∧
      contract.groupSize = ⟨4 * 64, 1, 1⟩ ∧ contract.stateViews = {}

/-- They are of `spec` and `toleranceSpec` at every size. -/
def SizesExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜],
    ((memSpec 𝕜).spec = fun sizes : AttnFwd.Sizes =>
      spec sizes.batch sizes.keyHeads sizes.group sizes.headDim sizes.queries sizes.keys) ∧
    (toleranceMemSpec 𝕜).spec = fun sizes : AttnFwd.Sizes =>
      toleranceSpec sizes.batch sizes.keyHeads sizes.group sizes.headDim sizes.queries sizes.keys

/-- No entry of the layout lacks an AMDGPU counterpart. -/
def SupportedExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] (sizes : AttnFwd.Sizes),
    (memSpec 𝕜).check sizes = .ok ()

open AMDGPU.Shared AMDGPU.Shared.Flash2

section
variable {B Hk G D Lq Lk : ℕ} (input : Inputs ℝ B Hk G D Lq Lk)

open Classical in
/-- `P`: `exp` of a score less the stored log-sum-exp, `0` for a key the query may not see. -/
def probability (b : Fin B) (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin Lk) : ℝ :=
  if Sees (input.problem b) i j then
    Real.exp (score (input.problem b) h i j - input.softmax_lse b h i) else 0

/-- `dS`: the gradient in the entry `(i, j)` of `Q Kᵀ`. -/
def scoreGradient (b : Fin B) (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin Lk) : ℝ :=
  probability input b h i j *
    (∑ d, input.dout b i h d * input.v b j (kvHead h) d - input.delta b h i) * input.scale_softmax

def scoreMagnitude (b : Fin B) (h : Fin (Hk * G)) (i : Fin Lq) (j : Fin Lk) : ℝ :=
  probability input b h i j *
    (∑ d, |input.dout b i h d| * |input.v b j (kvHead h) d| + |input.delta b h i|) * |input.scale_softmax|

/-- The sum over the query heads that key-value head `g` serves. -/
def overGroup (g : Fin Hk) (term : Fin (Hk * G) → ℝ) : ℝ := ∑ h, if kvHead h = g then term h else 0

end

/-- The gradients of a build without a softcap, entry by entry. -/
def ResultExpected : Prop :=
  ∀ (B Hk G D Lq Lk : ℕ) (input) (b : Fin B) (d : Fin D), input.softcap = 0 →
    let output := (spec (𝕜 := ℝ) B Hk G D Lq Lk).f_math () input
    (∀ (i : Fin Lq) (h : Fin (Hk * G)),
      output.dq b i h d = ∑ j, scoreGradient input b h i j * input.k b j (kvHead h) d) ∧
    ∀ (j : Fin Lk) (g : Fin Hk),
      output.dk b j g d = overGroup g (fun h => ∑ i, scoreGradient input b h i j * input.q b i h d) ∧
      output.dv b j g d = overGroup g (fun h => ∑ i, probability input b h i j * input.dout b i h d)

/-- The dense inputs within six standard deviations, and `Delta` and the log-sum-exp within what they can
give. -/
def PreExpected : Prop :=
  ∀ (B Hk G D Lq Lk : ℕ) (input),
    (spec (𝕜 := ℝ) B Hk G D Lq Lk).Pre () input ↔
      (∀ b i h d, |input.q b i h d| ≤ 6) ∧ (∀ b j g d, |input.k b j g d| ≤ 6) ∧
      (∀ b j g d, |input.v b j g d| ≤ 6) ∧
      (1 / 2 ^ 126 ≤ input.scale_softmax ∧ input.scale_softmax ≤ 1) ∧
      (∀ b i h d, |input.dout b i h d| ≤ 6) ∧ (∀ b h i, |input.delta b h i| ≤ 9216) ∧
      (∀ b h i, -(5952 / 5) ≤ input.softmax_lse b h i ∧ input.softmax_lse b h i ≤ 584) ∧
      ∀ _ : Fin B, Lq ≤ 2 ^ 17 ∧ Lk ≤ 2 ^ 17

/-- The specification of the FlashAttention-2 gradients, for one split. -/
abbrev flashSpec (B Hk G D Lq Lk : ℕ) :=
  flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec (𝕜 := ℝ) B Hk G D Lk 1 (fun _ => Lq) fun _ => Lk

/-- Without the softcap and slopes that this build lacks, the inputs are those of the PTX kernel launched
on a cleared accumulator. -/
def DomainExpected : Prop :=
  ∀ (B Hk G D Lq Lk : ℕ) (input : Inputs ℝ B Hk G D Lq Lk), input.softcap = 0 →
    input.alibi_slopes = none →
    ((spec B Hk G D Lq Lk).Pre () input ↔ (flashSpec B Hk G D Lq Lk).Pre (fun _ _ _ _ _ => 0) input.flash)

/-- The results are claimed where every probability is at most `1 + 2 ^ -10` too, and are the same. -/
def ToleranceDomainExpected : Prop :=
  ∀ (B Hk G D Lq Lk : ℕ),
    let whole := spec (𝕜 := ℝ) B Hk G D Lq Lk
    let part := toleranceSpec (𝕜 := ℝ) B Hk G D Lq Lk
    (∀ input, part.Pre () input ↔ whole.Pre () input ∧ ∀ b h i j, probability input b h i j ≤ 1 + 1 / 2 ^ 10) ∧
      part.f_math = whole.f_math ∧ part.f_machine = whole.f_machine ∧ part.Layout = whole.Layout

/-- The input ranges alone do not bound the gradients. For some input of the captured sizes in the domain
of both specifications, `dV` is above every fp32 number, for this kernel and for the PTX one. A
probability of that input is out of the range the PTX tolerance proofs assume. -/
def LseRangeAlone : Prop :=
  ∃ input : Inputs ℝ 1 2 1 128 128 128,
    (spec 1 2 1 128 128 128).Pre () input ∧
    (flashSpec 1 2 1 128 128 128).Pre (fun _ _ _ _ _ => 0) input.flash ∧
    input.softcap = 0 ∧ input.alibi_slopes = none ∧
    input.window_size_left = -1 ∧ input.window_size_right = -1 ∧
    (∀ b j g d, 2 ^ 128 < ((spec 1 2 1 128 128 128).f_math () input).dv b j g d) ∧
    (∀ b j h d, 2 ^ 128 < ((flashSpec 1 2 1 128 128 128).f_math (fun _ _ _ _ _ => 0) input.flash).dv b j h d) ∧
    ¬input.ProbabilityInRange

/-- The host launches one workgroup for each key-value head, block of the longer sequence and batch,
on a build without masks and options, with storages below 2 GiB at 48-bit addresses. -/
def LaunchExpected : Prop :=
  ∀ (B Hk G D Lq Lk : ℕ),
    ∃ layout, (spec (𝕜 := ℝ) B Hk G D Lq Lk).Layout = some layout ∧ layout.inputs.length = 22 ∧
      ∀ (env : SourceEnv) (input), Launches layout env () input ↔
        let rows (batch head row : String) (heads length : ℤ) : ℤ :=
          AttnFwd.rowPlace env batch head row (B - 1) (heads - 1) (length - 1) + D
        let entries (tensor : String) : ℤ :=
          (B - 1) * env.value (tensor ++ "_b") + (env.value "HQ" - 1) * env.value (tensor ++ "_h") + Lq
        Flag (env.value "USE_ALIBI") input.alibi_slopes.isSome ∧
        env.value "WINDOW_SIZE_LEFT" = input.window_size_left ∧
        env.value "WINDOW_SIZE_RIGHT" = input.window_size_right ∧
        env.value "HQ" = (Hk * G : ℕ) ∧ env.value "HK" = Hk ∧
        env.value "ACTUAL_HEAD_DIM_QK" = D ∧ env.value "ACTUAL_HEAD_DIM_V" = D ∧
        env.value "max_seqlen_q" = Lq ∧ env.value "max_seqlen_k" = Lk ∧
        GridIs env (env.value "HK")
          (tileCount (if env.value "max_seqlen_q" < env.value "max_seqlen_k" then env.value "max_seqlen_k"
            else env.value "max_seqlen_q") (env.value "BLOCK_N1")) B ∧
        Unused env ["USE_SLIDING_WINDOW", "IS_VARLEN", "IS_FP8", "ENABLE_DROPOUT"] ∧
        (∀ stride ∈ ["qb", "qh", "qm", "kb", "kh", "kn", "vb", "vh", "vn", "dqb", "dqh", "dqm", "dkb",
          "dkh", "dkn", "dvb", "dvh", "dvn", "dob", "doh", "dom", "lse_b", "lse_h", "delta_b", "delta_h"],
          0 ≤ env.value ("stride_" ++ stride)) ∧
        (AttnFwd.SmallStorage (rows "qb" "qh" "qm" (env.value "HQ") Lq) 2 ∧
          AttnFwd.SmallStorage (rows "kb" "kh" "kn" (env.value "HK") Lk) 2 ∧
          AttnFwd.SmallStorage (rows "vb" "vh" "vn" (env.value "HK") Lk) 2 ∧
          AttnFwd.SmallStorage (rows "dqb" "dqh" "dqm" (env.value "HQ") Lq) 2 ∧
          AttnFwd.SmallStorage (rows "dkb" "dkh" "dkn" (env.value "HK") Lk) 2 ∧
          AttnFwd.SmallStorage (rows "dvb" "dvh" "dvn" (env.value "HK") Lk) 2 ∧
          AttnFwd.SmallStorage (rows "dob" "doh" "dom" (env.value "HQ") Lq) 2 ∧
          AttnFwd.SmallStorage (entries "stride_lse") 4 ∧ AttnFwd.SmallStorage (entries "stride_delta") 4) ∧
        ∀ pointer ∈ ["Q", "K", "V", "DO", "DQ", "DK", "DV", "M", "Delta"], env.value pointer < 2 ^ 48

/-- A launch of the captured build exists, on inputs in range and with the divisibility it needs. -/
def LaunchExists : Prop :=
  ∃ layout env input, (spec (𝕜 := ℝ) 1 2 1 128 128 128).Layout = some layout ∧
    Launches layout env () input ∧ (toleranceSpec (𝕜 := ℝ) 1 2 1 128 128 128).Pre () input ∧
    (vars.all fun entry => match entry.2 with
      | .compileTime k => env.value entry.1 == k
      | _ => true) = true ∧
    ∀ entry ∈ divisibleBy, (entry.2 : ℤ) ∣ env.value entry.1

/-- Some launch meets every precondition of `memSpec`, its memory and placement included. -/
def SatisfiableExpected : Prop := ∃ L before, (memSpec ℝ).pre ℝ L before

/-- Some launch meets those of the certificate of the results too. -/
def ToleranceSatisfiableExpected : Prop := ∃ L before, (toleranceMemSpec ℝ).pre ℝ L before

/-- No tensor's padding but its own may be touched. -/
def BuffersExpected : Prop :=
  ∀ B Hk G D Lq Lk : ℕ, BuffersNamed (spec (𝕜 := ℝ) B Hk G D Lq Lk)

/-- The shapes of the inputs of the layout in order, its scalars, its conditions and the grid and block
sizes included. -/
def layoutInputs (B Hk G D Lq Lk : ℕ) : List Spec.Shape :=
  [dims [B, Lq, Hk * G, D], dims [B, Lk, Hk, D], dims [B, Lk, Hk, D], dims [B, Lq, Hk * G, D],
   dims [B, Hk * G, Lq], dims [B, Hk * G, Lq]] ++ scalars 11 ++ [dims [3]] ++ scalars 4

/-- The shapes of its outputs. -/
def layoutOutputs (B Hk G D Lq Lk : ℕ) : List Spec.Shape :=
  [dims [B, Lq, Hk * G, D], dims [B, Lk, Hk, D], dims [B, Lk, Hk, D]]

/-- Where the kernel reads and writes, and to which tolerance: the PTX kernel's. -/
abbrev KernelLayout (B Hk G D Lq Lk : ℕ)
    (layout : Shared.LayoutOf (spec (𝕜 := ℝ) B Hk G D Lq Lk)) : Prop :=
  let spec := spec (𝕜 := ℝ) B Hk G D Lq Lk
  Shaped layout (layoutInputs B Hk G D Lq Lk) (layoutOutputs B Hk G D Lq Lk) ∧
    ∀ (env : SourceEnv) (input),
      let outcome : Outcome _ _ _ := ⟨(), input, (), spec.f_math () input⟩
      let place (b : Fin B) (d : Fin D) (name row : String) (h m : ℕ) : ℤ :=
        AttnFwd.rowPlace env (name ++ "b") (name ++ "h") (name ++ row) b h m +
          d * env.value ("stride_" ++ name ++ "d")
      let read (b : Fin B) (d : Fin D) (index : List ℕ) (value : ℝ) (pointer name row : String)
          (h m : ℕ) :=
        Reads layout env () input index value (env.value pointer) (place b d name row h m)
      let write (b : Fin B) (d : Fin D) (index : List ℕ) (value : ℝ) (pointer name row : String) (h m : ℕ)
          (magnitude : ℝ) :=
        Writes layout env outcome index value (env.value pointer) (place b d name row h m)
          { tolerance := some gradientTolerance } (some magnitude)
      Passes layout () input "sm_scale" input.scale_softmax ∧
      Derives layout env () input [] input.softcap 0 ∧
      (∀ (b : Fin B) (i : Fin Lq) (h : Fin (Hk * G)) (d : Fin D),
        read b d [b, i, h, d] (input.q b i h d) "Q" "q" "m" h i) ∧
      (∀ (b : Fin B) (j : Fin Lk) (g : Fin Hk) (d : Fin D),
        read b d [b, j, g, d] (input.k b j g d) "K" "k" "n" g j) ∧
      (∀ (b : Fin B) (j : Fin Lk) (g : Fin Hk) (d : Fin D),
        read b d [b, j, g, d] (input.v b j g d) "V" "v" "n" g j) ∧
      (∀ (b : Fin B) (i : Fin Lq) (h : Fin (Hk * G)) (d : Fin D),
        read b d [b, i, h, d] (input.dout b i h d) "DO" "do" "m" h i) ∧
      (∀ (b : Fin B) (i : Fin Lq) (h : Fin (Hk * G)),
        Reads layout env () input [b, h, i] (input.softmax_lse b h i) (env.value "M")
          (AttnFwd.rowPlace env "lse_b" "lse_h" "lse_m" b h i)) ∧
      (∀ (b : Fin B) (i : Fin Lq) (h : Fin (Hk * G)),
        Reads layout env () input [b, h, i] (input.delta b h i) (env.value "Delta")
          (AttnFwd.rowPlace env "delta_b" "delta_h" "delta_m" b h i)) ∧
      (input.softcap = 0 →
        (∀ (b : Fin B) (i : Fin Lq) (h : Fin (Hk * G)) (d : Fin D),
          write b d [b, i, h, d] (outcome.output.dq b i h d) "DQ" "dq" "m" h i
            (∑ j, scoreMagnitude input b h i j * |input.k b j (kvHead h) d|)) ∧
        ∀ (b : Fin B) (j : Fin Lk) (g : Fin Hk) (d : Fin D),
          write b d [b, j, g, d] (outcome.output.dk b j g d) "DK" "dk" "n" g j
            (overGroup g fun h => ∑ i, scoreMagnitude input b h i j * |input.q b i h d|) ∧
          write b d [b, j, g, d] (outcome.output.dv b j g d) "DV" "dv" "n" g j
            (overGroup g fun h => ∑ i, probability input b h i j * |input.dout b i h d|))

def LayoutExpected : Prop :=
  ∀ (B Hk G D Lq Lk : ℕ),
    let spec := spec (𝕜 := ℝ) B Hk G D Lq Lk
    ∃ layout, spec.Layout = some layout ∧ KernelLayout B Hk G D Lq Lk layout

end AMDGPU.AITER.BwdNoncausal

end
