import AMDGPU.AITER.BwdPreprocess
import AMDGPU.Lowering.Contract.LaunchSpec
import AMDGPU.Lowering.MemSpec
import Spec.Attribute
import Spec.Numerics.InputRange
import Spec.TensorOps.Tensor

/-!
# `aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py`

## `_bwd_preprocess` (`:2775`, AITER `581579ab`; `:2770`, `e7d2453f`)

`Delta[b, h, m] = ∑ d, Out[b, h, m, d] * DO[b, h, m, d]`, for the dense batch (`IS_VARLEN = False`,
so `cu_seqlens_q` is `None` and `q_start` is 0) and bf16 inputs (`IS_FP8 = False`). The layout is
written from the function's signature and offsets and from its host, not from the machine code.
-/

noncomputable section

namespace AMDGPU.AITER.BwdPreprocess.Source

open Spec Spec.Numerics AMDGPU.Lowering

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]

structure Sizes where
  batch : ℕ
  heads : ℕ
  /-- `max_seqlen_q` -/
  queries : ℕ
  /-- `HEAD_DIM_V` -/
  headDim : ℕ

structure Inputs (𝕜 : Type) (B H M D : ℕ) where
  /-- the forward's output -/
  Out : Tensor 𝕜 [B, H, M, D]
  /-- its gradient -/
  DO : Tensor 𝕜 [B, H, M, D]

section
variable (B H M D : ℕ)

-- the layout's entries elaborate past the default limit
set_option maxHeartbeats 1600000 in
@[kernel "_bwd_preprocess" in "aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py"]
def spec : KernelSpec (Inputs 𝕜 B H M D) (Tensor 𝕜 [B, H, M]) where
  -- as `flash_bwd_preprocess`'s: `Out` is a convex combination of `v`'s rows and `DO` is `randn`
  Pre _ input :=
    (∀ b h m d, |input.Out b h m d| ≤ sigmaRange) ∧ ∀ b h m d, |input.DO b h m d| ≤ sigmaRange
  f_math _ input := fun b h m => ∑ d, input.Out b h m d * input.DO b h m d
  Layout := with (Out, DO, Delta, stride_ob, stride_oh, stride_om, stride_od, stride_dob, stride_doh,
                  stride_dom, stride_dod, stride_delta_b, stride_delta_h, stride_delta_m,
                  max_seqlen_q, PRE_BLOCK, HEAD_DIM_V)
    { inputs := [
        -- `off_o` and `off_do`
        { tensor := input.Out[b, h, m, d]
          var    := Out
          layout := b * stride_ob + h * stride_oh + m * stride_om + d * stride_od },
        { tensor := input.DO[b, h, m, d]
          var    := DO
          layout := b * stride_dob + h * stride_doh + m * stride_dom + d * stride_dod },
        { tensor := M
          var    := max_seqlen_q },
        { tensor := D
          var    := HEAD_DIM_V },
        -- `pre_grid` (`:4762`): `(cdiv(max_seqlen_q, PRE_BLOCK), batch, nheads_q)`
        { grid := ((max_seqlen_q + PRE_BLOCK - 1) / PRE_BLOCK, B, H) },
        -- `torch` has no negative strides
        { holds := 0 ≤ stride_ob ∧ 0 ≤ stride_oh ∧ 0 ≤ stride_om ∧ 0 ≤ stride_dob ∧ 0 ≤ stride_doh
                   ∧ 0 ≤ stride_dom ∧ 0 ≤ stride_delta_b ∧ 0 ≤ stride_delta_h },
        -- `tt.pointer_range = 32`: Triton compiles this variant for storages of at most `2^31 - 1`
        -- bytes, which hold every element
        { holds := ((B - 1) * stride_ob + (H - 1) * stride_oh + (M - 1) * stride_om + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_dob + (H - 1) * stride_doh + (M - 1) * stride_dom + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_delta_b + (H - 1) * stride_delta_h + M) * 4 < 2 ^ (31 : Layout.Expr) },
        -- addresses have 48 bits, as the base of a buffer resource
        { holds := Out < 2 ^ (48 : Layout.Expr) ∧ DO < 2 ^ (48 : Layout.Expr)
                   ∧ Delta < 2 ^ (48 : Layout.Expr) } ]
      outputs := [
        -- eight roundings lie between a product and the sum, each within `2^-24` of its value, and
        -- products below the normal range are rounded to a multiple of `2^-149`
        { tensor := output[b, h, m]
          tolerance := (.scaled (1 / 2 ^ 20) (1 / 2 ^ 142))
          scale  := (fun b h m => ∑ d, |input.Out b h m d * input.DO b h m d|)[b, h, m]
          var    := Delta
          layout := b * stride_delta_b + h * stride_delta_h + m * stride_delta_m } ] }

end

/-- The compiled signature (`kernel.ttir`, the same for both targets) at the offsets of the code
object's metadata. Triton passes the unit strides, `PRE_BLOCK` and `HEAD_DIM_V` at compile time. -/
def vars : List (String × SrcVar) :=
  [("Out", .kernarg 0 (.pointer (.float .bf16))), ("DO", .kernarg 8 (.pointer (.float .bf16))),
   ("Delta", .kernarg 16 (.pointer (.float .fp32))), ("stride_ob", .kernarg 24 (.int .w32 true)),
   ("stride_oh", .kernarg 28 (.int .w32 true)), ("stride_om", .kernarg 32 (.int .w32 true)),
   ("stride_dob", .kernarg 36 (.int .w32 true)), ("stride_doh", .kernarg 40 (.int .w32 true)),
   ("stride_dom", .kernarg 44 (.int .w32 true)), ("stride_delta_b", .kernarg 48 (.int .w32 true)),
   ("stride_delta_h", .kernarg 52 (.int .w32 true)), ("max_seqlen_q", .kernarg 56 (.int .w32 true)),
   ("stride_od", .compileTime 1), ("stride_dod", .compileTime 1), ("stride_delta_m", .compileTime 1),
   ("PRE_BLOCK", .compileTime 64), ("HEAD_DIM_V", .compileTime 128)]

/-- The names `kernel.ttir` gives `tt.divisibility = 16`: all its parameters. -/
def divisibleBy : List (String × ℕ) :=
  ["Out", "DO", "Delta", "stride_ob", "stride_oh", "stride_om", "stride_dob", "stride_doh",
    "stride_dom", "stride_delta_b", "stride_delta_h", "max_seqlen_q"].map (·, 16)

/-- The kernel at every size, with the launch Triton gives it: workgroups of 512 work-items, 256
bytes of LDS and a kernarg segment of 80 bytes aligned to 8. -/
def memSpec (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] : MemSpec where
  Sizes := Sizes
  State _ := Unit
  In sizes := Inputs 𝕜 sizes.batch sizes.heads sizes.queries sizes.headDim
  Out sizes := Tensor 𝕜 [sizes.batch, sizes.heads, sizes.queries]
  spec sizes := spec sizes.batch sizes.heads sizes.queries sizes.headDim
  binding := .ofVars vars
  abi := Contract.capturedAbi
  groupSize := ⟨512, 1, 1⟩
  divisibleBy

/-- Every variable lies in one argument of either target's code object. -/
def VarsFit : Prop :=
  ∀ target, vars.all fun entry => entry.2.fits (Contract.capturedArgs target)

/-- The statement about the machine code implies the specification of the source: a program that is
`Correct` meets `memSpec` over every ordered field. -/
def CorrectSuffices : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (target : Target)
    (words descriptor : List ℕ), launchAbi descriptor = .ok (memSpec 𝕜).abi →
    Correct target words descriptor → ∃ entries, Decode.code target words = .ok entries ∧
      (memSpec 𝕜).Verified 𝕜 (Decode.program entries) 0

/-- The assumptions of a launch are met by some launch with an active row. -/
def LaunchExists : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜], ∃ L before,
    (memSpec 𝕜).pre 𝕜 L before ∧
      ∃ sizes state input, (memSpec 𝕜).Holds 𝕜 L before sizes state input ∧
        0 < sizes.batch ∧ 0 < sizes.heads ∧ 0 < sizes.queries

end AMDGPU.AITER.BwdPreprocess.Source

end
