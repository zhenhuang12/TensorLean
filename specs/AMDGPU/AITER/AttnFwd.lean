import AMDGPU.AITER.AttnFwdShape
import AMDGPU.Lowering.Descriptor
import AMDGPU.Lowering.MemSpec
import AMDGPU.Shared.KernelFlash2FwdSpec
import AMDGPU.Shared.KernelBuffer
import AMDGPU.Shared.KernelLayout
import Spec.Attribute
import Spec.Numerics.InputRange

/-!
# `aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py`

## `attn_fwd` (`:793`, AITER `581579ab`; `:926`, `e7d2453f`)

`O = softmax(S) V` and `LSE = logsumexp(S)`, with `S = SM_SCALE * Q Kᵀ`, for the captured build: a
dense batch of bf16 tensors, without a causal mask, a window, dropout, a bias, ALiBi or returned
scores. The layout is written from the function's signature and offsets and from its host
`attention_forward_prefill_triton_impl`, not from the machine code. Line numbers are those of
`581579ab`.

The mathematics is `flash_fwd_kernel`'s of FlashAttention-2 (`flash.scores`, `attention`), and so are
the input ranges and the tolerances. Every query of this build sees every key, so the rows without a
key, where AITER stores `-∞` or `0` and FlashAttention `+∞`, do not occur.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwd

open Spec Spec.Numerics AMDGPU.Lowering
open CUDA.flash_attention_2.src.csrc.flash_attn.src
open flash_fwd_launch_template (attention)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

structure Sizes where
  batch : ℕ
  /-- `HK` -/
  keyHeads : ℕ
  /-- `HQ // HK` -/
  group : ℕ
  /-- `ACTUAL_BLOCK_DMODEL_QK`, `ACTUAL_BLOCK_DMODEL_V` -/
  headDim : ℕ
  /-- `MAX_SEQLENS_Q` -/
  queries : ℕ
  /-- `MAX_SEQLENS_K` -/
  keys : ℕ

/-- The batch, every problem with the same lengths. -/
abbrev Inputs (𝕜 : Type) (B Hk G D Lq Lk : ℕ) :=
  flash.BatchAttn 𝕜 B Hk G D (fun _ => Lq) (fun _ => Lk)

structure Outputs (𝕜 : Type) (B H D Lq : ℕ) where
  o : Tensor 𝕜 [B, Lq, H, D]
  softmax_lse : Tensor (WithBot 𝕜) [B, H, Lq]

section
variable (B Hk G D Lq Lk : ℕ)

-- the layout's entries elaborate past the default limit
set_option maxHeartbeats 1600000 in
@[kernel "attn_fwd" in "aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/fwd_prefill.py"]
def spec : KernelSpec (Inputs 𝕜 B Hk G D Lq Lk) (Outputs 𝕜 B (Hk * G) D Lq) where
  -- `flash_fwd_kernel_spec`'s ranges. Those of `scale_softmax`, `softcap` and `alibi_slopes` are not
  -- needed: the build fixes all three (`DomainExpected`)
  Pre _ input :=
    (∀ b i h d, |input.q b i h d| ≤ sigmaRange) ∧ (∀ b j g d, |input.k b j g d| ≤ sigmaRange) ∧
    (∀ b j g d, |input.v b j g d| ≤ sigmaRange) ∧ ∀ _ : Fin B, Lk ≤ 131072
  f_math _ input :=
    let out (b : Fin B) := attention (input.problem b) (flash.visible (input.problem b))
    { o := fun b i h d => (out b).o h i d
      softmax_lse := fun b h i => (out b).softmax_lse h i }
  Layout := with (Q, K, V, LSE, Out, stride_qz, stride_qh, stride_qm, stride_qk, stride_kz, stride_kh,
                  stride_kn, stride_kk, stride_vz, stride_vh, stride_vk, stride_vn, stride_oz, stride_oh,
                  stride_om, stride_on, stride_lse_z, stride_lse_h, stride_lse_m, HQ, HK,
                  ACTUAL_BLOCK_DMODEL_QK, ACTUAL_BLOCK_DMODEL_V, MAX_SEQLENS_Q, MAX_SEQLENS_K, SM_SCALE,
                  WINDOW_SIZE_LEFT, WINDOW_SIZE_RIGHT, IS_CAUSAL, USE_SLIDING_WINDOW, IS_VARLEN, IS_FP8,
                  USE_ALIBI, USE_BIAS, ENABLE_DROPOUT, RETURN_SCORES, BLOCK_M)
    { inputs := [
        -- `q_ptrs`, `k_ptrs`, `v_ptrs` (`:1042` to `:1046`), with `off_h_k = off_h_q // GROUP_SIZE`
        { tensor := input.q[b, i, h, d]
          var    := Q
          layout := b * stride_qz + h * stride_qh + i * stride_qm + d * stride_qk },
        { tensor := input.k[b, j, g, d]
          var    := K
          layout := b * stride_kz + g * stride_kh + j * stride_kn + d * stride_kk },
        { tensor := input.v[b, j, g, d]
          var    := V
          layout := b * stride_vz + g * stride_vh + j * stride_vk + d * stride_vn },
        { tensor := input.scale_softmax
          var    := SM_SCALE },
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
          var    := ACTUAL_BLOCK_DMODEL_QK },
        { tensor := D
          var    := ACTUAL_BLOCK_DMODEL_V },
        { tensor := Lq
          var    := MAX_SEQLENS_Q },
        { tensor := Lk
          var    := MAX_SEQLENS_K },
        -- `grid` (`:1743`): `(nheads_q, cdiv(max_seqlens_q, BLOCK_M), batch)`
        { grid := (HQ, (MAX_SEQLENS_Q + BLOCK_M - 1) / BLOCK_M, B) },
        { holds := IS_CAUSAL = 0 ∧ USE_SLIDING_WINDOW = 0 ∧ IS_VARLEN = 0 ∧ IS_FP8 = 0 ∧ USE_BIAS = 0
                   ∧ ENABLE_DROPOUT = 0 ∧ RETURN_SCORES = 0 },
        { holds := 0 < MAX_SEQLENS_K ∧ 0 < HK },
        -- `torch` has no negative strides
        { holds := 0 ≤ stride_qz ∧ 0 ≤ stride_qh ∧ 0 ≤ stride_qm ∧ 0 ≤ stride_kz ∧ 0 ≤ stride_kh
                   ∧ 0 ≤ stride_kn ∧ 0 ≤ stride_vz ∧ 0 ≤ stride_vh ∧ 0 ≤ stride_vk ∧ 0 ≤ stride_oz
                   ∧ 0 ≤ stride_oh ∧ 0 ≤ stride_om ∧ 0 ≤ stride_lse_z ∧ 0 ≤ stride_lse_h },
        -- `tt.pointer_range = 32`: Triton compiles this variant for storages of at most `2^31 - 1`
        -- bytes, which hold every element
        { holds := ((B - 1) * stride_qz + (HQ - 1) * stride_qh + (Lq - 1) * stride_qm + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_kz + (HK - 1) * stride_kh + (Lk - 1) * stride_kn + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_vz + (HK - 1) * stride_vh + (Lk - 1) * stride_vk + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_oz + (HQ - 1) * stride_oh + (Lq - 1) * stride_om + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_lse_z + (HQ - 1) * stride_lse_h + Lq) * 4 < 2 ^ (31 : Layout.Expr) },
        -- addresses have 48 bits, as the base of a buffer resource
        { holds := Q < 2 ^ (48 : Layout.Expr) ∧ K < 2 ^ (48 : Layout.Expr) ∧ V < 2 ^ (48 : Layout.Expr)
                   ∧ LSE < 2 ^ (48 : Layout.Expr) ∧ Out < 2 ^ (48 : Layout.Expr) } ]
      -- the tolerances of `flash_fwd_kernel_spec` for bf16, which its PTX certificates prove
      outputs := [
        -- `o_ptrs` (`:1332`)
        { tensor := output.o[b, i, h, d]
          tolerance := (.scaled (5 / 100) (1 / 100000))
          scale  := input.scale[b, i, h, d]
          var    := Out
          layout := b * stride_oz + h * stride_oh + i * stride_om + d * stride_on },
        -- `l_ptrs` (`:1315`)
        { tensor := output.softmax_lse[b, h, i]
          tolerance := (.allclose (2 / 100) (13 / 10000000))
          var    := LSE
          layout := b * stride_lse_z + h * stride_lse_h + i * stride_lse_m } ] }

end

/-! ### The captured build -/

private def i32 (offset : ℕ) : SrcVar := .kernarg offset (.int .w32 true)
private def tensorAt (offset : ℕ) (format : FloatFormat) : SrcVar := .kernarg offset (.pointer (.float format))

/-- The compiled signature (`kernel.ttir`, the same for both targets) at the offsets of the code
objects' metadata, and the values the build fixes: two heads, 128 queries and keys, head size 128.
`SM_SCALE` is `128 ** -0.5` as the fp32 constant of the TTIR. -/
def vars : List (String × SrcVar) :=
  [("Q", tensorAt 0 .bf16), ("K", tensorAt 8 .bf16), ("V", tensorAt 16 .bf16), ("LSE", tensorAt 24 .fp32),
   ("Out", tensorAt 32 .bf16), ("stride_qz", i32 40), ("stride_qh", i32 44), ("stride_qm", i32 48),
   ("stride_kz", i32 52), ("stride_kh", i32 56), ("stride_kn", i32 60), ("stride_vz", i32 64),
   ("stride_vh", i32 68), ("stride_vk", i32 72), ("stride_oz", i32 76), ("stride_oh", i32 80),
   ("stride_om", i32 84), ("stride_bz", i32 88), ("stride_bh", i32 92), ("stride_bm", i32 96),
   ("stride_bn", i32 100), ("stride_az", i32 104), ("stride_ah", i32 108), ("stride_sz", i32 112),
   ("stride_sh", i32 116), ("stride_sm", i32 120), ("stride_sn", i32 124), ("stride_lse_z", i32 128),
   ("stride_lse_h", i32 132), ("dropout_p", .kernarg 136 (.float .fp32)), ("philox_seed", i32 140),
   ("philox_offset_base", i32 144), ("stride_qk", .compileTime 1), ("stride_kk", .compileTime 1),
   ("stride_vn", .compileTime 1), ("stride_on", .compileTime 1), ("stride_lse_m", .compileTime 1),
   ("HQ", .compileTime 2), ("HK", .compileTime 2), ("ACTUAL_BLOCK_DMODEL_QK", .compileTime 128),
   ("ACTUAL_BLOCK_DMODEL_V", .compileTime 128), ("MAX_SEQLENS_Q", .compileTime 128),
   ("MAX_SEQLENS_K", .compileTime 128), ("SM_SCALE", .compileTimeReal (11863283 / 134217728)),
   ("WINDOW_SIZE_LEFT", .compileTime (-1)), ("WINDOW_SIZE_RIGHT", .compileTime (-1)),
   ("IS_CAUSAL", .compileTime 0), ("USE_SLIDING_WINDOW", .compileTime 0), ("IS_VARLEN", .compileTime 0),
   ("IS_FP8", .compileTime 0), ("USE_ALIBI", .compileTime 0), ("USE_BIAS", .compileTime 0),
   ("ENABLE_DROPOUT", .compileTime 0), ("RETURN_SCORES", .compileTime 0), ("BLOCK_M", .compileTime 128)]

/-- The names `kernel.ttir` gives `tt.divisibility = 16`: the pointers and the strides. -/
def divisibleBy : List (String × ℕ) :=
  ["Q", "K", "V", "LSE", "Out", "stride_qz", "stride_qh", "stride_qm", "stride_kz", "stride_kh",
    "stride_kn", "stride_vz", "stride_vh", "stride_vk", "stride_oz", "stride_oh", "stride_om",
    "stride_bz", "stride_bh", "stride_bm", "stride_bn", "stride_az", "stride_ah", "stride_sz",
    "stride_sh", "stride_sm", "stride_sn", "stride_lse_z", "stride_lse_h"].map (·, 16)

/-- Two user SGPRs for the kernarg pointer and 14 preloaded words, a kernarg segment of 168 bytes, and
the 32768 bytes of LDS Triton launches the kernel with. -/
def abi : Abi where
  userSgprCount := 16
  mode := .standard
  preloadLength := 14
  kernargBytes := 168
  kernargAlign := 8
  ldsBytes := 32768

/-- The kernel at every batch size, in workgroups of 4 full waves. -/
def memSpec (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] : MemSpec where
  Sizes := Sizes
  State _ := Unit
  In sizes := Inputs 𝕜 sizes.batch sizes.keyHeads sizes.group sizes.headDim sizes.queries sizes.keys
  Out sizes := Outputs 𝕜 sizes.batch (sizes.keyHeads * sizes.group) sizes.headDim sizes.queries
  spec sizes := spec sizes.batch sizes.keyHeads sizes.group sizes.headDim sizes.queries sizes.keys
  binding := .ofVars vars
  abi
  groupSize := ⟨256, 1, 1⟩
  divisibleBy

/-- The interface of each target's code object. gfx942's code spills to 180 bytes per work-item. -/
def targetAbi : Target → Abi
  | .gfx950 => abi
  | .gfx942 => { abi with privateBytes := 180 }

/-- `memSpec`, launched as the code object of `target` asks. -/
def targetMemSpec (target : Target) (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] : MemSpec :=
  { memSpec 𝕜 with abi := targetAbi target }

/-! ### Expected statements -/

/-- The words of `attn_fwd.kd` in the captured code objects, `89051081…` and `6a31b9f9…`. -/
def descriptor : Target → List ℕ
  | .gfx950 =>
    [0x0, 0x0, 0xa8, 0x0, 0x10c0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3e, 0xaf031f, 0x3a0, 0xe0008, 0x0]
  | .gfx942 =>
    [0x0, 0xb4, 0xa8, 0x0, 0x10c0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3f, 0xaf031f, 0x3a1, 0xe0008, 0x0]

/-- The explicit and hidden arguments of the metadata note, the same for both targets. -/
def arguments : List Launch.Arg :=
  (List.range 5).map (fun k => ⟨8 * k, 8⟩) ++ (List.range 27).map (fun k => ⟨40 + 4 * k, 4⟩) ++
    [⟨152, 8⟩, ⟨160, 8⟩]

/-- gfx950's descriptor asks for `abi`. gfx942's code spills to a private segment of 180 bytes for each
work-item, and the rest of its interface is the same. -/
def DescriptorExpected : Prop :=
  Abi.ofDescriptor (descriptor .gfx950) 8 32768 = .ok abi ∧
    Abi.ofDescriptor (descriptor .gfx942) 8 32768 = .ok { abi with privateBytes := 180 }

/-- The specification of each target starts its waves as that target's descriptor says. -/
def TargetDescriptorExpected : Prop :=
  ∀ target, Abi.ofDescriptor (descriptor target) 8 32768 = .ok (targetMemSpec target ℝ).abi

/-- Every argument is one of the code object's, and every one of its explicit arguments has a name. -/
def VarsFit : Prop :=
  (vars.all fun entry => entry.2.fits arguments) = true ∧
    vars.filterMap (fun entry => match entry.2 with
      | .kernarg offset type => type.width?.map fun width => (⟨offset, width.bytes⟩ : Launch.Arg)
      | _ => none) = arguments.take 32

/-- Parameters of one type, in order. -/
def pointers (format : FloatFormat) (names : List String) : List (String × SrcType) :=
  names.map (·, .pointer (.float format))

def floats (names : List String) : List (String × SrcType) := names.map (·, .float .fp32)

def integers (names : List String) : List (String × SrcType) := names.map (·, .int .w32 true)

/-- The parameters of the compiled function, in the order of `kernel.ttir`, are at the offsets of the
metadata note one after another, and no name is bound twice. -/
def BoundInOrder (vars : List (String × SrcVar)) (parameters : List (String × SrcType))
    (arguments : List Launch.Arg) : Prop :=
  vars.take parameters.length = List.zipWith (fun parameter argument =>
      (parameter.1, .kernarg argument.offset parameter.2)) parameters arguments ∧
    (vars.map Prod.fst).Nodup

/-- The build fixes each of `names` to `value`. -/
def Fixed (vars : List (String × SrcVar)) (names : List String) (value : ℤ) : Prop :=
  ∀ name ∈ names, Binding.ofVars vars name = some (.compileTime value)

/-- The function of `kernel.ttir`, the same for both targets. -/
def parameters : List (String × SrcType) :=
  pointers .bf16 ["Q", "K", "V"] ++ pointers .fp32 ["LSE"] ++ pointers .bf16 ["Out"] ++ integers
    ["stride_qz", "stride_qh", "stride_qm", "stride_kz", "stride_kh", "stride_kn", "stride_vz",
    "stride_vh", "stride_vk", "stride_oz", "stride_oh", "stride_om", "stride_bz", "stride_bh",
    "stride_bm", "stride_bn", "stride_az", "stride_ah", "stride_sz", "stride_sh", "stride_sm",
    "stride_sn", "stride_lse_z", "stride_lse_h"] ++ floats ["dropout_p"] ++ integers ["philox_seed",
    "philox_offset_base"]

def BindingExpected : Prop := BoundInOrder vars parameters arguments

/-- `kernel.ttir` marks every pointer and every stride with `tt.divisibility = 16`, and no other
parameter. -/
def DivisibilityExpected : Prop :=
  divisibleBy = (parameters.filter fun parameter =>
    parameter.1 ∉ ["dropout_p", "philox_seed", "philox_offset_base"]).map fun parameter =>
      (parameter.1, 16)

/-- The rows of every tensor are contiguous, there are 2 heads of 128 numbers and 128 queries and keys,
no window, mask or option, and the scale is the fp32 number nearest to `128 ^ (-1 / 2)`. The kernel is
launched as `num_warps = 4` waves of 64 work-items, with one tile of 128 queries each. -/
def BuildExpected : Prop :=
  Fixed vars ["stride_qk", "stride_kk", "stride_vn", "stride_on", "stride_lse_m"] 1 ∧
    Fixed vars ["HQ", "HK"] 2 ∧
    Fixed vars ["ACTUAL_BLOCK_DMODEL_QK", "ACTUAL_BLOCK_DMODEL_V", "MAX_SEQLENS_Q", "MAX_SEQLENS_K",
      "BLOCK_M"] 128 ∧
    Fixed vars ["WINDOW_SIZE_LEFT", "WINDOW_SIZE_RIGHT"] (-1) ∧
    Fixed vars ["IS_CAUSAL", "USE_SLIDING_WINDOW", "IS_VARLEN", "IS_FP8", "USE_ALIBI", "USE_BIAS",
      "ENABLE_DROPOUT", "RETURN_SCORES"] 0 ∧
    (∃ scale : ℚ, Binding.ofVars vars "SM_SCALE" = some (.compileTimeReal scale) ∧
      (scale * 2 ^ 27).den = 1 ∧ (scale - 1 / 2 ^ 28) ^ 2 < 1 / 128 ∧ 1 / 128 < (scale + 1 / 2 ^ 28) ^ 2) ∧
    (memSpec ℝ).groupSize = ⟨4 * 64, 1, 1⟩

/-- The specification of each target has the interface of its descriptor, the bindings and the
divisibility of `kernel.ttir`, 4 waves of 64 work-items, and no tensor of a state. -/
def MemSpecExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] (target : Target),
    let contract := targetMemSpec target 𝕜
    Abi.ofDescriptor (descriptor target) 8 32768 = .ok contract.abi ∧
      contract.binding = .ofVars vars ∧
      contract.divisibleBy = (parameters.filter fun parameter =>
        parameter.1 ∉ ["dropout_p", "philox_seed", "philox_offset_base"]).map (fun parameter =>
          (parameter.1, 16)) ∧
      contract.groupSize = ⟨4 * 64, 1, 1⟩ ∧ contract.stateViews = {}

/-- The specification of gfx950 is `memSpec`, which is of `spec` at every size. -/
def SizesExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜],
    targetMemSpec .gfx950 𝕜 = memSpec 𝕜 ∧
      (memSpec 𝕜).spec = fun sizes : Sizes =>
        spec sizes.batch sizes.keyHeads sizes.group sizes.headDim sizes.queries sizes.keys

/-- No entry of the layout lacks an AMDGPU counterpart. -/
def SupportedExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] (sizes : Sizes),
    (memSpec 𝕜).check sizes = .ok ()

open AMDGPU.Shared AMDGPU.Shared.Flash2 in
/-- The output is the values weighted by the softmax of the scores a query may see, and the
log-sum-exp is of the same scores. -/
def ResultExpected : Prop :=
  ∀ (B Hk G D Lq Lk : ℕ) (input) (b : Fin B) (i : Fin Lq) (h : Fin (Hk * G)),
    let output := (spec (𝕜 := ℝ) B Hk G D Lq Lk).f_math () input
    let problem := input.problem b
    (∀ d, output.o b i h d =
      ∑ j, attentionWeight (Sees problem i) (score problem h i) j * input.v b j (kvHead h) d) ∧
    output.softmax_lse b h i = attentionLogSum (Sees problem i) (score problem h i)

def PreExpected : Prop :=
  ∀ (B Hk G D Lq Lk : ℕ) (input),
    (spec (𝕜 := ℝ) B Hk G D Lq Lk).Pre () input ↔
      (∀ b i h d, |input.q b i h d| ≤ 6) ∧ (∀ b j g d, |input.k b j g d| ≤ 6) ∧
      (∀ b j g d, |input.v b j g d| ≤ 6) ∧ ∀ _ : Fin B, Lk ≤ 2 ^ 17

open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template (flash_fwd_kernel_spec) in
open AMDGPU.Shared.Flash2 in
/-- The inputs of the PTX kernel are those of this one whose scale, softcap and slopes are in range. -/
def DomainExpected : Prop :=
  ∀ (B Hk G D Lq Lk : ℕ) (input : Inputs ℝ B Hk G D Lq Lk),
    (flash_fwd_kernel_spec (𝕜 := ℝ) B Hk G D (fun _ => Lq) fun _ => Lk).Pre () input ↔
      (spec B Hk G D Lq Lk).Pre () input ∧
        SettingsInRange input.scale_softmax input.softcap input.alibi_slopes

open AMDGPU.Shared

/-- The host launches one workgroup for each query head, tile of queries and batch, on a build
without masks and options, with storages below 2 GiB at 48-bit addresses. -/
def LaunchExpected : Prop :=
  ∀ (B Hk G D Lq Lk : ℕ),
    ∃ layout, (spec (𝕜 := ℝ) B Hk G D Lq Lk).Layout = some layout ∧ layout.inputs.length = 20 ∧
      ∀ (env : SourceEnv) (input), Launches layout env () input ↔
        Flag (env.value "USE_ALIBI") input.alibi_slopes.isSome ∧
        env.value "WINDOW_SIZE_LEFT" = input.window_size_left ∧
        env.value "WINDOW_SIZE_RIGHT" = input.window_size_right ∧
        env.value "HQ" = (Hk * G : ℕ) ∧ env.value "HK" = Hk ∧
        env.value "ACTUAL_BLOCK_DMODEL_QK" = D ∧ env.value "ACTUAL_BLOCK_DMODEL_V" = D ∧
        env.value "MAX_SEQLENS_Q" = Lq ∧ env.value "MAX_SEQLENS_K" = Lk ∧
        GridIs env (env.value "HQ") (tileCount (env.value "MAX_SEQLENS_Q") (env.value "BLOCK_M")) B ∧
        Unused env ["IS_CAUSAL", "USE_SLIDING_WINDOW", "IS_VARLEN", "IS_FP8", "USE_BIAS",
          "ENABLE_DROPOUT", "RETURN_SCORES"] ∧
        (0 < env.value "MAX_SEQLENS_K" ∧ 0 < env.value "HK") ∧
        (∀ stride ∈ ["qz", "qh", "qm", "kz", "kh", "kn", "vz", "vh", "vk", "oz", "oh", "om", "lse_z",
          "lse_h"], 0 ≤ env.value ("stride_" ++ stride)) ∧
        (SmallStorage (rowPlace env "qz" "qh" "qm" (B - 1) (env.value "HQ" - 1) (Lq - 1) + D) 2 ∧
          SmallStorage (rowPlace env "kz" "kh" "kn" (B - 1) (env.value "HK" - 1) (Lk - 1) + D) 2 ∧
          SmallStorage (rowPlace env "vz" "vh" "vk" (B - 1) (env.value "HK" - 1) (Lk - 1) + D) 2 ∧
          SmallStorage (rowPlace env "oz" "oh" "om" (B - 1) (env.value "HQ" - 1) (Lq - 1) + D) 2 ∧
          SmallStorage ((B - 1) * env.value "stride_lse_z" +
            (env.value "HQ" - 1) * env.value "stride_lse_h" + Lq) 4) ∧
        ∀ pointer ∈ ["Q", "K", "V", "LSE", "Out"], env.value pointer < 2 ^ 48

/-- A launch of the captured build exists, on inputs in range and with the divisibility it needs. -/
def LaunchExists : Prop :=
  ∃ layout env input, (spec (𝕜 := ℝ) 1 2 1 128 128 128).Layout = some layout ∧
    Launches layout env () input ∧ (spec (𝕜 := ℝ) 1 2 1 128 128 128).Pre () input ∧
    (vars.all fun entry => match entry.2 with
      | .compileTime k => env.value entry.1 == k
      | _ => true) = true ∧
    ∀ entry ∈ divisibleBy, (entry.2 : ℤ) ∣ env.value entry.1

/-- Some launch meets every precondition of `memSpec`, its memory and placement included. -/
def SatisfiableExpected : Prop := ∃ L before, (memSpec ℝ).pre ℝ L before

/-- The private segment changes neither what a launch assumes nor what the kernel may touch and must
leave. Each target's specification has a launch too. -/
def TargetSatisfiableExpected : Prop :=
  ∀ target, (∀ L before, ((targetMemSpec target ℝ).pre ℝ L before ↔ (memSpec ℝ).pre ℝ L before) ∧
      (targetMemSpec target ℝ).access ℝ L before = (memSpec ℝ).access ℝ L before ∧
      ∀ after : Memory,
        ((targetMemSpec target ℝ).post ℝ L before after ↔ (memSpec ℝ).post ℝ L before after) ∧
        ((targetMemSpec target ℝ).frame ℝ L before after ↔ (memSpec ℝ).frame ℝ L before after)) ∧
    ∃ L before, (targetMemSpec target ℝ).pre ℝ L before

/-- No tensor's padding but its own may be touched. -/
def BuffersExpected : Prop :=
  ∀ B Hk G D Lq Lk : ℕ, BuffersNamed (spec (𝕜 := ℝ) B Hk G D Lq Lk)

/-- The shapes of the inputs of the layout in order, its scalars, its conditions and the grid and block
sizes included. -/
def layoutInputs (B Hk G D Lq Lk : ℕ) : List Spec.Shape :=
  [dims [B, Lq, Hk * G, D], dims [B, Lk, Hk, D], dims [B, Lk, Hk, D]] ++ scalars 11 ++
  [dims [3]] ++ scalars 5

/-- The shapes of its outputs. -/
def layoutOutputs (B Hk G D Lq : ℕ) : List Spec.Shape :=
  [dims [B, Lq, Hk * G, D], dims [B, Hk * G, Lq]]

open AMDGPU.Shared.Flash2 in
/-- Where the kernel reads and writes, and to which tolerance: the PTX kernel's for bf16. -/
abbrev KernelLayout (B Hk G D Lq Lk : ℕ)
    (layout : Shared.LayoutOf (spec (𝕜 := ℝ) B Hk G D Lq Lk)) : Prop :=
  let spec := spec (𝕜 := ℝ) B Hk G D Lq Lk
  Shaped layout (layoutInputs B Hk G D Lq Lk) (layoutOutputs B Hk G D Lq) ∧
    ∀ (env : SourceEnv) (input),
      let outcome : Outcome _ _ _ := ⟨(), input, (), spec.f_math () input⟩
      Passes layout () input "SM_SCALE" input.scale_softmax ∧
      Derives layout env () input [] input.softcap 0 ∧
      (∀ (b : Fin B) (i : Fin Lq) (h : Fin (Hk * G)) (d : Fin D),
        Reads layout env () input [b, i, h, d] (input.q b i h d) (env.value "Q")
          (rowPlace env "qz" "qh" "qm" b h i + d * env.value "stride_qk")) ∧
      (∀ (b : Fin B) (j : Fin Lk) (g : Fin Hk) (d : Fin D),
        Reads layout env () input [b, j, g, d] (input.k b j g d) (env.value "K")
          (rowPlace env "kz" "kh" "kn" b g j + d * env.value "stride_kk")) ∧
      (∀ (b : Fin B) (j : Fin Lk) (g : Fin Hk) (d : Fin D),
        Reads layout env () input [b, j, g, d] (input.v b j g d) (env.value "V")
          (rowPlace env "vz" "vh" "vk" b g j + d * env.value "stride_vn")) ∧
      (∀ (b : Fin B) (i : Fin Lq) (h : Fin (Hk * G)) (d : Fin D),
        Writes layout env outcome [b, i, h, d] (outcome.output.o b i h d) (env.value "Out")
          (rowPlace env "oz" "oh" "om" b h i + d * env.value "stride_on")
          { tolerance := some (.scaled (5 / 100) (1 / 100000)) }
          (some (outputMagnitude (input.problem b) (Sees (input.problem b) i) h i d))) ∧
      (∀ (b : Fin B) (i : Fin Lq) (h : Fin (Hk * G)),
        Writes layout env outcome [b, h, i] (outcome.output.softmax_lse b h i) (env.value "LSE")
          (rowPlace env "lse_z" "lse_h" "lse_m" b h i) { tolerance := some logSumTolerance })

open AMDGPU.Shared.Flash2 in
def LayoutExpected : Prop :=
  ∀ (B Hk G D Lq Lk : ℕ),
    let spec := spec (𝕜 := ℝ) B Hk G D Lq Lk
    ∃ layout, spec.Layout = some layout ∧ KernelLayout B Hk G D Lq Lk layout

end AMDGPU.AITER.AttnFwd

end
