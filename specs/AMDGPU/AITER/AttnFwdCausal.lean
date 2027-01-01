import AMDGPU.AITER.AttnFwdBuilds
import AMDGPU.AITER.AttnFwdSplit

/-!
# `attn_fwd` with a causal mask

AITER compiles a causal `attn_fwd` with `IS_CAUSAL = True`, `USE_SLIDING_WINDOW = False` and no window
(`fwd_prefill.py`, `:1783` to `:1808`). A query then sees the keys up to its own row plus `diag`, the number of keys
less the number of queries (`calculate_window_bounds`, `:498`). FlashAttention-2 writes the same mask as a window
with the right end 0. The mathematics is `flash_fwd_kernel_spec`'s, the log-sum-exp of `+∞` for a query without a
visible key included. The input ranges, the tolerances and the places of the tensors are those of `AttnFwd.spec`.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwd.Causal

open Spec Spec.Numerics AMDGPU.Lowering
open CUDA.flash_attention_2.src.csrc.flash_attn.src
open flash_fwd_launch_template (flash_fwd_kernel_spec)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

structure Outputs (𝕜 : Type) (B H D Lq : ℕ) where
  o : Tensor 𝕜 [B, Lq, H, D]
  /-- `+∞` for a query that sees no key -/
  softmax_lse : Tensor (WithTop 𝕜) [B, H, Lq]

section
variable (B Hk G D Lq Lk : ℕ)

-- the layout's entries elaborate past the default limit
set_option maxHeartbeats 1600000 in
def spec : KernelSpec (Inputs 𝕜 B Hk G D Lq Lk) (Outputs 𝕜 B (Hk * G) D Lq) where
  Pre := (AttnFwd.spec B Hk G D Lq Lk).Pre
  f_math _ input :=
    let out := (flash_fwd_kernel_spec B Hk G D (fun _ => Lq) fun _ => Lk).f_math () input
    { o := out.o, softmax_lse := out.softmax_lse }
  Layout := with (Q, K, V, LSE, Out, stride_qz, stride_qh, stride_qm, stride_qk, stride_kz, stride_kh,
                  stride_kn, stride_kk, stride_vz, stride_vh, stride_vk, stride_vn, stride_oz, stride_oh,
                  stride_om, stride_on, stride_lse_z, stride_lse_h, stride_lse_m, HQ, HK,
                  ACTUAL_BLOCK_DMODEL_QK, ACTUAL_BLOCK_DMODEL_V, MAX_SEQLENS_Q, MAX_SEQLENS_K, SM_SCALE,
                  WINDOW_SIZE_LEFT, WINDOW_SIZE_RIGHT, IS_CAUSAL, USE_SLIDING_WINDOW, IS_VARLEN, IS_FP8,
                  USE_ALIBI, USE_BIAS, ENABLE_DROPOUT, RETURN_SCORES, BLOCK_M)
    { inputs := [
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
        { tensor := input.softcap
          var    := 0 },
        { tensor := input.alibi_slopes.isSome
          var    := USE_ALIBI },
        { tensor := input.window_size_left
          var    := WINDOW_SIZE_LEFT },
        { tensor := input.window_size_right
          var    := (if IS_CAUSAL then 0 else WINDOW_SIZE_RIGHT) },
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
        { holds := IS_CAUSAL = 1 ∧ USE_SLIDING_WINDOW = 0 ∧ IS_VARLEN = 0 ∧ IS_FP8 = 0 ∧ USE_BIAS = 0
                   ∧ ENABLE_DROPOUT = 0 ∧ RETURN_SCORES = 0 },
        { holds := 0 < MAX_SEQLENS_K ∧ 0 < HK },
        { holds := 0 ≤ stride_qz ∧ 0 ≤ stride_qh ∧ 0 ≤ stride_qm ∧ 0 ≤ stride_kz ∧ 0 ≤ stride_kh
                   ∧ 0 ≤ stride_kn ∧ 0 ≤ stride_vz ∧ 0 ≤ stride_vh ∧ 0 ≤ stride_vk ∧ 0 ≤ stride_oz
                   ∧ 0 ≤ stride_oh ∧ 0 ≤ stride_om ∧ 0 ≤ stride_lse_z ∧ 0 ≤ stride_lse_h },
        { holds := ((B - 1) * stride_qz + (HQ - 1) * stride_qh + (Lq - 1) * stride_qm + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_kz + (HK - 1) * stride_kh + (Lk - 1) * stride_kn + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_vz + (HK - 1) * stride_vh + (Lk - 1) * stride_vk + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_oz + (HQ - 1) * stride_oh + (Lq - 1) * stride_om + D) * 2 < 2 ^ (31 : Layout.Expr)
                   ∧ ((B - 1) * stride_lse_z + (HQ - 1) * stride_lse_h + Lq) * 4 < 2 ^ (31 : Layout.Expr) },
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

/-- The bindings of a build, with the mask. -/
def vars (build : Build) : List (String × SrcVar) :=
  build.vars.map fun entry => if entry.1 = "IS_CAUSAL" then (entry.1, .compileTime 1) else entry

/-- The kernel object at every batch size, in workgroups of 4 full waves with `privateBytes` of private segment for
each work-item. -/
def memSpec (build : Build) (privateBytes : ℕ) (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] : MemSpec where
  Sizes := Sizes
  State _ := Unit
  In sizes := Inputs 𝕜 sizes.batch sizes.keyHeads sizes.group sizes.headDim sizes.queries sizes.keys
  Out sizes := Outputs 𝕜 sizes.batch (sizes.keyHeads * sizes.group) sizes.headDim sizes.queries
  spec sizes := spec sizes.batch sizes.keyHeads sizes.group sizes.headDim sizes.queries sizes.keys
  binding := .ofVars (vars build)
  abi := { abi with privateBytes }
  groupSize := ⟨256, 1, 1⟩
  divisibleBy := build.divisibleBy

/-- `30535f6b…` of gfx950 and `69a85111…` of gfx942: 330 queries in 3 tiles and 201 keys, so the first 129 queries
see no key. -/
def maskedRows : Build := ⟨2, 2, 128, 330, 201, 11863283 / 134217728, false⟩

/-- The words of `attn_fwd.kd` in `30535f6b…` of gfx950, with 68 bytes of private segment for each work-item, and in
`69a85111…` of gfx942, with 296. -/
def maskedRowsDescriptor : Target → List ℕ
  | .gfx950 =>
    [0x0, 0x44, 0xa8, 0x0, 0x10c0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3f, 0xaf035f, 0x3a1, 0xe0008, 0x0]
  | .gfx942 =>
    [0x0, 0x128, 0xa8, 0x0, 0x10c0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3f, 0xaf031f, 0x3a1, 0xe0008, 0x0]

/-- `6f1baa86…` of gfx950 and `77bda050…` of gfx942: 201 queries in 2 tiles and 330 keys. -/
def tiled : Build := Build.tiled

/-- The words of `attn_fwd.kd` in `6f1baa86…` of gfx950, with 36 bytes of private segment for each work-item, and in
`77bda050…` of gfx942, with 284. -/
def tiledDescriptor : Target → List ℕ
  | .gfx950 =>
    [0x0, 0x24, 0xa8, 0x0, 0x10c0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3f, 0xaf035f, 0x3a1, 0xe0008, 0x0]
  | .gfx942 =>
    [0x0, 0x11c, 0xa8, 0x0, 0x10c0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3f, 0xaf031f, 0x3a1, 0xe0008, 0x0]

/-! ### Expected statements -/

/-- Only the mask differs from the bindings of `Build.vars`. -/
def BoundExpected : Prop :=
  ∀ build : Build, Binding.ofVars (vars build) "IS_CAUSAL" = some (.compileTime 1) ∧
    ∀ name, name ≠ "IS_CAUSAL" → Binding.ofVars (vars build) name = Binding.ofVars build.vars name

/-- The descriptors ask for the launch state of the contract. -/
def DescriptorExpected : Prop :=
  Abi.ofDescriptor (maskedRowsDescriptor .gfx950) 8 32768 = .ok (memSpec maskedRows 68 ℝ).abi ∧
    Abi.ofDescriptor (maskedRowsDescriptor .gfx942) 8 32768 = .ok (memSpec maskedRows 296 ℝ).abi

def TiledDescriptorExpected : Prop :=
  Abi.ofDescriptor (tiledDescriptor .gfx950) 8 32768 = .ok (memSpec tiled 36 ℝ).abi ∧
    Abi.ofDescriptor (tiledDescriptor .gfx942) 8 32768 = .ok (memSpec tiled 284 ℝ).abi

/-- No entry of the layout lacks an AMDGPU counterpart. -/
def SupportedExpected : Prop :=
  ∀ (build : Build) (privateBytes : ℕ) (sizes : Sizes), (memSpec build privateBytes ℝ).check sizes = .ok ()

/-- The mathematics, the input ranges and the tolerances are those of the PTX kernel, whose inputs are in range if
also the scale, the softcap and the slopes are. -/
def DomainExpected : Prop :=
  ∀ (B Hk G D Lq Lk : ℕ) (input : Inputs ℝ B Hk G D Lq Lk),
    let ptx := flash_fwd_kernel_spec (𝕜 := ℝ) B Hk G D (fun _ => Lq) fun _ => Lk
    (ptx.Pre () input ↔ (spec B Hk G D Lq Lk).Pre () input ∧
      AMDGPU.Shared.Flash2.SettingsInRange input.scale_softmax input.softcap input.alibi_slopes) ∧
    ((spec B Hk G D Lq Lk).f_math () input).o = (ptx.f_math () input).o ∧
    ((spec B Hk G D Lq Lk).f_math () input).softmax_lse = (ptx.f_math () input).softmax_lse

/-- What a launch says of the window: the left end is open and the right end is the query's own row. -/
def MaskExpected : Prop :=
  ∀ (build : Build) (privateBytes : ℕ) (L : Dispatch) (before : Memory) (sizes state input),
    (memSpec build privateBytes ℝ).Holds ℝ L before sizes state input →
      input.window_size_left = -1 ∧ input.window_size_right = 0 ∧
      ∀ (b : Fin sizes.batch) (i : Fin sizes.queries) (j : Fin sizes.keys),
        AMDGPU.Shared.Flash2.Sees (input.problem b) i j ↔ (j : ℤ) ≤ i + (sizes.keys - sizes.queries)

/-- A launch of a causal build is a launch of the dense one with the same arguments: the tensors, their places and the
bytes that may be accessed are the same. -/
def DenseExpected : Prop :=
  ∀ (build : Build) (privateBytes : ℕ) (L : Dispatch) (before : Memory),
    ((memSpec build privateBytes ℝ).pre ℝ L before ↔ (build.memSpec ℝ).pre ℝ L before) ∧
    (memSpec build privateBytes ℝ).access ℝ L before = (build.memSpec ℝ).access ℝ L before ∧
    ∀ after, (memSpec build privateBytes ℝ).frame ℝ L before after ↔ (build.memSpec ℝ).frame ℝ L before after

/-- `program` ends every launch of the build with a wrong log-sum-exp. In each batch and head the first `zeros`
queries see no key, so the specification asks for `+∞`, and the memory that the dispatch leaves holds the bits of `0.0` there. -/
def StoresZero (build : Build) (privateBytes zeros : ℕ) (program : Program) (entry : ℕ) : Prop :=
  0 < zeros ∧
  ∀ firmware L before, (memSpec build privateBytes ℝ).pre ℝ L before →
    (∀ sizes state input, (memSpec build privateBytes ℝ).Holds ℝ L before sizes state input →
      Split.Exceeded input ∧ 0 < sizes.batch ∧ 0 < sizes.keyHeads * sizes.group ∧
      ∀ b h (i : Fin sizes.queries), i < zeros →
        (((memSpec build privateBytes ℝ).spec sizes).f_math () input).softmax_lse b h i = ⊤) ∧
    ∀ waves (start : Machine L.Group waves), L.Starts { abi with privateBytes } firmware entry before start →
      (∃ m, Machine.Reachable program start m ∧ m.Finished) ∧
      ∀ m, Machine.Reachable program start m → m.Finished → ∀ memory, m.Leaves memory →
        (∀ sizes state input, (memSpec build privateBytes ℝ).Holds ℝ L before sizes state input →
          ∀ (b : Fin sizes.batch) (h : Fin (sizes.keyHeads * sizes.group)) (i : Fin sizes.queries), i < zeros →
            ∃ address : ℕ, eval (𝕜 := ℝ) (.ofVars (vars build)) L before (.add (.var "LSE") (.add (.add
                (.mul (.lit b) (.var "stride_lse_z")) (.mul (.lit h) (.var "stride_lse_h")))
                (.mul (.lit i) (.var "stride_lse_m")))) = some (.pointer address (.float .fp32)) ∧
              memory.read address = 0) ∧
        ¬(memSpec build privateBytes ℝ).post ℝ L before memory

end AMDGPU.AITER.AttnFwd.Causal

end
