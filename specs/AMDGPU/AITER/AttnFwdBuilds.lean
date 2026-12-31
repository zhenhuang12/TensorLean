import AMDGPU.AITER.AttnFwd

/-!
# The builds of `attn_fwd`

AITER passes the numbers of heads, queries and keys, the head size and the scale to `attn_fwd` as
`tl.constexpr`, so each combination is a kernel object of its own. A `Build` names these constants. The
mathematics, the layout and the tolerances are `AttnFwd.spec`, and only the values that the build fixes
differ. The builds here are dense, without a mask, a window or an option, and have tiles of 128 queries.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwd

open Spec AMDGPU.Lowering

structure Build where
  /-- `HQ` -/
  heads : ℕ
  /-- `HK` -/
  keyHeads : ℕ
  /-- `ACTUAL_BLOCK_DMODEL_QK`, `ACTUAL_BLOCK_DMODEL_V` -/
  headDim : ℕ
  /-- `MAX_SEQLENS_Q` -/
  queries : ℕ
  /-- `MAX_SEQLENS_K` -/
  keys : ℕ
  /-- `SM_SCALE` as the fp32 constant of the TTIR -/
  scale : ℚ
  /-- Whether `kernel.ttir` marks `stride_lse_z` and `stride_lse_h` with `tt.divisibility = 16` -/
  sumStridesDivide : Bool

namespace Build

/-- The value that the build gives a compile-time argument. -/
def fixed (build : Build) (name : String) : Option SrcVar :=
  [("HQ", .compileTime build.heads), ("HK", .compileTime build.keyHeads),
    ("ACTUAL_BLOCK_DMODEL_QK", .compileTime build.headDim),
    ("ACTUAL_BLOCK_DMODEL_V", .compileTime build.headDim), ("MAX_SEQLENS_Q", .compileTime build.queries),
    ("MAX_SEQLENS_K", .compileTime build.keys), ("SM_SCALE", .compileTimeReal build.scale)].lookup name

/-- The bindings of `AttnFwd.vars` with the constants of the build. -/
def vars (build : Build) : List (String × SrcVar) :=
  AttnFwd.vars.map fun entry => (entry.1, (build.fixed entry.1).getD entry.2)

def divisibleBy (build : Build) : List (String × ℕ) :=
  AttnFwd.divisibleBy.filter fun entry =>
    build.sumStridesDivide || (entry.1 != "stride_lse_z" && entry.1 != "stride_lse_h")

/-- The kernel object at every batch size, in workgroups of 4 full waves. -/
def memSpec (build : Build) (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] : MemSpec where
  Sizes := Sizes
  State _ := Unit
  In sizes := Inputs 𝕜 sizes.batch sizes.keyHeads sizes.group sizes.headDim sizes.queries sizes.keys
  Out sizes := Outputs 𝕜 sizes.batch (sizes.keyHeads * sizes.group) sizes.headDim sizes.queries
  spec sizes := spec sizes.batch sizes.keyHeads sizes.group sizes.headDim sizes.queries sizes.keys
  binding := .ofVars build.vars
  abi
  groupSize := ⟨256, 1, 1⟩
  divisibleBy := build.divisibleBy

/-- `89051081…` of gfx950 and `6a31b9f9…` of gfx942. -/
def square : Build := ⟨2, 2, 128, 128, 128, 11863283 / 134217728, true⟩

/-- `5cb9d681…` of gfx950 and `74faf337…` of gfx942: 201 queries in 2 tiles and 330 keys in 6 blocks of 64,
of which the last has 10. -/
def tiled : Build := ⟨2, 2, 128, 201, 330, 11863283 / 134217728, false⟩

/-- `8bc8dd85…` of gfx950 and `09bbc1c2…` of gfx942: `tiled` with one head of keys and values for both heads of
queries. -/
def sharedHeads : Build := { tiled with keyHeads := 1 }

/-- The words of `attn_fwd.kd` in `5cb9d681…` and in `8bc8dd85…`. -/
def tiledDescriptor : List ℕ :=
  [0x0, 0x0, 0xa8, 0x0, 0x10c0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x36, 0xaf031b, 0x3a0, 0xe0008, 0x0]

/-! ### Expected statements -/

/-- The first build is the one that `AttnFwd.memSpec` describes. -/
def SquareExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜], square.memSpec 𝕜 = AttnFwd.memSpec 𝕜

/-- Every constant of a build is bound to it, and the other bindings are those of `AttnFwd.vars`. -/
def BoundExpected : Prop :=
  ∀ build : Build,
    Fixed build.vars ["HQ"] build.heads ∧ Fixed build.vars ["HK"] build.keyHeads ∧
    Fixed build.vars ["ACTUAL_BLOCK_DMODEL_QK", "ACTUAL_BLOCK_DMODEL_V"] build.headDim ∧
    Fixed build.vars ["MAX_SEQLENS_Q"] build.queries ∧ Fixed build.vars ["MAX_SEQLENS_K"] build.keys ∧
    Binding.ofVars build.vars "SM_SCALE" = some (.compileTimeReal build.scale) ∧
    ∀ name ∈ (AttnFwd.vars.map Prod.fst).filter (build.fixed · = none),
      Binding.ofVars build.vars name = Binding.ofVars AttnFwd.vars name

/-- The descriptor asks for the launch state of the contract. -/
def TiledDescriptorExpected : Prop :=
  Abi.ofDescriptor tiledDescriptor 8 32768 = .ok (tiled.memSpec ℝ).abi

def SharedDescriptorExpected : Prop :=
  Abi.ofDescriptor tiledDescriptor 8 32768 = .ok (sharedHeads.memSpec ℝ).abi

/-- No entry of the layout lacks an AMDGPU counterpart. -/
def SupportedExpected : Prop :=
  ∀ (build : Build) (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] (sizes : Sizes),
    (build.memSpec 𝕜).check sizes = .ok ()

end Build

end AMDGPU.AITER.AttnFwd

end
