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

/-- `memSpec` for a code object whose code spills to a private segment of `privateBytes` for each work-item. -/
def privateSpec (build : Build) (privateBytes : ℕ) (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] : MemSpec :=
  { build.memSpec 𝕜 with abi := { abi with privateBytes } }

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

/-- The words of `attn_fwd.kd` in the code objects of gfx942, `74faf337…` and `09bbc1c2…` with 36 bytes of private
segment and `6a31b9f9…` with 180. -/
def privateDescriptor (privateBytes : ℕ) : List ℕ :=
  [0x0, privateBytes, 0xa8, 0x0, 0x10c0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3f, 0xaf031f, 0x3a1, 0xe0008, 0x0]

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

/-- The descriptors of gfx942 ask for the launch state of `privateSpec`. -/
def PrivateDescriptorExpected : Prop :=
  (∀ build : Build, Abi.ofDescriptor (privateDescriptor 36) 8 32768 = .ok (build.privateSpec 36 ℝ).abi ∧
    Abi.ofDescriptor (privateDescriptor 180) 8 32768 = .ok (build.privateSpec 180 ℝ).abi) ∧
  privateDescriptor 180 = descriptor .gfx942 ∧
  square.privateSpec 180 ℝ = targetMemSpec .gfx942 ℝ

/-- A private segment changes nothing but the launch state: a wave also finds its scratch base in `FLAT_SCRATCH`. The
launches, the results and the bytes that may be accessed are those of `memSpec`. -/
def PrivateExpected : Prop :=
  ∀ (build : Build) (privateBytes : ℕ) (L : Dispatch) (before : Memory),
    ((build.privateSpec privateBytes ℝ).pre ℝ L before ↔ (build.memSpec ℝ).pre ℝ L before) ∧
    (build.privateSpec privateBytes ℝ).access ℝ L before = (build.memSpec ℝ).access ℝ L before ∧
    (∀ after, ((build.privateSpec privateBytes ℝ).post ℝ L before after ↔ (build.memSpec ℝ).post ℝ L before after) ∧
      ((build.privateSpec privateBytes ℝ).frame ℝ L before after ↔ (build.memSpec ℝ).frame ℝ L before after)) ∧
    ∀ (firmware : Firmware) (entry : ℕ) (memory : Memory) {waves : ℕ} (start : Machine L.Group waves),
      L.Starts { abi with privateBytes } firmware entry memory start → L.Starts abi firmware entry memory start

/-- A program that is right for every launch without a private segment is right with one. -/
def PrivateVerifiedExpected : Prop :=
  ∀ (build : Build) (privateBytes : ℕ) (target : Target) (program : Program) (entry : ℕ),
    (build.memSpec ℝ).Verified ℝ target program entry → (build.privateSpec privateBytes ℝ).Verified ℝ target program entry

/-- No entry of the layout lacks an AMDGPU counterpart. -/
def SupportedExpected : Prop :=
  ∀ (build : Build) (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] (sizes : Sizes),
    (build.memSpec 𝕜).check sizes = .ok ()

end Build

end AMDGPU.AITER.AttnFwd

end
