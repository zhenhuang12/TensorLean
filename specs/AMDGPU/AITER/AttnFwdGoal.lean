import AMDGPU.AITER.AttentionGoal
import AMDGPU.AITER.AttnFwdBuilds
import AMDGPU.AITER.AttnFwdServed
import AMDGPU.Semantics.Accuracy
import AMDGPU.Semantics.DevicePremises
import AMDGPU.Shared.AddressServed
import AMDGPU.Shared.LayoutServed

/-!
Expected statements for the five declarations that each `Goal.lean` of FA2's `flash_fwd_kernel` exports, about the
launches that one compiled `attn_fwd` serves.

| PTX declaration | statement |
| --- | --- |
| `DRF.drf_holds` | `DataRaceFree` |
| `DLF.dlf_all_ctas` | `Terminates` |
| `Structural.not_writes_land_issue3162` | `WritesLand` |
| `Concrete.sgrid_frame_and_footprint` | `FrameAndFootprint` |
| `Numerics.write_fits` | `WriteErrorsFit` |

Triton compiles one code object for each number of heads and each length, so a statement is about the launches of one
build. The four goals whose lengths are multiples of the tile (`Is_even_MN`) take the statements of `Even`.
`WritesLand` is the opposite of its PTX declaration, which claims a launch that writes outside the log-sum-exp.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwd.Goal

open AMDGPU.Lowering

/-- The facts about the device that the results take from its documentation and from measurements. -/
structure DeviceFacts (target : Target) : Prop where
  accurate : Approximate (device target)
  aligned : AlignedDot (device target)
  /-- Only the code of gfx950 has transposing LDS loads. -/
  transpose : target = .gfx950 → BlockTranspose (device target)

/-- The offsets and sizes of the arguments in the metadata note. -/
def argumentPlaces : List (ℕ × ℕ) := arguments.map fun argument => (argument.offset, argument.size)

/-- The certified shapes: 2 heads with 128 queries and keys, and 201 queries and 330 keys with 2 heads of keys or 1. -/
def builds : List Build := [.square, .tiled, .sharedHeads]

/-- `property` holds of every launch of the build of the code object, which is one of `builds`. The second word of the
descriptor is the size of the private segment. -/
def EveryLaunch (builds : List Build) (target : Target) (words descriptor : List ℕ) (kernargs : List (ℕ × ℕ))
    (num_warps shared : ℕ)
    (property : MemSpec → Program → (L : Dispatch) → Memory → (waves : ℕ) → Machine L.Group waves → Prop) : Prop :=
  ∃ build ∈ builds,
    let contract := build.privateSpec (descriptor.getD 1 0) ℝ
    AttentionGoal.EveryLaunch contract arguments target words descriptor kernargs num_warps shared (property contract)

section

variable (target : Target) (words descriptor : List ℕ) (kernargs : List (ℕ × ℕ)) (num_warps shared : ℕ)

def DataRaceFree : Prop :=
  EveryLaunch builds target words descriptor kernargs num_warps shared fun contract =>
    AttentionGoal.DataRaceFree contract AttentionGoal.NoRace

def Terminates : Prop :=
  EveryLaunch builds target words descriptor kernargs num_warps shared AttentionGoal.Terminates

def WritesLand : Prop :=
  EveryLaunch builds target words descriptor kernargs num_warps shared AttentionGoal.WritesLand

def FrameAndFootprint : Prop :=
  EveryLaunch builds target words descriptor kernargs num_warps shared AttentionGoal.FrameAndFootprint

/-- The output and the log-sum-exp are within the tolerances of `AttnFwd.spec`. -/
def WriteErrorsFit : Prop :=
  DeviceFacts target →
    EveryLaunch builds target words descriptor kernargs num_warps shared AttentionGoal.ResultsFit

namespace Even

def DataRaceFree : Prop :=
  EveryLaunch [.square] target words descriptor kernargs num_warps shared fun contract =>
    AttentionGoal.DataRaceFree contract AttentionGoal.NoRace

def Terminates : Prop :=
  EveryLaunch [.square] target words descriptor kernargs num_warps shared AttentionGoal.Terminates

def WritesLand : Prop :=
  EveryLaunch [.square] target words descriptor kernargs num_warps shared AttentionGoal.WritesLand

def FrameAndFootprint : Prop :=
  EveryLaunch [.square] target words descriptor kernargs num_warps shared AttentionGoal.FrameAndFootprint

def WriteErrorsFit : Prop :=
  DeviceFacts target →
    EveryLaunch [.square] target words descriptor kernargs num_warps shared AttentionGoal.ResultsFit

end Even

end

end AMDGPU.AITER.AttnFwd.Goal

end
