import AMDGPU.AITER.BwdPreprocessLaunchRange
import AMDGPU.AITER.BwdPreprocessSplit
import AMDGPU.Shared.AddressServed
import AMDGPU.Shared.ExecutionForm
import AMDGPU.Shared.LayoutServed
import AMDGPU.Shared.StorageServed

/-!
Expected statements for the six declarations that each `Goal.lean` of FA2's `flash_bwd_dot_do_o_kernel` with
`Clear_dQaccum = false` exports, about the launches with three storages of at most `2^31 - 1` bytes that one of
the many compiled `_bwd_preprocess` serves. The parameters are what an audit reads from the code object.

| PTX declaration | statement |
| --- | --- |
| `DRF.drf_holds` | `DataRaceFree` |
| `DLF.dlf_all_ctas` | `Terminates` |
| `Structural.not_writes_land_issue3162` | `WritesLand` |
| `Concrete.sgrid_frame_and_footprint` | `FrameAndFootprint` |
| `Functional.final_values` | `FinalValues` |
| `Numerics.write_fits` | `WriteErrorsFit` |

`ServesPlaces` names the variants and configs whose calls the code object serves.
-/

namespace AMDGPU.AITER.BwdPreprocess.SharedGoal

open _root_.AMDGPU.AITER.BwdPreprocess.Select
open _root_.AMDGPU.AITER.BwdPreprocess.Shared (Launch EveryLaunch Serves)

section

variable (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat)) (num_warps shared : Nat)

def DataRaceFree : Prop :=
  EveryLaunch Launch.Within2GB Shared.DataRaceFree target words descriptor kernargs num_warps shared

def Terminates : Prop :=
  EveryLaunch Launch.Within2GB Shared.Terminates target words descriptor kernargs num_warps shared

def WritesLand : Prop :=
  EveryLaunch Launch.Within2GB Shared.WritesLand target words descriptor kernargs num_warps shared

def FrameAndFootprint : Prop :=
  EveryLaunch Launch.Within2GB Shared.FrameAndFootprint target words descriptor kernargs num_warps shared

def FinalValues : Prop :=
  Shared.FinalValues Launch.Within2GB target words descriptor kernargs num_warps shared

def WriteErrorsFit : Prop :=
  EveryLaunch Launch.Within2GB Shared.WriteErrorsFit target words descriptor kernargs num_warps shared

/-- `places` is not empty, and each of its pairs is the position of a variant in `variants` and of a config in
`allConfigs target`. The code object serves the calls that select this variant, under this config. -/
def ServesPlaces (places : List (Nat × Nat)) : Prop :=
  places ≠ [] ∧ ∀ place ∈ places, ∃ variant config, variants[place.1]? = some variant ∧ variant ∈ served ∧
    (allConfigs target)[place.2]? = some config ∧
    Serves Launch.Within2GB variant config target words descriptor kernargs num_warps shared

end

end AMDGPU.AITER.BwdPreprocess.SharedGoal
