import AMDGPU.AITER.BwdPreprocessSharedGoal

/-!
The statements of `BwdPreprocessSharedGoal` for the variants and configs that a contract names. A statement there
says that some variant and some config have the property. Here every pair of `places` has it, so a code object that
serves two configs needs the property for both. `places` comes from the registered contract.

A place is the position of a variant in `variants` and of a config in `allConfigs target`.

| PTX declaration | statement |
| --- | --- |
| `DRF.drf_holds` | `DataRaceFree` |
| `DLF.dlf_all_ctas` | `Terminates` |
| `Structural.not_writes_land_issue3162` | `WritesLand` |
| `Concrete.sgrid_frame_and_footprint` | `FrameAndFootprint` |
| `Functional.final_values` | `FinalValues` |
| `Numerics.write_fits` | `WriteErrorsFit` |
-/

namespace AMDGPU.AITER.BwdPreprocess.PlacedGoal

open AMDGPU.Lowering (Firmware)
open _root_.AMDGPU.AITER.BwdPreprocess.Select
open _root_.AMDGPU.AITER.BwdPreprocess.Shared (Applies HoldsTree Launch Property Reduces)

/-- `claim` holds of every listed place, and there is one. -/
def AtPlaces (target : Target) (places : List (Nat × Nat)) (claim : Variant → Config → Prop) : Prop :=
  places ≠ [] ∧ ∀ place ∈ places, ∃ variant config, variants[place.1]? = some variant ∧ variant ∈ served ∧
    (allConfigs target)[place.2]? = some config ∧ claim variant config

/-- `property` holds of every launch that selects this variant under this config and has storages of at most
`2^31 - 1` bytes, on either firmware. On each firmware there is such a launch. -/
def EveryLaunch (property : Property) (target : Target) (words descriptor : List Nat)
    (kernargs : List (Nat × Nat)) (num_warps shared : Nat) (variant : Variant) (config : Config) : Prop :=
  config.numWarps = num_warps ∧
  ∃ entries abi, Decode.codeInMode target abi.mode words = .ok entries ∧ launchAbi descriptor shared = .ok abi ∧
    ∀ firmware : Firmware,
      (∃ (l : Launch) (start : Machine (l.grid config.preBlock).Group num_warps),
        Applies Launch.Within2GB variant abi firmware kernargs l start) ∧
      ∀ (l : Launch) (start : Machine (l.grid config.preBlock).Group num_warps),
        Applies Launch.Within2GB variant abi firmware kernargs l start → property
          ⟨target, Decode.program entries, l, l.access abi.kernargBytes shared, _, start⟩

section

variable (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat)) (num_warps shared : Nat)
  (places : List (Nat × Nat))

def DataRaceFree : Prop :=
  AtPlaces target places (EveryLaunch Shared.DataRaceFree target words descriptor kernargs num_warps shared)

def Terminates : Prop :=
  AtPlaces target places (EveryLaunch Shared.Terminates target words descriptor kernargs num_warps shared)

def WritesLand : Prop :=
  AtPlaces target places (EveryLaunch Shared.WritesLand target words descriptor kernargs num_warps shared)

def FrameAndFootprint : Prop :=
  AtPlaces target places (EveryLaunch Shared.FrameAndFootprint target words descriptor kernargs num_warps shared)

/-- At each place the order of the sum depends on the query only. -/
def FinalValues : Prop :=
  AtPlaces target places fun variant config => ∃ trees, (∀ query, Reduces (trees query)) ∧
    EveryLaunch (HoldsTree trees) target words descriptor kernargs num_warps shared variant config

def WriteErrorsFit : Prop :=
  AtPlaces target places (EveryLaunch Shared.WriteErrorsFit target words descriptor kernargs num_warps shared)

end

end AMDGPU.AITER.BwdPreprocess.PlacedGoal
