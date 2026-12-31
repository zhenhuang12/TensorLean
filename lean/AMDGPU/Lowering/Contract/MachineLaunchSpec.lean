import AMDGPU.Lowering.Launch
import AMDGPU.Semantics.MachineLaunch

/-!
`AMDGPU.Dispatch.start` of `Semantics/MachineLaunch` builds a launch state from given values. It is
one of the states `Dispatch.Starts` describes, so it defines no launch of its own.
-/

namespace AMDGPU.Lowering.Contract

/-- The dispatch in the terms of the shared definition. -/
def sharedDispatch (d : AMDGPU.Dispatch) : Dispatch where
  groups := ⟨d.grid.x, d.grid.y, d.grid.z⟩
  groupSize := ⟨d.workgroup.x, d.workgroup.y, d.workgroup.z⟩
  kernargBase := d.kernarg.toNat
  kernarg offset := d.memory (d.kernarg.toNat + offset)
  dispatchId := d.dispatchId.getD 0

/-- The kernarg pointer, the dispatch ID if enabled, the preloaded words and all three workgroup ids.
`AMDGPU.Dispatch` says nothing about the mode, which the caller has to give. -/
def sharedAbi (d : AMDGPU.Dispatch) (mode : Decode.Mode) : Abi where
  userSgprCount := d.userCount
  dispatchId := d.dispatchId.isSome
  preloadLength := d.preloadWords
  preloadOffset := d.preloadOffset
  workItemId := ⟨min d.itemDims 2, by omega⟩
  kernargBytes := 4 * (d.preloadOffset + d.preloadWords)
  kernargAlign := 4
  mode

/-- The workgroup with flat index `g` is the one at its position, and each of its waves starts as
the shared definition says. Memory is the launch's and no cache holds an earlier value. -/
def MachineStartShared : Prop :=
  ∀ (d : AMDGPU.Dispatch), d.Supported → ∀ rest lds mode,
    (d.start rest lds).global = d.memory ∧
    (∀ cache g byte value, ¬(d.start rest lds).stale cache g byte value) ∧
    d.waves = (sharedDispatch d).waves ∧
    ∀ (g : d.Group) (i : Fin d.waves), ∃ group : (sharedDispatch d).Group,
      group.1.val = (d.grid.position g).x ∧ group.2.1.val = (d.grid.position g).y ∧
      group.2.2.val = (d.grid.position g).z ∧
      (sharedDispatch d).WaveStarts (sharedAbi d mode) (if d.preloads then .preloading else .plain) 0 group i
        ((d.start rest lds).wave g i)

end AMDGPU.Lowering.Contract
