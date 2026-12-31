import AMDGPU.Semantics.MachineLaunch

/-!
Expected properties of the initial state. They cover `Dim3.size`, `Dim3.pos`, `Launch.cta`,
`Launch.ctaThreads`, `Launch.param` and the identifiers of `Launch.sreg` in
`PtxSem/Semantics/Launch.lean`. Clusters, `elect`, tensor maps, generic shared windows and the
`clusterlaunchcontrol` response have no AMD counterpart.
-/

namespace AMDGPU.Dispatch

/-- Flat indices enumerate each position of an extent once, `x` fastest. -/
def PositionExpected : Prop :=
  ∀ extent : Dim3, (∀ k < extent.size, extent.Inside (extent.position k) ∧
      extent.index (extent.position k) = k) ∧
    ∀ position, extent.Inside position →
      extent.index position < extent.size ∧ extent.position (extent.index position) = position

/-- Every work-item of the workgroup runs in exactly one active lane, and only those do. -/
def WorkItemExpected : Prop :=
  ∀ d : Dispatch, (∀ i lane, d.Active i lane ↔ d.item i lane < d.workgroup.size) ∧
    ∀ k < d.workgroup.size, ∃! place : Fin d.waves × Fin 64,
      d.Active place.1 place.2 ∧ d.item place.1 place.2 = k

/-- `EXEC` holds exactly the active lanes, including those of a partial last wave. -/
def ExecExpected : Prop :=
  ∀ (d : Dispatch), d.Supported → ∀ rest g i (lane : Fin 64),
    (d.regs rest g i).exec[lane] = decide (d.Active i lane)

/-- The identifiers a kernel reads name its workgroup and work-item. -/
def IdentifierExpected : Prop :=
  ∀ (d : Dispatch), d.Supported → ∀ rest g i,
    ((d.regs rest g i).sgpr (d.userCount)).toNat = (d.grid.position g).x ∧
    ((d.regs rest g i).sgpr (d.userCount + 1)).toNat = (d.grid.position g).y ∧
    ((d.regs rest g i).sgpr (d.userCount + 2)).toNat = (d.grid.position g).z ∧
    ∀ lane, d.Active i lane →
      let position := d.workgroup.position (d.item i lane)
      let id := (((d.regs rest g i).vgpr 0)[lane]).toNat
      id % 2 ^ 10 = position.x ∧ (0 < d.itemDims → id / 2 ^ 10 % 2 ^ 10 = position.y) ∧
        (1 < d.itemDims → id / 2 ^ 20 = position.z)

/-- The kernarg pointer and an enabled dispatch ID are exact, and preloaded registers hold the words of the kernarg segment. -/
def KernargExpected : Prop :=
  ∀ (d : Dispatch), d.Supported → ∀ rest g i, (d.regs rest g i).pair 0 = d.kernarg ∧
    (∀ id, d.dispatchId = some id → (d.regs rest g i).pair 2 = id) ∧
    (d.preloads = true → ∀ k < d.preloadWords, (d.regs rest g i).sgpr (d.preloadStart + k) =
      d.memory.read (d.kernarg.toNat + 4 * (d.preloadOffset + k)))

/-- The dispatch starts as a launch of the machine. -/
def StartExpected : Prop :=
  ∀ (d : Dispatch) rest lds, (d.start rest lds).Launched ∧ (d.start rest lds).global = d.memory

end AMDGPU.Dispatch
