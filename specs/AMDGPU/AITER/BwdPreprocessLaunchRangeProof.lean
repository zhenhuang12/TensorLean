import AMDGPU.AITER.BwdPreprocessLaunchRange
import AMDGPU.AITER.BwdPreprocessServed
import AMDGPU.Shared.AddressServed

/-!
Where each condition of `Launch.Pre` comes from: the PTX specification, `bwd-preprocess-launch`,
`bwd-preprocess-strides` or `address-space`. Nothing else restricts the launches of a certificate, except the variant
(`bwd-preprocess-objects`) and the storages (`bwd-preprocess-storage`).
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared

open _root_.AMDGPU.AITER.BwdPreprocess.Select

/-- The conditions that the PTX specification and `LaunchFits` have too. -/
structure Launch.PtxConditions (l : Launch) : Prop where
  headDim : 96 < l.call.headDim ∧ l.call.headDim ≤ 128 ∧ l.call.headDim % 8 = 0
  aligned : l.call.out.address % 16 = 0 ∧ l.call.dOut.address % 16 = 0
  outStrides : ∀ s ∈ [l.call.outStrides.batch, l.call.outStrides.head, l.call.outStrides.query], 0 ≤ s ∧ s % 8 = 0
  dOutStrides : ∀ s ∈ [l.call.dOutStrides.batch, l.call.dOutStrides.head, l.call.dOutStrides.query], 0 ≤ s ∧ s % 8 = 0
  gridLimit : l.call.batch < 2 ^ 16 ∧ l.call.heads < 2 ^ 16
  lengths : l.call.longest < 2 ^ 31 ∧ ∀ packed ∈ l.call.packed, packed.1 < 2 ^ 31
  offsets : ∀ packed ∈ l.call.packed, ∀ b < l.call.batch, 0 ≤ l.offset b ∧ l.offset b ≤ l.offset (b + 1) ∧
    l.offset (b + 1) ≤ packed.1 ∧ l.offset (b + 1) - l.offset b ≤ l.call.longest

/-- The buffers that a launch names. -/
def Launch.buffers (l : Launch) : List AMDGPU.Shared.Placement :=
  ([l.call.out, l.call.dOut, l.call.delta] ++ (l.call.packed.map (·.2)).toList).map fun pointer =>
    ⟨pointer.address, pointer.storageBytes⟩

theorem Launch.addresses_iff (l : Launch) : AMDGPU.Shared.EndsBelow48 l.buffers ↔
    ∀ pointer ∈ [l.call.out, l.call.dOut, l.call.delta] ++ (l.call.packed.map (·.2)).toList,
      pointer.address + pointer.storageBytes ≤ 2 ^ 48 := by
  unfold AMDGPU.Shared.EndsBelow48 Launch.buffers
  rw [List.forall_mem_map]
  refine forall₂_congr fun pointer _ => ?_
  dsimp only
  omega

/-- **Every condition of a certificate is accounted for.** -/
theorem Launch.pre_iff (l : Launch) (kernargs : List (Nat × Nat)) (kernargBytes : Nat) :
    l.Pre kernargs kernargBytes ↔
      l.PtxConditions ∧ l.call.LaunchServed l.kernarg.toNat kernargBytes ∧
        AMDGPU.Shared.EndsBelow48 l.buffers ∧ l.call.arguments.LengthsFit ∧ l.Passed kernargs := by
  rw [Launch.addresses_iff]
  constructor
  · intro pre
    have domain := pre.domain
    exact ⟨⟨domain.headDim, ⟨domain.aligned.1, domain.aligned.2.1⟩, domain.outStrides, domain.dOutStrides,
        domain.gridLimit, domain.lengths, fun packed listed => (pre.offsets packed listed).2⟩,
      ⟨domain.grid, domain.aligned.2.2, pre.kernarg_aligned, fun packed listed => (pre.offsets packed listed).1,
        domain.allocated, domain.outHolds, domain.dOutHolds, domain.offsetsHold, pre.separate⟩,
      pre.addresses, pre.fit, pre.passed⟩
  · rintro ⟨ptx, served, addresses, fit, passed⟩
    exact ⟨⟨⟨ptx.headDim, served.grid, ⟨ptx.aligned.1, ptx.aligned.2, served.deltaAligned⟩, ptx.outStrides,
        ptx.dOutStrides⟩, ptx.gridLimit, ptx.lengths, served.allocated, served.outHolds, served.dOutHolds,
        served.offsetsHold⟩, fit, passed, served.kernargAligned, addresses,
      fun packed listed => ⟨served.offsetsAligned packed listed, ptx.offsets packed listed⟩, served.separate⟩

end AMDGPU.AITER.BwdPreprocess.Shared
