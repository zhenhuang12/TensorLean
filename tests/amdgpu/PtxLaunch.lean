import AMDGPU.Lowering.Instr.LaunchRows
import PtxSem.Semantics.ThreadStep

/-! `mov.u64` of a special register: the AMDGPU code exists for the sources that the PTX semantics accepts, and gives its value. -/

open PtxSem.Semantics (Launch Thread CTAShared Reg exec)

namespace AMDGPU.Lowering.Rows

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

def Special.register : Special → PtxSem.Semantics.SReg
  | .tid .x => .tidX | .tid .y => .tidY | .tid .z => .tidZ
  | .ntid .x => .ntidX | .ntid .y => .ntidY | .ntid .z => .ntidZ
  | .ctaid .x => .ctaidX | .ctaid .y => .ctaidY | .ctaid .z => .ctaidZ
  | .nctaid .x => .nctaidX | .nctaid .y => .nctaidY | .nctaid .z => .nctaidZ
  | .laneid => .laneid
  | .clusterRank => .clusterCtarank
  | .clusterCtaid .x => .clusterCtaidX | .clusterCtaid .y => .clusterCtaidY | .clusterCtaid .z => .clusterCtaidZ
  | .clusterSize => .clusterNctarank
  | .clusterNctaid .x => .clusterNctaidX | .clusterNctaid .y => .clusterNctaidY | .clusterNctaid .z => .clusterNctaidZ
  | .clusterid .x => .clusteridX | .clusterid .y => .clusteridY | .clusterid .z => .clusteridZ
  | .nclusterid .x => .nclusteridX | .nclusterid .y => .nclusteridY | .nclusterid .z => .nclusteridZ
  | .gridid => .gridid

/-- Every special register of the PTX semantics is covered. -/
theorem register_surjective (register : PtxSem.Semantics.SReg) : ∃ source : Special, source.register = register := by
  cases register <;>
    first
    | exact ⟨.laneid, rfl⟩ | exact ⟨.clusterRank, rfl⟩ | exact ⟨.clusterSize, rfl⟩ | exact ⟨.gridid, rfl⟩
    | exact ⟨.tid .x, rfl⟩ | exact ⟨.tid .y, rfl⟩ | exact ⟨.tid .z, rfl⟩
    | exact ⟨.ntid .x, rfl⟩ | exact ⟨.ntid .y, rfl⟩ | exact ⟨.ntid .z, rfl⟩
    | exact ⟨.ctaid .x, rfl⟩ | exact ⟨.ctaid .y, rfl⟩ | exact ⟨.ctaid .z, rfl⟩
    | exact ⟨.nctaid .x, rfl⟩ | exact ⟨.nctaid .y, rfl⟩ | exact ⟨.nctaid .z, rfl⟩
    | exact ⟨.clusterCtaid .x, rfl⟩ | exact ⟨.clusterCtaid .y, rfl⟩ | exact ⟨.clusterCtaid .z, rfl⟩
    | exact ⟨.clusterNctaid .x, rfl⟩ | exact ⟨.clusterNctaid .y, rfl⟩ | exact ⟨.clusterNctaid .z, rfl⟩
    | exact ⟨.clusterid .x, rfl⟩ | exact ⟨.clusterid .y, rfl⟩ | exact ⟨.clusterid .z, rfl⟩
    | exact ⟨.nclusterid .x, rfl⟩ | exact ⟨.nclusterid .y, rfl⟩ | exact ⟨.nclusterid .z, rfl⟩

theorem refused_iff (abi : Abi) (at_ : Nat) (source : Special) :
    wideRegisterCode abi at_ source = none ↔ source.register.width ≠ .w64 := by
  rcases source with axis | axis | axis | axis | _ | _ | axis | _ | axis | axis | axis | _ <;>
    first | (cases axis <;> simp [wideRegisterCode, Special.register, PtxSem.Semantics.SReg.width]) |
      simp [wideRegisterCode, Special.register, PtxSem.Semantics.SReg.width]

omit [IsStrictOrderedRing 𝕜] in
theorem exec_wide (L : Launch 𝕜) (tid : Nat) (dst : Reg (.bits .w64)) (register : PtxSem.Semantics.SReg) (th : Thread 𝕜) (sh : CTAShared 𝕜) :
    exec L tid (.movSReg64 dst register) th sh = if register.width = .w64 then
      PtxSem.Semantics.withSome (L.sreg tid register) "a special register the launch does not give" fun value =>
        .next (th.setInt dst value).next sh
      else .wrong "mov.u64 of a 32-bit special register" := rfl

/-- A source has no AMDGPU code exactly when the PTX semantics calls the instruction an error. -/
theorem wide_register_refused (abi : Abi) (at_ : Nat) (L : Launch 𝕜) (tid : Nat) (dst : Reg (.bits .w64)) (source : Special)
    (th : Thread 𝕜) (sh : CTAShared 𝕜) :
    wideRegisterCode abi at_ source = none ↔ ∃ why, exec L tid (.movSReg64 dst source.register) th sh = .wrong why := by
  rw [refused_iff, exec_wide]
  constructor
  · exact fun narrow => ⟨_, ite_eq_right narrow⟩
  · rintro ⟨why, wrong⟩ wide
    have grid : source.register = .gridid := by
      revert wide
      cases source.register <;> simp [PtxSem.Semantics.SReg.width]
    rw [ite_eq_left wide, grid] at wrong
    exact absurd wrong (by simp [Launch.sreg, PtxSem.Semantics.withSome])

/-- For `%gridid` the PTX register gets the number that `GridNumberExpected` gives the lanes, if the ID of the dispatch is the
grid's identifier. -/
theorem wide_register_value (L : Launch 𝕜) (tid : Nat) (dst : Reg (.bits .w64)) (th : Thread 𝕜) (sh : CTAShared 𝕜)
    (id : BitVec 64) (same : id.toNat = L.gridid) :
    exec L tid (.movSReg64 dst Special.gridid.register) th sh = .next (th.set dst (.int id.toNat)).next sh := by
  have small : ((id.toNat : ℤ) % 2 ^ 64) = id.toNat := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast id.isLt)
  rw [exec_wide]
  change PtxSem.Semantics.Outcome.next (th.set dst (.int ((L.gridid : ℤ) % 2 ^ 64))).next sh = _
  rw [← same, small]

end AMDGPU.Lowering.Rows

#print axioms AMDGPU.Lowering.Rows.register_surjective
#print axioms AMDGPU.Lowering.Rows.wide_register_refused
#print axioms AMDGPU.Lowering.Rows.wide_register_value
