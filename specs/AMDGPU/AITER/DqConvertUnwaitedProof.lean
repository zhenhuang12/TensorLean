import AMDGPU.AITER.DqConvertCollisionProof
import AMDGPU.AITER.DqConvertDomainProof
import AMDGPU.AITER.DqConvertUnwaited

/-! A schedule up to the first use of an unfinished load proves `ReadsUnfinishedLoad`. -/

namespace AMDGPU.AITER.DqConvert.Unwaited

open Lowering (Firmware)
open Lowering.Contract (starts_launchState)
open BwdPreprocess (Grid dispatch)

theorem in_domain : InDomain input where
  headDim := by decide
  splits := by decide
  strides := by decide
  fixed := fun _ _ => rfl
  within := nofun

theorem served (target : Target) : Served target input := by
  refine bounds_suffice target input in_domain (by cases target <;> rfl) ?_
  exact {
    row := by decide
    head := by decide
    batch := fun _ => by decide
    sequence := fun b _ => ⟨by show 64 * 512 < 2 ^ 32; decide, fun _ => by show 64 * 512 < 2 ^ 32; decide⟩
    loadHead := fun _ => by decide
    fixed := fun _ _ => by decide }

theorem describes : args.Describes input := by constructor <;> decide

theorem passed : args.Passed kernarg memory := by
  unfold Args.Passed
  decide +kernel

theorem meets_uses {program : Program} {w : Wave} (hit : meets program w = true) :
    w.UsesUnfinishedLoad program := by
  obtain ⟨running, hit⟩ := Bool.and_eq_true_iff.mp hit
  refine ⟨by simpa using running, ?_⟩
  split at hit
  · rename_i instr size fetch
    exact ⟨instr, size, fetch,
      (Bool.or_eq_true_iff.mp hit).imp List.any_eq_true.mp List.any_eq_true.mp⟩
  · cases hit

theorem uses_faulty {program : Program} {w : Wave} (uses : w.UsesUnfinishedLoad program)
    (access : Access) : w.Faulty program access := by
  obtain ⟨running, instr, size, fetch, hazard⟩ := uses
  refine ⟨running, ?_⟩
  rw [fetch]
  exact .inl hazard

theorem reads_unfinished_load {target : Target} {words descriptor : List Nat}
    {entries : List (Option (Instr × Nat))} {abi : Lowering.Abi}
    (decoded : Decode.codeInMode target abi.mode words = .ok entries)
    (launch : launchAbi descriptor = .ok abi)
    (legal : (dispatch 4 grid kernarg memory).Legal abi)
    (hit : ∀ firmware, meets (Decode.program entries)
      ((final (Decode.program entries) firmware abi).wave group 0) = true) :
    ReadsUnfinishedLoad target words descriptor := by
  refine ⟨entries, abi, decoded, launch, fun firmware => ?_⟩
  have reached : Machine.Reachable (Decode.program entries) (start abi firmware)
      (final (Decode.program entries) firmware abi) := Collision.runGroup_reachable _ _ _ _ .start
  have uses := meets_uses (hit firmware)
  exact ⟨input, args, kernarg, start abi firmware, in_domain, served target, describes, legal,
    starts_launchState 0 memory _ legal, passed, ⟨_, reached, group, 0, uses⟩,
    fun access _ _ correct => correct.no_fault _ reached group 0 (uses_faulty uses access)⟩

end AMDGPU.AITER.DqConvert.Unwaited
