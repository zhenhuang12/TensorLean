import AMDGPU.AITER.DqConvertCollision
import AMDGPU.Reconstruct.Refute

/-! A schedule that ends with one address stored by two sequences proves `SequencesCollide`. -/

namespace AMDGPU.AITER.DqConvert

open Lowering (Firmware)
open Lowering.Contract (starts_launchState)
open BwdPreprocess (Grid dispatch Starts)

namespace Collision

section

variable {Group : Type} [DecidableEq Group]

theorem runWave_reachable (stop : Wave → Bool) {program : Program} {origin : Machine Group 4} (g : Group)
    (i : Fin 4) (fuel : Nat) (state : List (Machine.Agent Group 4) × Machine Group 4)
    (before : Machine.Reachable program origin state.2) :
    Machine.Reachable program origin (runWave stop program g i fuel state).2 := by
  induction fuel generalizing state with
  | zero => exact before
  | succ fuel ih =>
    obtain ⟨schedule, m⟩ := state
    unfold runWave
    split
    · exact before
    · split
      · rename_i agent m' found
        obtain ⟨tried, _, acted⟩ := List.exists_of_findSome?_eq_some found
        obtain ⟨_, result, same⟩ := Option.map_eq_some_iff.mp acted
        cases same
        exact ih _ (before.step (Machine.act?_sound result))
      · exact before

theorem runGroup_reachable (stop : Wave → Bool) {program : Program} {origin : Machine Group 4} (g : Group)
    (rounds : Nat) (state : List (Machine.Agent Group 4) × Machine Group 4)
    (before : Machine.Reachable program origin state.2) :
    Machine.Reachable program origin (runGroup stop program g rounds state).2 := by
  induction rounds generalizing state with
  | zero => exact before
  | succ rounds ih =>
    have first := runWave_reachable stop g 0 1000 state before
    unfold runGroup
    dsimp only
    split
    · exact first
    · have rest := runWave_reachable stop g 3 1000 _ (runWave_reachable stop g 2 1000 _
        (runWave_reachable stop g 1 1000 _ first))
      split
      · rename_i m opened
        exact ih _ (rest.step (Machine.act?_sound opened))
      · exact rest

end

/-- The wave has a store to this address of global memory outstanding. -/
def storesAt (w : Wave) (address : Nat) : Bool :=
  w.outstanding.any fun
    | .store .global writes => writes.any (·.1 == address)
    | _ => false

/-- Where tile 1 of head 0 begins, in both sequences. -/
def shared : Nat := 0x50000000000 + 64 * 0x8000

/-- The state after the two workgroups have run to their first stores. -/
def final (program : Program) (firmware : Firmware) (abi : Lowering.Abi) : Machine grid.Group 4 :=
  (runGroup storing program (group 1) 8 (runGroup storing program (group 0) 8 ([], start abi firmware))).2

/-- Wave 0 of either workgroup is about to store to the shared address. -/
def collides (program : Program) (firmware : Firmware) (abi : Lowering.Abi) : Bool :=
  let m := final program firmware abi
  storesAt (m.wave (group 0) 0) shared && storesAt (m.wave (group 1) 0) shared

theorem storesAt_writes {w : Wave} {address : Nat} (stores : storesAt w address = true) :
    ∃ op ∈ w.outstanding, op.WritesAt .global address ∧ op.isAtomic = false := by
  obtain ⟨op, member, writes⟩ := List.any_eq_true.mp stores
  split at writes
  · rename_i list
    obtain ⟨entry, inside, same⟩ := List.any_eq_true.mp writes
    refine ⟨_, member, ⟨entry, inside, ?_, ?_⟩, rfl⟩
    · exact (beq_iff_eq.mp same).le
    · rw [beq_iff_eq.mp same]
      exact Nat.lt_add_of_pos_right (by simp [Pending.size])
  · cases writes

theorem collides_race {program : Program} {firmware : Firmware} {abi : Lowering.Abi}
    (hit : collides program firmware abi = true) : (final program firmware abi).Race := by
  unfold collides at hit
  generalize final program firmware abi = m at hit ⊢
  obtain ⟨one, two⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨a, inA, writesA, plain⟩ := storesAt_writes one
  obtain ⟨b, inB, writesB, _⟩ := storesAt_writes two
  exact ⟨group 0, 0, group 1, 0, by decide, a, inA, b, inB, .global, shared, nofun, writesA,
    .inr writesB, by simp [plain]⟩

theorem passed : args.Passed kernarg memory := by
  unfold Args.Passed
  decide +kernel

theorem contiguous : Contiguous args 2 131072 128 128 := by
  constructor <;> decide

theorem sequences_collide {target : Target} {words descriptor : List Nat}
    {entries : List (Option (Instr × Nat))} {abi : Lowering.Abi}
    (decoded : Decode.codeInMode target abi.mode words = .ok entries)
    (launch : launchAbi descriptor = .ok abi)
    (legal : (dispatch 4 grid kernarg memory).Legal abi)
    (hit : ∀ firmware, collides (Decode.program entries) firmware abi = true) :
    SequencesCollide target words descriptor := by
  refine ⟨entries, abi, decoded, launch, fun firmware => ?_⟩
  have reached : Machine.Reachable (Decode.program entries) (start abi firmware)
      (final (Decode.program entries) firmware abi) :=
    runGroup_reachable _ _ _ _ (runGroup_reachable _ _ _ _ .start)
  have race := collides_race (hit firmware)
  exact ⟨args, 2, 131072, 128, kernarg, start abi firmware, legal,
    starts_launchState 0 memory _ legal, passed, contiguous, ⟨_, reached, race⟩,
    fun _ _ _ correct => correct.no_race _ reached race⟩

end Collision

end AMDGPU.AITER.DqConvert
