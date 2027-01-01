import AMDGPU.Reconstruct.PipelineCheck
import AMDGPU.Reconstruct.PipelineLoop
import AMDGPU.Reconstruct.TwoGroupsSpec

/-! Proofs of the statements in `TwoGroupsSpec`. -/

namespace AMDGPU.Pipeline

open Lowering.Rows Unroll

theorem control_calm (kind : CacheOp) : ∀ entry ∈ control kind, 0 < entry.2 ∧ Calm entry.1 := by
  simp only [control, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨by decide, calm_issue fun _ => ⟨_, fun _ => rfl, .inr ⟨_, _, rfl, nofun⟩⟩⟩, by decide, calm_waits fun _ _ => rfl⟩

theorem control_work_expected : ControlWorkExpected := by
  intro Group _ waves C g kind
  refine ⟨_, serial_of_steps (holds := fun t _ r => (∃ lane : Fin 64, ∀ other : Fin 64, r.exec[other] = decide (other = lane)) ∧
    r.sgpr 0 = BitVec.ofNat 32 t) (by simp [control]) (fun t r one ticket => ⟨one, ticket⟩) (fun t r holds => holds) fun t n entry get => ?_⟩
  have small : n < 2 := (List.getElem?_eq_some_iff.mp get).1
  have silent (space : Space) (byte : Nat) : ¬(Pending.cacheControl kind).WritesAt space byte := fun ⟨_, member, _⟩ => by cases member
  interval_cases n <;> cases get
  · refine .memory (size := 1) rfl fun r holds => ⟨holds, .vm, .cacheControl kind, fun _ => rfl, rfl, fun _ _ _ _ _ => silent _ _,
      fun space byte => ⟨fun writes => (silent _ _ writes).elim, fun ⟨_, member, _⟩ => by cases member⟩, fun m i rest result _ here => ?_⟩
    rw [complete_wave]
    exact here
  · exact .wait rfl fun _ holds => holds

/-- The plan: the arrival is in phase 0, and the other wave waits for it. -/
def listing : Listing := ⟨[[(.arrive 0 1, 0)], [(.parity 0 0, 0)]], [1], [1]⟩

theorem two_groups_expected : TwoGroupsExpected := by
  unfold TwoGroupsExpected
  intro routine
  let site : Fin 2 ≃ Fin 2 × Fin 1 := (Equiv.prodUnique (Fin 2) (Fin 1)).symm
  have fits : oneCounter.Fits := by
    refine ⟨fun o _ => ⟨Nat.one_pos, show 1 < 2 ^ 31 by decide, show 0 < 2 ^ 64 by decide⟩, fun o known o' known' other _ => ?_⟩
    have : o < 1 := known
    have : o' < 1 := known'
    omega
  have reached : Copy.Reached .global 4096 ∧ Copy.Reached .lds 0 := by unfold Copy.Reached; decide
  have sent_good (g : Fin 2) : ∀ c ∈ sent, c.Fits ∧ c.Clear oneCounter g := by
    intro c member
    obtain rfl := List.mem_singleton.1 member
    exact ⟨⟨reached.2, reached.1⟩, fun o _ _ _ => .inl (show 0 + 4 ≤ 4096 by decide)⟩
  have received_good (g : Fin 2) : ∀ c ∈ received, c.Fits ∧ c.Clear oneCounter g := by
    intro c member
    obtain rfl := List.mem_singleton.1 member
    exact ⟨⟨reached.1, reached.2⟩, fun o _ _ same => by cases same⟩
  have joined {g : Fin 2} {first second : Code} {uses uses' both : Uses} (one : ∃ inside, Serial 1 oneCounter g first uses inside)
      (two : ∃ inside, Serial 1 oneCounter g second uses' inside) (same : (fun space byte use => uses space byte use ∨ uses' space byte use) = both) :
      ∃ inside, Serial 1 oneCounter g (first ++ second) both inside := by
    obtain ⟨_, one⟩ := one
    obtain ⟨_, two⟩ := two
    exact same ▸ join_expected _ _ _ _ _ _ _ _ _ _ one two
  have fit (i : Fin 2 × Fin 1) : (routine i).Fit 1 oneCounter i.1 := by
    have single (a : Act) (here : a.counter = 0) (one : ∀ o amount, a = .arrive o amount → amount = 1) : a.Single oneCounter i.1 :=
      ⟨by rw [here]; exact Nat.one_pos, nofun, one⟩
    by_cases first : i.1 = 0
    · simp only [routine, first, ite_true]
      rw [← first]
      exact ⟨joined (copies_expected _ _ _ _ _ (sent_good i.1)) (control_work_expected _ _ _ _ _) (by simp [noUse]),
        single _ rfl fun _ _ same => by cases same; rfl⟩
    · simp only [routine, first, ite_false]
      exact ⟨single _ rfl nofun,
        joined (control_work_expected _ _ _ _ _) (copies_expected _ _ _ _ _ (received_good i.1)) (by simp [noUse])⟩
  have steady {code : Code} (calm : ∀ entry ∈ code, 0 < entry.2 ∧ Calm entry.1) : Steady [] code :=
    ⟨fun entry member => (calm entry member).1, fun n entry get r => calm_steady (by simp) get (calm entry (List.mem_of_getElem? get)).2 r⟩
  have copied (list : List Copy) : ∀ entry ∈ copies list, 0 < entry.2 ∧ Calm entry.1 := fun entry member => by
    obtain ⟨c, -, member⟩ := List.mem_flatMap.1 member
    exact copy_calm c entry member
  have proper (i : Fin 2 × Fin 1) : ((routine i).nest oneCounter).Proper [] [] := by
    by_cases first : i.1 = 0
    · simp only [routine, first, ite_true]
      exact ⟨steady fun entry member => (List.mem_append.1 member).elim (copied _ entry) (control_calm _ entry), act_steady oneCounter _ (by simp)⟩
    · simp only [routine, first, ite_false]
      exact ⟨act_steady oneCounter _ (by simp), steady fun entry member => (List.mem_append.1 member).elim (control_calm _ entry) (copied _ entry)⟩
  obtain ⟨program, pc, laid⟩ := lay_all (fun i => ((routine i).nest oneCounter).code ++ [(.endpgm, 1)]) fun i entry member => by
    rcases List.mem_append.1 member with member | member
    · exact nest_positive (proper i) entry member
    · rw [List.mem_singleton.1 member]; exact Nat.one_pos
  let regs : Regs := ⟨fun index => if index = execReg then 1 else 0, fun _ => Vector.replicate 64 0, false⟩
  have lane : ∀ other : Fin 64, regs.exec[other] = decide (other = 0) := by decide
  let start : Machine (Fin 2) 1 := { global := fun _ => 0, lds := fun _ _ => 0, wave := fun g i => { regs, pc := pc (g, i) } }
  have launched : start.Launched := ⟨fun _ _ => nofun, fun _ _ => rfl, fun _ _ _ _ => id⟩
  have launch : Launches program oneCounter routine [] (fun _ => []) start :=
    ⟨fits, fit, proper, fun _ _ => nofun, laid, fun _ => ⟨rfl, rfl, ⟨0, lane⟩, by simp [start, regs, execReg]⟩, fun _ => by simp [Unroll.Holds],
      fun _ _ => by simp [Counters.word, Counters.memory, oneCounter, start, Memory.read], fun _ _ _ _ _ => Machine.settled_of_stale launched.stale _⟩
  have model : routineModel oneCounter routine site = listing.model := by
    unfold routineModel Listing.model
    congr 1
    · funext i
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals rfl
    · funext o _
      cases o <;> rfl
  have scheduled : (routineModel oneCounter routine site).Scheduled listing.plan := model ▸ (listing_expected listing).1 (by decide)
  have E := Machine.fair_run_expected (Fin 2) 1 program start
  refine ⟨program, start, site, listing.plan, rfl, rfl, launch, launched, scheduled, ⟨0, rfl, ?_⟩, fun byte low high => ⟨?_, ?_⟩, ?_,
    (routine_ends_expected (Fin 2) 1 program oneCounter routine [] (fun _ => []) start (Fin 2) site listing.plan launch scheduled).2.1⟩
  · exact .single (.phase (o := 0) ⟨1, rfl⟩ (.inl ⟨0, rfl⟩) rfl)
  · exact .inl (.inr ⟨_, .head _, .inl ⟨rfl, rfl, low, high⟩⟩)
  · intro h q use used writes
    rcases used with work | ⟨-, a, act, -, near, inside⟩
    · obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
      · match q with
        | 0 => exact ⟨rfl, le_rfl⟩
        | _ + 1 => exact work.elim
      · match q with
        | 0 => exact work.elim
        | _ + 1 =>
          obtain none | ⟨c, member, used⟩ := work
          · exact none.elim
          obtain rfl := List.mem_singleton.1 member
          rcases used with ⟨rfl, -⟩ | ⟨-, other, -⟩
          · exact absurd rfl writes
          · cases other
    · have : byte < 0 + 4 := inside
      omega
  · obtain ⟨run, first, steps, fair⟩ := E
    exact ⟨run, ⟨first, steps⟩, fair⟩

end AMDGPU.Pipeline
