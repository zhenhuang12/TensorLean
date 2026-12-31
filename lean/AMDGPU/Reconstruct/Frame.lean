import AMDGPU.Reconstruct.FrameSpec
import AMDGPU.Reconstruct.Sums

/-! The footprint and frame of a correct launch. -/

namespace AMDGPU

namespace Machine

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {access : Access}

/-- One step from a state without faults keeps outstanding operations allowed. -/
theorem Step.allowed {m m' : Machine Group waves} (step : Step program m m')
    (fine : ∀ g i, ¬(m.wave g i).Faulty program access)
    (old : ∀ g i, ∀ op ∈ (m.wave g i).outstanding, op.Allowed access) :
    ∀ g i, ∀ op ∈ (m'.wave g i).outstanding, op.Allowed access := by
  intro h j op member
  cases step with
  | issue g i issue =>
    by_cases same : (h, j) = (g, i)
    · cases same
      rw [setWave_self] at member
      cases issue with
      | @memory instr size queue new running fetch effect =>
        have split : op ∈ (m.wave h j).outstanding ∨ op = new := by
          cases queue <;>
            simp only [Wave.enqueue, Wave.outstanding, List.mem_append, List.mem_singleton]
              at member ⊢ <;> tauto
        rcases split with before | rfl
        · exact old h j op before
        · by_contra denied
          refine fine h j ⟨running, ?_⟩
          simp only [fetch, effect]
          exact .inr denied
      | _ => exact old h j op member
    · rw [setWave_other _ _ same] at member; exact old h j op member
  | completeVm g i head =>
    by_cases same : (h, j) = (g, i)
    · cases same
      rw [complete_self] at member
      refine old h j op ?_
      simp only [Wave.outstanding, head, List.cons_append, List.mem_cons] at member ⊢
      exact .inr member
    · rw [complete_other _ _ _ _ same] at member; exact old h j op member
  | completeLgkm g i split =>
    by_cases same : (h, j) = (g, i)
    · cases same
      rw [complete_self] at member
      refine old h j op ?_
      simp only [Wave.outstanding, split, List.mem_append, List.mem_cons] at member ⊢
      tauto
    · rw [complete_other _ _ _ _ same] at member; exact old h j op member
  | release g =>
    refine old h j op ?_
    by_cases same : h = g
    · subst same
      rw [openBarrier_self] at member
      split at member <;> exact member
    · rwa [openBarrier_other _ same] at member

theorem footprint_expected : FootprintExpected := by
  intro Group _ waves program access start m final bound launched correct reachable
  induction reachable with
  | start => intro g i op member; rw [launched.idle] at member; simp at member
  | step before step ih => exact step.allowed (correct.no_fault _ before) ih

omit [DecidableEq Group] in
/-- A completed operation changes only the words it writes. -/
theorem Allows.frame {m : Machine Group waves} {g : Group} {op : Pending} {result : Completion}
    (chosen : m.Allows g op result) (allowed : op.Allowed access) (memory : Memory) (byte : Nat) :
    (¬access.writable byte → op.land memory (result.order .global) byte = memory byte) ∧
      (access.ldsBytes ≤ byte → op.land memory (result.order .lds) byte = memory byte) := by
  have apart : ∀ space, (∀ entry ∈ op.written space, ¬(entry.1 ≤ byte ∧ byte < entry.1 + 4)) →
      op.land memory (result.order space) byte = memory byte := by
    intro space outside
    have inside := fun entry (member : entry ∈ result.order space) =>
      outside entry ((chosen.order space).subset member)
    cases op with
    | rmw => exact Memory.updates_apart _ _ _ _ inside
    | _ => exact Memory.writes_apart _ _ _ inside
  constructor
  · refine fun denied => apart _ fun entry member ⟨low, high⟩ => denied ?_
    have := (allowed.2.1 entry member).2 (byte - entry.1) (by omega)
    rwa [Nat.add_sub_cancel' low] at this
  · refine fun past => apart _ fun entry member ⟨low, high⟩ => ?_
    have := (allowed.2.2 entry member).2
    omega

theorem frame_expected : FrameExpected := by
  intro Group _ waves program access start m final bound launched correct reachable
  have keeps : ∀ m, Reachable program start m →
      (∀ byte, ¬access.writable byte → m.global byte = start.global byte) ∧
      ∀ g byte, access.ldsBytes ≤ byte → m.lds g byte = start.lds g byte := by
    intro m reachable
    induction reachable with
    | start => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
    | @step m m' before step ih =>
      have allowed := footprint_expected _ _ _ _ _ _ _ _ launched correct before
      have landed : ∀ {g i op rest result}, op ∈ (m.wave g i).outstanding →
          m.Allows g op result →
          (∀ byte, ¬access.writable byte →
            (m.complete g i op rest result).global byte = start.global byte) ∧
          ∀ h byte, access.ldsBytes ≤ byte →
            (m.complete g i op rest result).lds h byte = start.lds h byte := by
        intro g i op rest result member chosen
        refine ⟨fun byte denied => ?_, fun h byte past => ?_⟩
        · exact ((chosen.frame (allowed g i op member) m.global byte).1 denied).trans
            (ih.1 byte denied)
        · simp only [complete, setWave]
          by_cases same : h = g
          · subst same
            rw [Function.update_self]
            exact ((chosen.frame (allowed h i op member) (m.lds h) byte).2 past).trans
              (ih.2 h byte past)
          · rw [Function.update_of_ne same]; exact ih.2 h byte past
      cases step with
      | issue | release => exact ih
      | completeVm g i head chosen => exact landed (by simp [Wave.outstanding, head]) chosen
      | completeLgkm g i split _ chosen => exact landed (by simp [Wave.outstanding, split]) chosen
  obtain ⟨last, later, done⟩ := correct.finishes .start
  refine ⟨fun byte denied => ⟨(keeps m reachable).1 byte denied, ?_⟩, (keeps m reachable).2⟩
  rw [← correct.result last later done]
  exact (keeps last later).1 byte denied

theorem final_unique_expected : FinalUniqueExpected := by
  intro Group _ waves program access start first second bound bound' one two
  obtain ⟨last, later, done⟩ := one.finishes .start
  exact (one.result last later done).symm.trans (two.result last later done)

end Machine

end AMDGPU
