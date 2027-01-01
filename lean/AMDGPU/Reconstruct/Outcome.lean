import AMDGPU.Reconstruct.Choices
import AMDGPU.Reconstruct.OutcomeSpec
import AMDGPU.Reconstruct.Refute

/-! Certificates whose specification holds for every final memory that is possible. -/

namespace AMDGPU.Machine

theorem meets_expected : MeetsExpected := by
  rintro Group _ waves target program access start shared post joined ⟨bound, spaced, correct⟩
  refine ⟨spaced, finishes_of_bound correct.progress correct.terminates .start,
    fun m reachable => ⟨correct.no_fault m reachable, ?_, ?_, correct.leaves m reachable⟩⟩
  · intro alone g i h j different a ha b hb space byte inside conflict
    exact (correct.races m reachable g i h j different a ha b hb space byte inside conflict).elim
      (fun shared => absurd shared.2.1 (alone byte)) fun ⟨lds, _, same⟩ => ⟨lds, _, same.2⟩
  rintro alone sole ⟨g, i, h, j, different, a, ha, b, hb, space, byte, inside, conflict⟩
  exact (correct.races m reachable g i h j different a ha b hb space byte inside conflict).elim
    (alone byte ·.2.1) fun ⟨_, number, listed, _⟩ => sole g byte number listed

theorem meets_mono_expected : MeetsMonoExpected := by
  rintro Group _ waves target program access start shared shared' post post' joined joined' more words weaker
    ⟨bound, spaced, correct⟩
  exact ⟨bound, spaced, { correct with
    races := fun m reachable g i h j different a ha b hb space byte inside conflict =>
      (correct.races m reachable g i h j different a ha b hb space byte inside conflict).imp
        (fun ⟨global, listed, same⟩ => ⟨global, more byte listed, same⟩)
        fun ⟨lds, number, listed, same⟩ => ⟨lds, number, words g byte number listed, same⟩
    result := fun m reachable finished => weaker _ (correct.result m reachable finished)
    leaves := fun m reachable finished memory left => weaker _ (correct.leaves m reachable finished memory left) }⟩

theorem meets_leaves_expected : MeetsLeavesExpected := by
  rintro Group _ waves target program access start shared post joined ⟨bound, -, correct⟩
  exact correct.leaves

theorem meets_one_expected : MeetsOneExpected := by
  rintro Group _ waves target program access start post ⟨final, bound, certified, holds⟩
  have correct := (Plan.correct_with_expected _ _ _ _ _ _ _).mpr certified.correct
  exact ⟨bound, certified.spaced, { correct with
    result := fun m reachable finished => correct.result m reachable finished ▸ holds
    leaves := fun m reachable finished memory left => correct.leaves m reachable finished memory left ▸ holds }⟩

theorem meets_correct_expected : MeetsCorrectExpected :=
  fun _ _ _ _ _ _ _ _ _ inside checked correct => meets_one_expected _ _ _ _ _ _ _
    (correct_certified_expected _ _ _ _ _ _ _ _ inside checked correct)

theorem meets_choices_expected : MeetsChoicesExpected := by
  intro Group Choice _ _ _ waves plan cells path target program length access start steps post
    inside checked short family holds
  have correct := family.correct (family.limited short)
  exact ⟨_, spaced_expected _ _ _ _ _ _ inside checked, { correct with
    result := fun m reachable finished =>
      (correct.result m reachable finished).elim fun c outcome => holds c _ outcome
    leaves := fun m reachable finished memory left =>
      (correct.leaves m reachable finished memory left).elim fun c outcome => holds c _ outcome }⟩

theorem meets_plans_expected : MeetsPlansExpected := by
  intro Group Choice _ _ _ waves plan cells path target program length access start steps post
    joined inside checked short family alone listed holds
  obtain ⟨bound, spaced, correct⟩ := meets_choices_expected _ _ _ _ _ _ _ _ _ _ _ _ post
    inside checked short family fun c final outcome => by
      have same : final = (plan c).globalEnd := funext fun byte => outcome.1 byte (alone c byte)
      exact same ▸ holds c
  refine ⟨bound, spaced, { correct with
    races := fun m r g i h j different a ha b hb space byte shared conflict => ?_ }⟩
  exact (correct.races m r g i h j different a ha b hb space byte shared conflict).imp
    (fun ⟨_, ⟨c, cell⟩, _⟩ => absurd (alone c byte) cell)
    fun ⟨lds, number, ⟨c, interval, cell, joint, eq⟩, same⟩ =>
      ⟨lds, number, eq ▸ listed c g interval byte cell joint, same⟩

theorem meets_frame_expected : MeetsFrameExpected := by
  rintro Group _ waves target program access start shared post joined launched ⟨bound, spaced, correct⟩
  exact ⟨bound, spaced, { correct with
    result := fun m reachable finished => ⟨correct.result m reachable finished,
      (frame_of_no_fault launched correct.no_fault reachable).1⟩
    leaves := fun m reachable finished memory left => ⟨correct.leaves m reachable finished memory left,
      fun _ => kept_of_no_fault launched correct.no_fault reachable left⟩ }⟩

theorem meets_refutation_expected : MeetsRefutationExpected := by
  intro Group _ waves target program access shared post joined start m schedule run wrong meets
  have reachable := (schedule_expected _ _ _ _ _ _ run).reachable
  obtain ⟨spaced, -, states⟩ := meets_expected _ _ _ _ _ _ _ _ _ meets
  obtain ⟨fine, -, race, result⟩ := states m reachable
  rcases wrong with ⟨g, i, fault⟩ | ⟨racing, alone, sole⟩ | ⟨finished, memory, left, wrong⟩ | ⟨g, i, close⟩
  · exact fine g i fault
  · exact race alone sole racing
  · exact wrong (result finished memory left)
  · have := spaced g i _ m (issuedBy_expected _ _ _ _ _ _ _ _ run)
    rw [close] at this
    cases this

end AMDGPU.Machine

namespace AMDGPU.Plan

theorem mixed_store_expected : MixedStoreExpected := by
  intro Group waves P C access g i interval writes count words
  refine { allowed := ⟨by simp [Pending.reads], ?_, ?_⟩, store := rfl, stores := ?_ }
  · intro entry member; simp [Pending.written, Pending.stores] at member
  · intro entry member
    have member : entry ∈ writes := by simpa [Pending.written, Pending.stores] using member
    exact ⟨(words entry member).1, (words entry member).2.1⟩
  · intro space entry member
    cases space with
    | global => simp [Pending.stores] at member
    | lds =>
      have member : entry ∈ writes := by simpa [Pending.stores] using member
      exact .inr (.inr (.inl ⟨rfl, (words entry member).2.2⟩))

theorem issue_expected : IssueExpected := by
  intro Group waves P C program access g i x instr size queue op active fetch clear effect valid
      counted
  rcases valid with valid | valid
  · cases queue with
    | vm => exact .plan (.vm active fetch clear effect valid)
    | lgkm => exact .plan (.lgkm active fetch clear effect valid)
    | flat =>
      have same : P.issue g x .flat op (x.pc + size) = P.push g x .flat op (x.pc + size) := by
        have writes := Pending.writes_congr op (P.target g x.interval) (P.view g x.interval)
          fun entry member k bound => (valid.reads entry member k bound).2
        simp only [issue, push, writes]
      rw [same]
      have kind : op.reads = [] ∨ ∀ space, op.written space = [] := by
        cases op with
        | store | nstore => exact .inl rfl
        | rmw | lanewise | fill => exact absurd valid.plain (by simp [Pending.isLate])
        | _ => exact .inr fun _ => rfl
      rcases kind with store | load
      · exact .share active fetch clear effect valid.allowed store
          (fun space entry member => .inl (valid.stores space entry member)) valid.plain counted
      · exact .flatLoad (counted rfl) active fetch clear effect valid.allowed load
          (fun entry member k bound => .inl (valid.reads entry member k bound)) valid.plain
  · have same : P.issue g x queue op (x.pc + size) = P.push g x queue op (x.pc + size) := by
      have writes := Pending.writes_congr op (P.view g x.interval) (P.target g x.interval)
        (by simp [valid.store])
      cases queue <;> simp only [issue, push, writes x.regs]
    rw [same]
    exact .share active fetch clear effect valid.allowed valid.store valid.stores valid.plain
      counted


end AMDGPU.Plan
