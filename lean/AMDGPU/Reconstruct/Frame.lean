import AMDGPU.Reconstruct.FrameSpec
import AMDGPU.Reconstruct.Loads
import AMDGPU.Reconstruct.Sums

/-! The footprint and frame of a correct launch. -/

namespace AMDGPU

/-- An operation leaves the bytes it does not write. -/
theorem Pending.land_apart {op : Pending} {space : Space} {order : List (Nat × Word)}
    {views : Nat → Fin 64 → Memory} (perm : order.Perm (op.arrived views space)) (memory : Memory)
    {byte : Nat}
    (apart : ¬op.WritesAt space byte) : op.land memory order byte = memory byte := by
  have outside : ∀ entry ∈ order, ¬(entry.1 ≤ byte ∧ byte < entry.1 + op.size) :=
    fun entry member inside =>
      have ⟨value, writes⟩ := Pending.arrived_written (perm.subset member)
      apart ⟨(entry.1, value), writes, inside⟩
  cases op with
  | rmw => exact Memory.updates_apart _ _ _ _ outside
  | store => exact Memory.writes_apart _ _ _ outside
  | lanewise op =>
    by_cases here : op.space = space
    · refine Atomic.run_untouched (fun ⟨lane, address, found, inside⟩ => ?_) _ _
      refine apart ⟨(address, BitVec.ofNat 32 lane), ?_, inside⟩
      simp only [written, here, ite_true, List.mem_filterMap]
      exact ⟨lane, List.mem_finRange _, by simp [found]⟩
    · simp only [arrived, written, here, ite_false, List.perm_nil] at perm
      rw [perm]
      rfl
  | _ => exact Memory.put_apart _ _ _ _ outside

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
  | completeLgkm g i split | completeFlat g i split =>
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

/-- Without faults every operation stays inside the launch's memory. -/
theorem footprint_of_no_fault {start m : Machine Group waves} (launched : start.Launched)
    (no_fault : ∀ m, Reachable program start m → ∀ g i, ¬(m.wave g i).Faulty program access)
    (reachable : Reachable program start m) :
    ∀ g i, ∀ op ∈ (m.wave g i).outstanding, op.Allowed access := by
  induction reachable with
  | start => intro g i op member; rw [launched.idle] at member; simp at member
  | step before step ih => exact step.allowed (no_fault _ before) ih

theorem footprint_expected : FootprintExpected :=
  fun _ _ _ _ _ _ _ _ _ launched correct => footprint_of_no_fault launched correct.no_fault

omit [DecidableEq Group] in
/-- A completed operation changes only the words it writes. -/
theorem Allows.frame {m : Machine Group waves} {g : Group} {op : Pending} {result : Completion}
    (chosen : m.Allows g op result) (allowed : op.Allowed access) (memory : Memory) (byte : Nat) :
    (¬access.writable byte → op.land memory (result.order .global) byte = memory byte) ∧
      (access.ldsBytes ≤ byte → op.land memory (result.order .lds) byte = memory byte) := by
  constructor
  · refine fun denied => Pending.land_apart (chosen.order _) _ ?_
    rintro ⟨entry, member, low, high⟩
    refine denied ?_
    have := (allowed.2.1 entry member).2 (byte - entry.1) (by omega)
    rwa [Nat.add_sub_cancel' low] at this
  · refine fun past => Pending.land_apart (chosen.order _) _ ?_
    rintro ⟨entry, member, low, high⟩
    have := (allowed.2.2 entry member).2
    omega

omit [DecidableEq Group] in
/-- A byte that the operation does not write keeps its value, whatever memory an atomic operation finds. -/
theorem Allows.kept {m : Machine Group waves} {g : Group} {op : Pending} {result : Completion}
    (chosen : m.Allows g op result) {byte : Nat} (quiet : ¬op.WritesAt .global byte) :
    op.land (m.found g op result .global) (result.order .global) byte = m.global byte := by
  rw [Pending.land_apart (chosen.order .global) _ quiet]
  cases atomic : op.isAtomic with
  | false => simp only [found, atomic, Bool.cond_false]
  | true =>
    simp only [found, atomic, Bool.cond_true]
    exact (chosen.base byte).resolve_right fun held => quiet held.1

/-- Without faults memory outside the writable bytes and the LDS allocation keeps its value. -/
theorem frame_of_no_fault {start m : Machine Group waves} (launched : start.Launched)
    (no_fault : ∀ m, Reachable program start m → ∀ g i, ¬(m.wave g i).Faulty program access)
    (reachable : Reachable program start m) :
    (∀ byte, ¬access.writable byte → m.global byte = start.global byte) ∧
      ∀ g byte, access.ldsBytes ≤ byte → m.lds g byte = start.lds g byte := by
  induction reachable with
  | start => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  | @step m m' before step ih =>
    have allowed := footprint_of_no_fault launched no_fault before
    have landed : ∀ {g i op rest result}, op ∈ (m.wave g i).outstanding →
        m.Allows g op result →
        (∀ byte, ¬access.writable byte →
          (m.complete g i op rest result).global byte = start.global byte) ∧
        ∀ h byte, access.ldsBytes ≤ byte →
          (m.complete g i op rest result).lds h byte = start.lds h byte := by
      intro g i op rest result member chosen
      refine ⟨fun byte denied => ?_, fun h byte past => ?_⟩
      · refine (chosen.kept ?_).trans (ih.1 byte denied)
        rintro ⟨entry, member', low, high⟩
        refine denied ?_
        have := ((allowed g i op member).2.1 entry member').2 (byte - entry.1) (by omega)
        rwa [Nat.add_sub_cancel' low] at this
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
    | completeLgkm g i split _ chosen | completeFlat g i split chosen =>
      exact landed (by simp [Wave.outstanding, split]) chosen

theorem frame_expected : FrameExpected := by
  intro Group _ waves program access start m final bound launched correct reachable
  have keeps := fun m => frame_of_no_fault (m := m) launched correct.no_fault
  obtain ⟨last, later, done⟩ := correct.finishes .start
  refine ⟨fun byte denied => ⟨(keeps m reachable).1 byte denied, ?_⟩, (keeps m reachable).2⟩
  rw [← correct.result last later done]
  exact (keeps last later).1 byte denied

theorem changed_expected : ChangedExpected := by
  intro Group _ waves program start m reachable g space byte
  induction reachable with
  | start => exact fun changed => absurd rfl changed
  | @step m m' before step ih =>
    intro changed
    by_cases same : m'.memory g space byte = m.memory g space byte
    · exact ih (same ▸ changed)
    have wrote : ∀ {h i op rest result}, op ∈ (m.wave h i).outstanding → m.Allows h op result →
        m' = m.complete h i op rest result → ∃ before, Reachable program start before ∧
          ∃ h i, (space = .lds → h = g) ∧ ∃ op ∈ (before.wave h i).outstanding,
            op.WritesAt space byte := by
      rintro h i op rest result member chosen rfl
      cases space with
      | global =>
        refine ⟨m, before, h, i, nofun, op, member, ?_⟩
        by_contra apart
        exact same (chosen.kept apart)
      | lds =>
        by_cases group : g = h
        · subst group
          refine ⟨m, before, g, i, fun _ => rfl, op, member, ?_⟩
          by_contra apart
          refine same ((congrFun (Function.update_self ..) byte).trans ?_)
          exact Pending.land_apart (chosen.order .lds) (m.lds g) apart
        · exact absurd (congrFun (Function.update_of_ne group ..) byte) same
    cases step with
    | issue | release => exact absurd (by cases space <;> rfl) same
    | completeVm h i head chosen => exact wrote (by simp [Wave.outstanding, head]) chosen rfl
    | completeLgkm h i split _ chosen | completeFlat h i split chosen =>
      exact wrote (by simp [Wave.outstanding, split]) chosen rfl

theorem post_expected : PostExpected := by
  intro Group _ waves program access start final bound post correct
  have ends := correct.finishes .start
  refine ⟨ends, fun holds m reached done memory leaves => correct.leaves m reached done memory leaves ▸ holds,
    fun all => ?_⟩
  obtain ⟨last, reached, done⟩ := ends
  exact correct.result last reached done ▸ all last reached done _ last.leaves_global

theorem final_unique_expected : FinalUniqueExpected := by
  intro Group _ waves program access start first second bound bound' one two
  obtain ⟨last, later, done⟩ := one.finishes .start
  exact (one.result last later done).symm.trans (two.result last later done)

end Machine

end AMDGPU
