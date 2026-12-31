import AMDGPU.Lowering.Instr.SyncSpec
import AMDGPU.Semantics.MachineBehaviour

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

open Machine (setWave_other complete_other openBarrier_self openBarrier_other)

/-- What completing an operation does to its wave. -/
theorem complete_wave (m : Machine Group waves) (g : Group) (i : Fin waves) (op : Pending)
    (rest : Wave) (result : Completion) : (m.complete g i op rest result).wave g i =
      { rest with regs := rest.regs.setAll (op.loaded result.views) } := m.complete_self ..

/-- The outstanding operations of a wave can complete one after the other. -/
theorem drain {program : Program} {start : Machine Group waves} (g : Group) (i : Fin waves) :
    ∀ (count : Nat) (m : Machine Group waves), start.Reachable program m →
      (m.wave g i).outstanding.length = count →
      ∃ m', start.Reachable program m' ∧ (m'.wave g i).outstanding = [] ∧
        (m'.wave g i).pc = (m.wave g i).pc ∧ (m'.wave g i).status = (m.wave g i).status ∧
        ∀ h j, (h, j) ≠ (g, i) → m'.wave h j = m.wave h j := by
  intro count
  induction count with
  | zero =>
    intro m reachable none
    exact ⟨m, reachable, List.eq_nil_of_length_eq_zero none, rfl, rfl, fun _ _ _ => rfl⟩
  | succ count ih =>
    intro m reachable length
    obtain ⟨m₁, step, shorter, pc, status, others⟩ : ∃ m₁, m.Step program m₁ ∧
        (m₁.wave g i).outstanding.length = count ∧ (m₁.wave g i).pc = (m.wave g i).pc ∧
        (m₁.wave g i).status = (m.wave g i).status ∧
        ∀ h j, (h, j) ≠ (g, i) → m₁.wave h j = m.wave h j := by
      cases vm : (m.wave g i).vm with
      | cons op rest =>
        refine ⟨_, .completeVm g i vm (m.allows_coherent g op), ?_, ?_, ?_,
          fun h j => complete_other m op _ _⟩
        · simp only [Wave.outstanding, vm, List.cons_append, List.length_cons] at length
          simpa [complete_wave, Wave.outstanding] using length
        · simp [complete_wave]
        · simp [complete_wave]
      | nil =>
        cases lgkm : (m.wave g i).lgkm with
        | nil =>
          cases flat : (m.wave g i).flat with
          | nil => simp [Wave.outstanding, vm, lgkm, flat] at length
          | cons op rest =>
            refine ⟨_, .completeFlat g i (before := []) flat (m.allows_coherent g op), ?_, ?_, ?_,
              fun h j => complete_other m op _ _⟩
            · simp only [Wave.outstanding, vm, lgkm, flat, List.nil_append, List.length_cons]
                at length
              simpa [complete_wave, Wave.outstanding, vm, lgkm] using length
            · simp [complete_wave]
            · simp [complete_wave]
        | cons op rest =>
          refine ⟨_, .completeLgkm g i (before := []) lgkm (.inr (by simp))
            (m.allows_coherent g op), ?_, ?_, ?_,
            fun h j => complete_other m op _ _⟩
          · simp only [Wave.outstanding, vm, lgkm, List.nil_append, List.cons_append,
              List.length_cons] at length
            simpa [complete_wave, Wave.outstanding, vm] using length
          · simp [complete_wave]
          · simp [complete_wave]
    obtain ⟨m₂, reachable₂, idle, pc₂, status₂, others₂⟩ := ih m₁ (reachable.step step) shorter
    exact ⟨m₂, reachable₂, idle, pc₂.trans pc, status₂.trans status,
      fun h j other => (others₂ h j other).trans (others h j other)⟩

theorem warp_sync_expected : WarpSyncExpected Group waves := by
  intro program start m g i size reachable running fetch
  constructor
  · intro w' issue
    cases issue with
    | wait _ fetch' effect waited =>
      cases fetch.symm.trans fetch'
      cases effect
      have vm : (m.wave g i).vm = [] :=
        List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (waited.1 0 rfl))
      exact ⟨by simp [Wave.outstanding, vm,
        List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (waited.2.1 0 rfl)),
        waited.2.2 rfl rfl], rfl⟩
    | regs _ fetch' effect | memory _ fetch' effect | barrier _ fetch' effect
    | exit _ fetch' effect =>
      cases fetch.symm.trans fetch'
      cases effect
  · obtain ⟨m₁, reachable₁, idle, pc, status, others⟩ := drain g i _ m reachable rfl
    have empty := List.append_eq_nil_iff.mp idle
    have first := List.append_eq_nil_iff.mp empty.1
    have fetch₁ : program (m₁.wave g i).pc = some (waitAll, size) := by rw [pc]; exact fetch
    have step := Machine.Step.issue (program := program) g i
      (Machine.Issue.wait (status.trans running) fetch₁ rfl
        ⟨fun count _ => by simp [first.1], fun count _ => by simp [first.2], fun _ _ => empty.2⟩)
    refine ⟨_, reachable₁.step step, ?_, ?_, ?_, fun h j other => ?_⟩
    · rw [setWave_wave]; exact idle
    · rw [setWave_wave]; exact congrArg (· + size) pc
    · rw [setWave_wave]; exact status.trans running
    · rw [setWave_other _ _ other, others h j other]

theorem wait_group_expected : WaitGroupExpected Group waves := by
  refine ⟨fun program w w' count size running fetch => ⟨fun issue => ?_, ?_⟩,
    fun program m m' g i step => ?_⟩
  · cases issue with
    | wait _ fetch' effect waited =>
      cases fetch.symm.trans fetch'
      cases effect
      exact ⟨waited.1 count rfl, rfl⟩
    | regs _ fetch' effect | memory _ fetch' effect | barrier _ fetch' effect
    | exit _ fetch' effect =>
      cases fetch.symm.trans fetch'
      cases effect
  · rintro ⟨few, rfl⟩
    refine .wait running fetch rfl ⟨fun other same => ?_, fun _ impossible => by simp at impossible,
      fun _ impossible => by simp at impossible⟩
    cases same
    exact few
  · cases step with
    | issue h j issue =>
      by_cases same : (g, i) = (h, j)
      · cases same
        rw [setWave_wave]
        cases issue with
        | memory running fetch effect =>
          rename_i instr size queue op
          cases queue with
          | vm => exact .inr (.inl ⟨op, rfl⟩)
          | lgkm | flat => exact .inl rfl
        | _ => exact .inl rfl
      · exact .inl (by rw [setWave_other _ _ same])
    | completeVm h j head allowed =>
      by_cases same : (g, i) = (h, j)
      · cases same
        rw [complete_wave]
        exact .inr (.inr ⟨_, head⟩)
      · exact .inl (by rw [complete_other _ _ _ _ same])
    | completeLgkm h j member | completeFlat h j member =>
      by_cases same : (g, i) = (h, j)
      · cases same
        rw [complete_wave]
        exact .inl rfl
      · exact .inl (by rw [complete_other _ _ _ _ same])
    | release h waits arrived =>
      refine .inl ?_
      by_cases same : g = h
      · subst same
        rw [openBarrier_self]
        split <;> rfl
      · rw [openBarrier_other _ same]

theorem barrier_expected : BarrierExpected Group waves := by
  intro program m g i
  refine ⟨fun size w' _ fetch issue => ?_, fun m' step waiting => ?_, fun waiting arrived => ?_⟩
  · cases issue with
    | barrier _ fetch' effect => cases fetch.symm.trans fetch'; rfl
    | regs _ fetch' effect | memory _ fetch' effect | wait _ fetch' effect
    | exit _ fetch' effect =>
      cases fetch.symm.trans fetch'
      cases effect
  · cases step with
    | issue h j issue =>
      by_cases same : (g, i) = (h, j)
      · cases same
        rw [Machine.Issue.running issue] at waiting
        cases waiting
      · rw [setWave_other _ _ same]
        exact ⟨rfl, fun moved => absurd waiting moved⟩
    | completeVm h j head allowed =>
      by_cases same : (g, i) = (h, j)
      · cases same
        rw [complete_wave]
        exact ⟨rfl, fun moved => absurd waiting moved⟩
      · rw [complete_other _ _ _ _ same]
        exact ⟨rfl, fun moved => absurd waiting moved⟩
    | completeLgkm h j member | completeFlat h j member =>
      by_cases same : (g, i) = (h, j)
      · cases same
        rw [complete_wave]
        exact ⟨rfl, fun moved => absurd waiting moved⟩
      · rw [complete_other _ _ _ _ same]
        exact ⟨rfl, fun moved => absurd waiting moved⟩
    | release h waits arrived =>
      by_cases same : g = h
      · subst same
        rw [openBarrier_self, ite_eq_left waiting]
        exact ⟨rfl, fun _ => ⟨rfl, arrived⟩⟩
      · rw [openBarrier_other _ same]
        exact ⟨rfl, fun moved => absurd waiting moved⟩
  · exact ⟨_, .release g ⟨i, waiting⟩ arrived, fun j here => by
      rw [openBarrier_self, ite_eq_left here]⟩

theorem branch_expected : BranchExpected := by
  intro program w w' offset size running fetch
  constructor
  · intro issue
    cases issue with
    | regs _ fetch' effect => cases fetch.symm.trans fetch'; cases effect; rfl
    | memory _ fetch' effect | wait _ fetch' effect | barrier _ fetch' effect
    | exit _ fetch' effect =>
      cases fetch.symm.trans fetch'
      cases effect
  · rintro rfl
    exact .regs (writes := []) running fetch rfl

theorem no_effect_expected : NoEffectExpected := by
  intro program w w' states size running fetch
  constructor
  · intro issue
    cases issue with
    | regs _ fetch' effect => cases fetch.symm.trans fetch'; cases effect; rfl
    | memory _ fetch' effect | wait _ fetch' effect | barrier _ fetch' effect
    | exit _ fetch' effect =>
      cases fetch.symm.trans fetch'
      cases effect
  · rintro rfl
    exact .regs (writes := []) running fetch rfl

theorem return_expected : ReturnExpected Group waves := by
  intro program m g i
  refine ⟨fun size w' running fetch => ⟨fun issue => ?_, ?_⟩, fun m' step finished idle => ?_⟩
  · cases issue with
    | exit _ fetch' effect idle => exact ⟨idle, rfl⟩
    | regs _ fetch' effect | memory _ fetch' effect | wait _ fetch' effect
    | barrier _ fetch' effect =>
      cases fetch.symm.trans fetch'
      cases effect
  · rintro ⟨idle, rfl⟩
    exact .exit running fetch rfl idle
  · have empty := List.append_eq_nil_iff.mp idle
    cases step with
    | issue h j issue =>
      refine setWave_other _ _ fun same => ?_
      cases same
      rw [Machine.Issue.running issue] at finished
      cases finished
    | completeVm h j head allowed =>
      refine complete_other _ _ _ _ fun same => ?_
      cases same
      rw [(List.append_eq_nil_iff.mp empty.1).1] at head
      cases head
    | completeLgkm h j member first allowed =>
      refine complete_other _ _ _ _ fun same => ?_
      cases same
      rw [(List.append_eq_nil_iff.mp empty.1).2] at member
      simp at member
    | completeFlat h j member allowed =>
      refine complete_other _ _ _ _ fun same => ?_
      cases same
      rw [empty.2] at member
      simp at member
    | release h waits arrived =>
      by_cases same : g = h
      · subst same
        rw [openBarrier_self, finished]
        rfl
      · rw [openBarrier_other _ same]

end AMDGPU.Lowering.Rows
