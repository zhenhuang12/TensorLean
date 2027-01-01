import AMDGPU.Lowering.Instr.CopyGroupsSpec
import AMDGPU.Lowering.Instr.Sync

/-! Proofs for groups of asynchronous copies. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem queued_append (queue : Queue) (first second : List IssuedGroup) :
    queued queue (first ++ second) = queued queue first ++ queued queue second := by
  simp [queued]

theorem queued_push (queue : Queue) (groups : List IssuedGroup) (last : IssuedGroup) (entry : Queue × Pending) :
    queued queue (groups ++ [last ++ [entry]]) =
      queued queue (groups ++ [last]) ++ if entry.1 = queue then [entry.2] else [] := by
  by_cases same : entry.1 = queue <;> simp [queued, same]

/-- What a step does to the three lists of a wave when it adds nothing to them. -/
theorem step_lists {program : Program} {m m' : Machine Group waves} (step : m.Step program m') (g : Group)
    (i : Fin waves) :
    (∃ instr size queue op, (m.wave g i).status = .running ∧ program (m.wave g i).pc = some (instr, size) ∧
      instr.effect (m.wave g i).regs ((m.wave g i).pc + size) = .memory queue op ∧
      m' = m.setWave g i { (m.wave g i).enqueue queue op with pc := (m.wave g i).pc + size }) ∨
    ((m'.wave g i).vm <:+ (m.wave g i).vm ∧ (m'.wave g i).lgkm.Sublist (m.wave g i).lgkm ∧
      (m'.wave g i).flat.Sublist (m.wave g i).flat) := by
  have unchanged : m'.wave g i = m.wave g i →
      (m'.wave g i).vm <:+ (m.wave g i).vm ∧ (m'.wave g i).lgkm.Sublist (m.wave g i).lgkm ∧
      (m'.wave g i).flat.Sublist (m.wave g i).flat := fun same => by
    rw [same]
    exact ⟨List.suffix_rfl, List.Sublist.refl _, List.Sublist.refl _⟩
  cases step with
  | issue h j issue =>
    by_cases here : (g, i) = (h, j)
    · cases here
      cases issue with
      | memory running fetch effect => exact .inl ⟨_, _, _, _, running, fetch, effect, rfl⟩
      | _ =>
        refine .inr ?_
        rw [setWave_wave]
        exact ⟨List.suffix_rfl, List.Sublist.refl _, List.Sublist.refl _⟩
    · exact .inr (unchanged (Machine.setWave_other _ _ here))
  | completeVm h j head allowed =>
    by_cases here : (g, i) = (h, j)
    · cases here
      refine .inr ?_
      rw [complete_wave, head]
      exact ⟨List.suffix_cons _ _, List.Sublist.refl _, List.Sublist.refl _⟩
    · exact .inr (unchanged (Machine.complete_other _ _ _ _ here))
  | completeLgkm h j member first allowed =>
    by_cases here : (g, i) = (h, j)
    · cases here
      refine .inr ?_
      rw [complete_wave, member]
      exact ⟨List.suffix_rfl, (List.sublist_cons_self _ _).append_left _, List.Sublist.refl _⟩
    · exact .inr (unchanged (Machine.complete_other _ _ _ _ here))
  | completeFlat h j member allowed =>
    by_cases here : (g, i) = (h, j)
    · cases here
      refine .inr ?_
      rw [complete_wave, member]
      exact ⟨List.suffix_rfl, List.Sublist.refl _, (List.sublist_cons_self _ _).append_left _⟩
    · exact .inr (unchanged (Machine.complete_other _ _ _ _ here))
  | release h waiting arrived =>
    refine .inr ?_
    by_cases here : g = h
    · subst here
      rw [Machine.openBarrier_self]
      split <;> exact ⟨List.suffix_rfl, List.Sublist.refl _, List.Sublist.refl _⟩
    · exact unchanged (by rw [Machine.openBarrier_other _ here])

theorem Grouped.reachable {program : Program} {g : Group} {i : Fin waves} {start m : Machine Group waves}
    {groups : List IssuedGroup} (record : Grouped program g i start m groups) : start.Reachable program m := by
  induction record with
  | start => exact .start
  | commit _ ih => exact ih
  | issue _ running fetch effect ih => exact ih.step (.issue g i (.memory running fetch effect))
  | other _ step _ ih => exact ih.step step

theorem Grouped.last {program : Program} {g : Group} {i : Fin waves} {start m : Machine Group waves}
    {groups : List IssuedGroup} (record : Grouped program g i start m groups) :
    ∃ done last, groups = done ++ [last] := by
  induction record with
  | start => exact ⟨[], [], rfl⟩
  | commit => exact ⟨_, [], rfl⟩
  | issue => exact ⟨_, _, rfl⟩
  | other _ _ _ ih => exact ih

/-- The outstanding operations are among the recorded ones, global accesses the last of them. -/
theorem Grouped.lists {program : Program} {g : Group} {i : Fin waves} {start m : Machine Group waves}
    {groups : List IssuedGroup} (record : Grouped program g i start m groups) :
    (m.wave g i).vm <:+ queued .vm groups ∧ (m.wave g i).lgkm.Sublist (queued .lgkm groups) ∧
      (m.wave g i).flat.Sublist (queued .flat groups) := by
  induction record with
  | start idle =>
    have empty : ((_ = []) ∧ _ = []) ∧ _ = [] := (List.append_eq_nil_iff.mp idle).imp_left List.append_eq_nil_iff.mp
    rw [empty.1.1, empty.1.2, empty.2]
    exact ⟨List.nil_suffix, List.nil_sublist _, List.nil_sublist _⟩
  | commit _ ih => simpa [queued] using ih
  | @issue m groups last instr size queue op _ running fetch effect ih =>
    rw [setWave_wave, queued_push, queued_push, queued_push]
    cases queue with
    | vm =>
      refine ⟨?_, by simpa [Wave.enqueue] using ih.2.1, by simpa [Wave.enqueue] using ih.2.2⟩
      obtain ⟨front, whole⟩ := ih.1
      exact ⟨front, by simp [Wave.enqueue, ← whole]⟩
    | lgkm => exact ⟨by simpa [Wave.enqueue] using ih.1, by simpa [Wave.enqueue] using ih.2.1.append_right [op],
        by simpa [Wave.enqueue] using ih.2.2⟩
    | flat => exact ⟨by simpa [Wave.enqueue] using ih.1, by simpa [Wave.enqueue] using ih.2.1,
        by simpa [Wave.enqueue] using ih.2.2.append_right [op]⟩
  | @other m m' groups _ step fewer ih =>
    rcases step_lists step g i with ⟨instr, size, queue, op, -, -, -, rfl⟩ | ⟨vm, lgkm, flat⟩
    · rw [setWave_wave] at fewer
      cases queue <;> simp [Wave.enqueue] at fewer
    · exact ⟨vm.trans ih.1, lgkm.trans ih.2.1, flat.trans ih.2.2⟩

theorem grouped_complete_expected : GroupedCompleteExpected Group waves := by
  intro program g i start m m' groups record step
  rcases step_lists step g i with ⟨instr, size, queue, op, running, fetch, effect, rfl⟩ | ⟨vm, lgkm, flat⟩
  · obtain ⟨done, last, rfl⟩ := record.last
    exact ⟨_, record.issue running fetch effect, .inr ⟨done, last, (queue, op), rfl, rfl⟩⟩
  · exact ⟨groups, record.other step ⟨vm.length_le, lgkm.length_le, flat.length_le⟩, .inl rfl⟩

theorem group_wait_expected : GroupWaitExpected Group waves := by
  intro program g i start m groups n count size record running fetch recent small whole
  refine ⟨fun w' issue => ?_, ?_⟩
  · cases issue with
    | wait _ fetch' effect waited =>
      cases fetch.symm.trans fetch'
      cases effect
      have few : (m.wave g i).vm.length ≤ count := waited.1 count rfl
      have none : (m.wave g i).lgkm = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (waited.2.1 0 rfl))
      have noFlat : (m.wave g i).flat = [] := by
        by_cases used : queued .flat groups = []
        · exact List.sublist_nil.mp (used ▸ record.lists.2.2)
        · exact waited.2.2 (congrArg some (whole used)) rfl
      refine ⟨rfl, ?_, none, noFlat, fun zero => ?_⟩
      · have all := record.lists.1
        rw [← List.take_append_drop (groups.length - (n + 1)) groups, queued_append] at all
        exact List.suffix_of_suffix_length_le all (List.suffix_append _ _) (few.trans small)
      · have empty : (m.wave g i).vm = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [Wave.outstanding, empty, none, noFlat]
    | regs _ fetch' effect | memory _ fetch' effect | barrier _ fetch' effect | exit _ fetch' effect =>
      cases fetch.symm.trans fetch'
      cases effect
  · obtain ⟨m₁, reachable, idle, pc, status, others⟩ := drain g i _ m record.reachable rfl
    have empty : ((_ = []) ∧ _ = []) ∧ _ = [] := (List.append_eq_nil_iff.mp idle).imp_left List.append_eq_nil_iff.mp
    have step := Machine.Step.issue (program := program) g i
      (Machine.Issue.wait (status.trans running) (by rw [pc]; exact fetch) rfl
        ⟨fun count _ => by simp [empty.1.1], fun count _ => by simp [empty.1.2], fun _ _ => empty.2⟩)
    refine ⟨_, reachable.step step, ?_, ?_, fun h j other => ?_⟩
    · rw [setWave_wave]; exact congrArg (· + size) pc
    · rw [setWave_wave]; exact status.trans running
    · rw [Machine.setWave_other _ _ other, others h j other]

theorem group_wait_encoding_expected : GroupWaitEncodingExpected := by
  refine ⟨?_, by decide +kernel, fun outstanding count small => by omega, fun recent => by omega⟩
  have each : ∀ count : Fin 63, Decode.sopp (groupWaitWord count) = .ok (groupWait count) := by decide +kernel
  exact fun count small => each ⟨count, by omega⟩

theorem vector_wait_misses_shared : VectorWaitMissesShared Group waves := by
  intro program m g i size address value running fetch vm lgkm
  refine ⟨.wait running fetch rfl ⟨fun count _ => by simp [vm], fun count same => by simp at same,
    fun _ same => by simp at same⟩,
    fun k small => ⟨.inl rfl, .inr (.inr ⟨g, i, fun _ => rfl, .store .lds [(address, value)], ?_, .inl ?_⟩)⟩⟩
  · simp [Wave.outstanding, lgkm]
  · exact ⟨(address, value), by simp [Pending.stores], k, small, rfl, rfl⟩

omit [DecidableEq Group] in
theorem shared_after_wait_expected : SharedAfterWaitExpected Group waves := by
  intro m g idle cache byte value
  refine ⟨?_, .inl⟩
  rintro (same | ⟨impossible, -⟩ | ⟨h, j, here, op, member, -⟩)
  · exact same
  · cases impossible
  · rw [here rfl, idle j] at member
    cases member

theorem every_wait_expected : EveryWaitExpected Group waves := by
  intro program g i start m groups n count size grouped running recent choice
  have bounds : count ≤ 62 ∧ count ≤ (queued .vm recent).length ∧ (queued .flat groups ≠ [] → count = 0) := by
    rcases choice with rfl | rfl
    · exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ => rfl⟩
    · unfold waitCount
      by_cases flat : queued .flat groups = []
      · simp only [flat, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
        exact ⟨min_le_right _ _, min_le_left _ _, fun h => h.elim⟩
      · simp [flat]
  refine ⟨group_wait_encoding_expected.1 count bounds.1, fun fetch => ?_⟩
  obtain ⟨after, reach⟩ := group_wait_expected program g i start m groups n count size grouped running fetch
    bounds.2.1 bounds.2.2
  exact ⟨fun w' step => ⟨(after w' step).2.1, (after w' step).2.2.1, (after w' step).2.2.2.1⟩, reach⟩

end AMDGPU.Lowering.Rows
