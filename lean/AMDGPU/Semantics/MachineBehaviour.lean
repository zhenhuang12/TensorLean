import AMDGPU.Semantics.Atomic
import AMDGPU.Semantics.MachineSpec

/-! Proofs of the expected machine behaviour. -/

namespace AMDGPU.Machine

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {access : Access}

/-- Atomic operations do not use scratch memory. -/
theorem _root_.AMDGPU.Instr.atomic_calm {op result address data compare} {r : Regs} {next : Nat} {queue pending}
    (effect : (Instr.atomic op result address data compare).effect r next = .memory queue pending) :
    pending.spills = [] := by
  simp only [Instr.effect, Location.issue, Atomic.pending] at effect
  repeat' split at effect
  all_goals cases effect <;> rfl

/-- Nor do loads and stores of whole words through the other memories. -/
theorem _root_.AMDGPU.Instr.load_calm {words dst address} {r : Regs} {next : Nat} {queue pending}
    (effect : (Instr.load words dst address).effect r next = .memory queue pending) :
    pending.spills = [] := by
  simp only [Instr.effect, Location.issue] at effect
  repeat' split at effect
  all_goals cases effect <;> rfl

theorem _root_.AMDGPU.Instr.store_calm {words src address} {r : Regs} {next : Nat} {queue pending}
    (effect : (Instr.store words src address).effect r next = .memory queue pending) :
    pending.spills = [] := by
  simp only [Instr.effect, Location.issue] at effect
  repeat' split at effect
  all_goals cases effect <;> rfl

/-- Nor do loads and stores of a byte or two through the other memories. -/
theorem _root_.AMDGPU.Instr.narrowLoad_calm {form dst address} {r : Regs} {next : Nat} {queue pending}
    (effect : (Instr.narrowLoad form dst address).effect r next = .memory queue pending) :
    pending.spills = [] := by
  simp only [Instr.effect, Location.issue] at effect
  repeat' split at effect
  all_goals cases effect <;> rfl

theorem _root_.AMDGPU.Instr.narrowStore_calm {short high src address} {r : Regs} {next : Nat} {queue pending}
    (effect : (Instr.narrowStore short high src address).effect r next = .memory queue pending) :
    pending.spills = [] := by
  simp only [Instr.effect, Location.issue] at effect
  repeat' split at effect
  all_goals cases effect <;> rfl

theorem setWave_self (m : Machine Group waves) (g : Group) (i : Fin waves) (w : Wave) :
    (m.setWave g i w).wave g i = w := by simp [setWave]

theorem setWave_other (m : Machine Group waves) {g h : Group} {i j : Fin waves} (w : Wave)
    (other : (h, j) ≠ (g, i)) : (m.setWave g i w).wave h j = m.wave h j := by
  simp only [setWave]
  by_cases same : h = g
  · subst same
    rw [Function.update_self, Function.update_of_ne fun e => other (by rw [e])]
  · rw [Function.update_of_ne same]

theorem complete_self (m : Machine Group waves) (g : Group) (i : Fin waves) (op rest result) :
    (m.complete g i op rest result).wave g i =
      { rest with regs := rest.regs.setAll (op.loaded result.views) } := setWave_self ..

theorem complete_other (m : Machine Group waves) {g h : Group} {i j : Fin waves} (op rest result)
    (other : (h, j) ≠ (g, i)) : (m.complete g i op rest result).wave h j = m.wave h j :=
  setWave_other _ _ other

theorem openBarrier_self (m : Machine Group waves) (g : Group) (i : Fin waves) :
    (m.openBarrier g).wave g i = if (m.wave g i).status = .barrier
      then { m.wave g i with status := .running } else m.wave g i := by simp [openBarrier]

theorem openBarrier_other (m : Machine Group waves) {g h : Group} (other : h ≠ g) :
    (m.openBarrier g).wave h = m.wave h := Function.update_of_ne other ..

theorem Reachable.trans {a b c : Machine Group waves} (first : Reachable program a b)
    (second : Reachable program b c) : Reachable program a c := by
  induction second with
  | start => exact first
  | step _ step ih => exact ih.step step

theorem barrier_expected : BarrierExpected := by
  intro Group _ waves program m g
  refine ⟨⟨?_, ?_⟩, rfl, rfl, fun h other => m.openBarrier_other other, fun i => ?_⟩
  · rintro ⟨_, waiting, stopped, -⟩
    refine ⟨waiting, fun i => ?_⟩
    have := stopped i
    cases h : (m.wave g i).status <;> simp_all
  · rintro ⟨waiting, arrived⟩
    refine ⟨_, waiting, fun i running => ?_, rfl⟩
    rcases arrived i with h | h <;> rw [h] at running <;> cases running
  · rw [openBarrier_self]
    split <;> simp_all [Wave.outstanding]

theorem barrier_ignores_counters : BarrierIgnoresCounters := fun _ _ _ running fetch =>
  .barrier running fetch rfl

theorem Issue.running {w w' : Wave} (issue : Issue program w w') : w.status = .running := by
  cases issue <;> assumption

theorem Issue.ended_idle {w w' : Wave} (issue : Issue program w w') (ended : w'.status = .done) :
    w'.outstanding = [] := by
  have running := issue.running
  cases issue with
  | exit _ _ _ idle => exact idle
  | @memory _ _ queue => cases queue <;> simp_all [Wave.enqueue]
  | _ => simp_all

theorem end_expected : EndExpected := by
  intro Group _ waves program start m launched reachable
  have frozen : ∀ m m' : Machine Group waves, (∀ g i, (m.wave g i).status = .done →
      (m.wave g i).outstanding = []) → Step program m m' → ∀ g i,
      (m.wave g i).status = .done → m'.wave g i = m.wave g i := by
    intro m m' idle step h j ended
    have none_left := idle h j ended
    cases step with
    | issue g i issue =>
      refine setWave_other _ _ fun same => ?_
      cases same
      exact absurd (issue.running.symm.trans ended) (by simp)
    | completeVm g i head =>
      refine complete_other _ _ _ _ fun same => ?_
      cases same
      simp [Wave.outstanding, head] at none_left
    | completeLgkm g i split =>
      refine complete_other _ _ _ _ fun same => ?_
      cases same
      simp [Wave.outstanding, split] at none_left
    | completeFlat g i split =>
      refine complete_other _ _ _ _ fun same => ?_
      cases same
      simp [Wave.outstanding, split] at none_left
    | release g =>
      by_cases same : h = g
      · subst same; rw [openBarrier_self, ended]; rfl
      · rw [openBarrier_other _ same]
  have idle : ∀ g i, (m.wave g i).status = .done → (m.wave g i).outstanding = [] := by
    induction reachable with
    | start => exact fun g i _ => launched.idle g i
    | @step m m' _ step ih =>
      intro h j ended
      by_cases before : (m.wave h j).status = .done
      · rw [frozen m m' ih step h j before]; exact ih h j before
      · cases step with
        | issue g i issue =>
          by_cases same : (h, j) = (g, i)
          · cases same
            rw [setWave_self] at ended ⊢
            exact issue.ended_idle ended
          · rw [setWave_other _ _ same] at ended; exact absurd ended before
        | completeVm g i | completeLgkm g i | completeFlat g i =>
          by_cases same : (h, j) = (g, i)
          · cases same
            rw [complete_self] at ended; exact absurd ended before
          · rw [complete_other _ _ _ _ same] at ended; exact absurd ended before
        | release g =>
          by_cases same : h = g
          · subst same
            rw [openBarrier_self] at ended
            split at ended
            · cases ended
            · exact absurd ended before
          · rw [openBarrier_other _ same] at ended; exact absurd ended before
  exact fun g i ended => ⟨idle g i ended, fun m' step => frozen m m' idle step g i ended⟩

theorem vector_order_expected : VectorOrderExpected := by
  intro Group _ waves program m m' step h j
  cases step with
  | issue g i issue =>
    by_cases same : (h, j) = (g, i)
    · cases same
      rw [setWave_self]
      cases issue with
      | @memory _ _ queue op =>
        cases queue
        · exact .inr (.inr ⟨op, rfl⟩)
        · exact .inl rfl
        · exact .inl rfl
      | _ => exact .inl rfl
    · rw [setWave_other _ _ same]; exact .inl rfl
  | completeVm g i head =>
    by_cases same : (h, j) = (g, i)
    · cases same
      rw [complete_self]
      exact .inr (.inl ⟨_, head⟩)
    · rw [complete_other _ _ _ _ same]; exact .inl rfl
  | completeLgkm g i | completeFlat g i =>
    by_cases same : (h, j) = (g, i)
    · cases same
      rw [complete_self]
      exact .inl rfl
    · rw [complete_other _ _ _ _ same]; exact .inl rfl
  | release g =>
    by_cases same : h = g
    · subst same
      rw [openBarrier_self]
      split <;> exact .inl rfl
    · rw [openBarrier_other _ same]; exact .inl rfl

theorem locality_expected : LocalityExpected := by
  intro Group _ waves program m m' agent acts
  cases agent with
  | issue g i =>
    obtain ⟨w, -, rfl⟩ := acts
    exact ⟨rfl, rfl, fun h j other => setWave_other _ _ other⟩
  | vm g i =>
    obtain ⟨op, rest, result, -, -, rfl⟩ := acts
    exact ⟨fun h other => Function.update_of_ne other .., fun h j other =>
      complete_other _ _ _ _ other⟩
  | lgkm g i position =>
    obtain ⟨before, op, after, result, -, -, -, -, rfl⟩ := acts
    exact ⟨fun h other => Function.update_of_ne other .., fun h j other =>
      complete_other _ _ _ _ other⟩
  | flat g i position =>
    obtain ⟨before, op, after, result, -, -, -, rfl⟩ := acts
    exact ⟨fun h other => Function.update_of_ne other .., fun h j other =>
      complete_other _ _ _ _ other⟩
  | barrier g =>
    obtain ⟨-, -, rfl⟩ := acts
    exact ⟨rfl, rfl, fun h other => openBarrier_other _ other⟩

omit [DecidableEq Group] in
/-- An operation that stores to a byte writes it. -/
theorem _root_.AMDGPU.Pending.StoresAt.writes {op : Pending} {space : Space} {byte : Nat}
    (stores : op.StoresAt space byte) : op.WritesAt space byte := by
  obtain ⟨entry, member, inside⟩ := stores
  refine ⟨entry, ?_, inside⟩
  cases op <;> first | exact member | simp [Pending.placed, Pending.stores] at member

theorem stale_expected : StaleExpected := by
  intro Group _ waves program m m' g byte
  constructor
  · intro reachable
    suffices m.global byte = m'.global byte ∨ m'.stale .scalar g byte (m.global byte) from
      this.imp id fun old => .inl ⟨rfl, .inr old⟩
    induction reachable with
    | start => exact .inl rfl
    | step _ step ih =>
      cases step with
      | issue | release => exact ih
      | completeVm | completeLgkm | completeFlat => exact .inr (ih.elim (fun same => .inr (.inl same)) .inl)
  · intro agent acts value old
    cases agent with
    | issue => obtain ⟨_, -, rfl⟩ := acts; exact .inl old
    | barrier => obtain ⟨-, -, rfl⟩ := acts; exact .inl old
    | vm h i =>
      obtain ⟨op, rest, result, head, -, rfl⟩ := acts
      by_cases own : g = h ∧ (op.StoresAt .global byte ∨ op = .cacheControl .invalidate)
      · obtain ⟨rfl, writes⟩ := own
        exact .inr ⟨i, rfl, op, by rw [head]; rfl, writes⟩
      · exact .inl (.inr ⟨old.symm.imp id .inl, fun h => own ⟨h.1, .inl h.2⟩, fun same action => (own ⟨same, .inr action⟩).elim⟩)
    | lgkm h i position =>
      obtain ⟨before, op, after, result, length, split, -, -, rfl⟩ := acts
      by_cases own : g = h ∧ (op.StoresAt .global byte ∨ op = .cacheControl .invalidate)
      · obtain ⟨rfl, writes⟩ := own
        exact .inr ⟨i, rfl, op, by rw [split]; simp [← length], writes⟩
      · exact .inl (.inr ⟨old.symm.imp id .inl, fun h => own ⟨h.1, .inl h.2⟩, fun same action => (own ⟨same, .inr action⟩).elim⟩)
    | flat h i position =>
      obtain ⟨before, op, after, result, length, split, -, rfl⟩ := acts
      by_cases own : g = h ∧ (op.StoresAt .global byte ∨ op = .cacheControl .invalidate)
      · obtain ⟨rfl, writes⟩ := own
        exact .inr ⟨i, rfl, op, by rw [split]; simp [← length], writes⟩
      · exact .inl (.inr ⟨old.symm.imp id .inl, fun h => own ⟨h.1, .inl h.2⟩, fun same action => (own ⟨same, .inr action⟩).elim⟩)

theorem own_store_expected : OwnStoreExpected := by
  rintro Group _ waves m g i op rest result byte writes m' value
    (now | ⟨-, (now | (⟨-, other, -⟩ | ⟨cleans, -⟩ | ⟨silent, -⟩) | ⟨h, old⟩) | ⟨-, kept, -⟩⟩ | ⟨h, j, -, early⟩)
  · exact .inl now
  · exact .inl now
  · exact absurd rfl other
  · have action := cleans.1
    subst action
    obtain ⟨_, stored, -⟩ := writes
    cases stored
  · exact absurd writes.writes silent
  · rcases old with ⟨-, -, now⟩ | ⟨old, kept⟩
    · exact .inl now
    · exact .inr (.inl ⟨h, fun same => kept ⟨same, .inl writes.writes⟩, old⟩)
  · exact absurd ⟨rfl, writes⟩ kept
  · exact .inr (.inr ⟨h, j, early⟩)

theorem early_expected : EarlyExpected :=
  fun _ _ _ _ h i _ op shared issued entry stored k small _ =>
    .inr (.inr ⟨h, i, shared, op, issued, .inl ⟨entry, stored, k, small, rfl, rfl⟩⟩)

theorem lds_visible_expected : LdsVisibleExpected := by
  rintro _ _ m g cache byte value (now | ⟨global, -⟩ | ⟨h, i, shared, early⟩)
  · exact .inl now
  · cases global
  · cases shared rfl
    exact .inr ⟨i, early⟩

theorem _root_.AMDGPU.Memory.read_write (memory : Memory) (address : Nat) (value : Word) :
    (memory.write address value).read address = value := by
  simp only [Memory.read, Memory.write, wordByte]
  simp only [Nat.le_add_right, Nat.le_refl, true_and, Nat.add_sub_cancel_left, Nat.sub_self,
    Nat.add_lt_add_iff_left, show (3 : Nat) < 4 by omega, show (2 : Nat) < 4 by omega,
    show (1 : Nat) < 4 by omega, show address < address + 4 by omega, ite_true]
  apply BitVec.eq_of_getElem_eq
  intro bit bound
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  split
  · rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega
  split
  · rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega
  split
  · rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega
  · rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega

theorem lane_order_expected : LaneOrderExpected := by
  intro Group waves m g address a b
  refine ⟨⟨fun _ _ => m.global,
      fun space => (Pending.store .global [(address, b), (address, a)]).written space, m.global⟩,
    m.coherent g _, ⟨fun _ _ _ _ => .inl rfl, nofun, fun _ => .inl rfl, fun space => ?_⟩,
    m.allows_coherent g _, ?_, ?_⟩
  · cases space
    · exact List.Perm.swap ..
    · exact .refl _
  · exact Memory.read_write ..
  · exact Memory.read_write ..

theorem agent_expected : AgentExpected := by
  intro Group _ waves program m m'
  constructor
  · intro step
    cases step with
    | issue g i issue => exact ⟨.issue g i, _, issue, rfl⟩
    | completeVm g i head allowed => exact ⟨.vm g i, _, _, _, head, allowed, rfl⟩
    | completeLgkm g i split first allowed =>
      exact ⟨.lgkm g i _, _, _, _, _, rfl, split, first, allowed, rfl⟩
    | completeFlat g i split allowed => exact ⟨.flat g i _, _, _, _, _, rfl, split, allowed, rfl⟩
    | release g waiting stopped => exact ⟨.barrier g, waiting, stopped, rfl⟩
  · rintro ⟨agent, acts⟩
    cases agent with
    | issue g i => obtain ⟨_, issue, rfl⟩ := acts; exact .issue g i issue
    | vm g i => obtain ⟨_, _, _, head, allowed, rfl⟩ := acts; exact .completeVm g i head allowed
    | lgkm g i position =>
      obtain ⟨_, _, _, _, -, split, first, allowed, rfl⟩ := acts
      exact .completeLgkm g i split first allowed
    | flat g i position =>
      obtain ⟨_, _, _, _, -, split, allowed, rfl⟩ := acts
      exact .completeFlat g i split allowed
    | barrier g => obtain ⟨waiting, stopped, rfl⟩ := acts; exact .release g waiting stopped

theorem Reachable.cases_head {a b : Machine Group waves} (h : Reachable program a b) :
    a = b ∨ ∃ c, Step program a c := by
  induction h with
  | start => exact .inl rfl
  | step _ step ih => exact .inr (ih.elim (fun same => ⟨_, same ▸ step⟩) id)

theorem deadlock_expected : DeadlockExpected := by
  intro Group _ waves program access start m free reachable stopped
  obtain ⟨m', later, done⟩ := free m reachable
  rcases later.cases_head with rfl | ⟨c, step⟩
  · exact done
  · exact absurd step (stopped c)

theorem no_stuck_expected : NoStuckExpected := by
  rintro Group _ waves program access m ⟨unfinished, stopped, fine⟩
  have idle : ∀ g i, (m.wave g i).vm = [] ∧ (m.wave g i).lgkm = [] ∧
      (m.wave g i).flat = [] := by
    intro g i
    refine ⟨?_, ?_, ?_⟩
    · cases queue : (m.wave g i).vm with
      | nil => rfl
      | cons op rest => exact absurd (.completeVm g i queue (m.allows_coherent g op)) (stopped _)
    · cases queue : (m.wave g i).lgkm with
      | nil => rfl
      | cons op rest =>
        exact absurd (.completeLgkm g i (before := []) queue (.inr (by simp))
          (m.allows_coherent g op)) (stopped _)
    · cases queue : (m.wave g i).flat with
      | nil => rfl
      | cons op rest =>
        exact absurd (.completeFlat g i (before := []) queue (m.allows_coherent g op)) (stopped _)
  have halted : ∀ g i, (m.wave g i).status ≠ .running := by
    intro g i running
    cases fetch : program (m.wave g i).pc with
    | none => exact fine ⟨g, i, running, by simp [fetch]⟩
    | some entry =>
      obtain ⟨instr, size⟩ := entry
      cases effect : instr.effect (m.wave g i).regs ((m.wave g i).pc + size) with
      | regs => exact stopped _ (.issue g i (.regs running fetch effect))
      | memory => exact stopped _ (.issue g i (.memory running fetch effect))
      | wait =>
        refine stopped _ (.issue g i (.wait running fetch effect ⟨?_, ?_,
            fun _ _ => (idle g i).2.2⟩))
        · simp [(idle g i).1]
        · simp [(idle g i).2.1]
      | barrier => exact stopped _ (.issue g i (.barrier running fetch effect))
      | exit =>
        exact stopped _ (.issue g i (.exit running fetch effect (by
          simp [Wave.outstanding, idle g i])))
      | fault => exact fine ⟨g, i, running, by simp [fetch, effect]⟩
  simp only [Finished, not_forall] at unfinished
  obtain ⟨g, i, unfinished⟩ := unfinished
  refine stopped _ (.release g ⟨i, ?_⟩ (halted g))
  cases h : (m.wave g i).status with
  | running => exact absurd h (halted g i)
  | barrier => rfl
  | done => exact absurd h unfinished

theorem Steps.of_reachable {start m : Machine Group waves} (h : Reachable program start m) :
    ∃ count, Steps program start count m := by
  induction h with
  | start => exact ⟨0, .zero⟩
  | step _ step ih => exact ih.elim fun count steps => ⟨count + 1, steps.succ step⟩

theorem Steps.reachable {start m : Machine Group waves} {count} (h : Steps program start count m) :
    Reachable program start m := by
  induction h with
  | zero => exact .start
  | succ _ step ih => exact ih.step step

/-- A counted execution as a sequence of states. -/
theorem Steps.exists_run {start m : Machine Group waves} {count}
    (h : Steps program start count m) : ∃ run : Nat → Machine Group waves, run 0 = start ∧
      run count = m ∧ ∀ k < count, (run k).Step program (run (k + 1)) := by
  induction h with
  | zero => exact ⟨fun _ => start, rfl, rfl, by simp⟩
  | @succ count m m' _ step ih =>
    obtain ⟨run, first, last, steps⟩ := ih
    refine ⟨fun k => if k ≤ count then run k else m', by simp [first], by simp, fun k small => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp small with less | rfl
    · simpa [less.le, Nat.succ_le_of_lt less] using steps k less
    · simpa [last] using step

theorem Correct.steps_le {start m : Machine Group waves} {final bound count}
    (correct : start.Correct program access final bound) (steps : Steps program start count m) :
    count ≤ bound := by
  obtain ⟨run, first, -, each⟩ := steps.exists_run
  exact correct.terminates run count first each

/-- A launch that makes progress and has a bound on its steps can finish from every state. -/
theorem finishes_of_bound {start : Machine Group waves} {bound : Nat}
    (progress : ∀ m, Reachable program start m → ¬m.Finished → ∃ m', m.Step program m')
    (terminates : ∀ (run : Nat → Machine Group waves) (steps : Nat), run 0 = start →
      (∀ k < steps, (run k).Step program (run (k + 1))) → steps ≤ bound)
    {m} (reachable : Reachable program start m) :
    ∃ m', Reachable program m m' ∧ m'.Finished := by
  have steps_le : ∀ {count m}, Steps program start count m → count ≤ bound := by
    intro count m steps
    obtain ⟨run, first, -, each⟩ := steps.exists_run
    exact terminates run count first each
  obtain ⟨count, steps⟩ := Steps.of_reachable reachable
  have : ∀ fuel count m, bound - count ≤ fuel → Steps program start count m →
      ∃ m', Reachable program m m' ∧ m'.Finished := by
    intro fuel
    induction fuel with
    | zero =>
      intro count m low steps
      refine ⟨m, .start, by_contra fun unfinished => ?_⟩
      obtain ⟨m', step⟩ := progress m steps.reachable unfinished
      have := steps_le (steps.succ step)
      omega
    | succ fuel ih =>
      intro count m low steps
      by_cases done : m.Finished
      · exact ⟨m, .start, done⟩
      · obtain ⟨m', step⟩ := progress m steps.reachable done
        obtain ⟨last, later, done⟩ := ih (count + 1) m' (by omega) (steps.succ step)
        exact ⟨last, (Reachable.start.step step).trans later, done⟩
  exact this _ count m (Nat.le_refl _) steps

/-- Every reachable state can go on to a finished one. -/
theorem Correct.finishes {start : Machine Group waves} {final bound}
    (correct : start.Correct program access final bound) {m}
    (reachable : Reachable program start m) : ∃ m', Reachable program m m' ∧ m'.Finished :=
  finishes_of_bound correct.progress correct.terminates reachable

theorem termination_expected : TerminationExpected := by
  intro Group _ waves program access start final bound correct
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨run, first, steps, -⟩
    have := correct.terminates run (bound + 1) first fun k _ => steps k
    omega
  · intro m reachable stopped
    refine .inr (by_contra fun unfinished => ?_)
    obtain ⟨m', step⟩ := correct.progress m reachable unfinished
    exact stopped m' step
  · intro m reachable
    obtain ⟨m', later, done⟩ := correct.finishes reachable
    exact ⟨m', later, .inr done⟩
  · rintro m reachable ⟨g, i, fault⟩
    exact correct.no_fault m reachable g i fault
  · intro m reachable
    obtain ⟨m', later, done⟩ := correct.finishes reachable
    exact ⟨m', later, done, correct.result m' (reachable.trans later) done,
      correct.leaves m' (reachable.trans later) done⟩

/-- An upcoming operation can be made outstanding without disturbing the other waves. -/
theorem Upcoming.issue {m : Machine Group waves} {g i op}
    (next : Upcoming program (m.wave g i) op) : ∃ m', Reachable program m m' ∧
      op ∈ (m'.wave g i).outstanding ∧ ∀ h j, (h, j) ≠ (g, i) → m'.wave h j = m.wave h j := by
  rcases next with issued | ⟨running, instr, size, queue, fetch, effect⟩
  · exact ⟨m, .start, issued, fun _ _ _ => rfl⟩
  · refine ⟨_, Reachable.start.step (.issue g i (.memory running fetch effect)), ?_,
      fun h j other => setWave_other _ _ other⟩
    rw [setWave_self]
    cases queue <;> simp [Wave.enqueue, Wave.outstanding]

theorem conflict_expected : ConflictExpected := by
  intro Group _ waves program start m free reachable g i h j different a b nextA nextB space byte
    shared conflict
  obtain ⟨first, toFirst, issuedA, keepA⟩ := nextA.issue
  rw [← keepA h j different.symm] at nextB
  obtain ⟨second, toSecond, issuedB, keepB⟩ := nextB.issue
  rw [← keepB g i different] at issuedA
  exact free second ((reachable.trans toFirst).trans toSecond)
    ⟨g, i, h, j, different, a, issuedA, b, issuedB, space, byte, shared, conflict⟩

theorem setAll_lane (r : Regs) (writes : List RegWrite) (lane : Fin 64)
    (inactive : ∀ dst mask value, .v dst mask value ∈ writes → mask[lane] = false) (v : VReg) :
    ((r.setAll writes).vgpr v)[lane] = (r.vgpr v)[lane] := by
  induction writes generalizing r with
  | nil => rfl
  | cons write writes ih =>
    change (((r.set write).setAll writes).vgpr v)[lane] = _
    rw [ih _ fun dst mask value member => inactive dst mask value (by simp [member])]
    cases write with
    | s | scc => rfl
    | v dst mask value =>
      have off := inactive dst mask value (by simp)
      by_cases same : v = dst
      · subst same
        simp only [Fin.getElem_fin] at off
        simp [Regs.set, mergeLanes, off]
      · simp [Regs.set, Function.update_of_ne same]

/-- The lanes a register write changes. -/
def _root_.AMDGPU.RegWrite.Masked (mask : Lanes Bool) : RegWrite → Prop
  | .v _ lanes _ => lanes = mask
  | _ => True

/-- `EXEC` with every bit set enables every lane. -/
theorem full_exec {r : Regs} (full : r.full = true) : r.exec = Pending.allLanes := by
  simp only [Regs.full, beq_iff_eq] at full
  refine Vector.ext fun lane bound => ?_
  simp only [Regs.exec, full, Pending.allLanes, Vector.getElem_ofFn, Vector.getElem_replicate,
    BitVec.getLsbD_allOnes, bound, decide_true]

theorem regs_masked {instr : Instr} {r : Regs} {next pc : Nat} {writes}
    (respects : ¬IgnoresExec instr) (effect : instr.effect r next = .regs writes pc) :
    ∀ write ∈ writes, write.Masked r.exec := by
  cases instr
  case writelane => exact absurd trivial respects
  all_goals
    simp only [Instr.effect, writeS64, Location.issue, Atomic.pending] at effect
    repeat' split at effect
  all_goals
    first
    | simp only [reduceCtorEq] at effect
    | (simp only [Effect.regs.injEq] at effect
       obtain ⟨rfl, _⟩ := effect
       simp +contextual [RegWrite.Masked, full_exec, *])

/-- The lanes an operation returns values for. -/
def _root_.AMDGPU.Pending.Masked (r : Regs) : Pending → Prop
  | .vload _ _ mask _ | .nload _ _ _ mask .. | .deliver _ mask _ => mask = r.exec
  | .tload .. | .bload _ => r.full = true
  | .lanewise op => op.mask = r.exec
  | _ => True

theorem memory_masked {instr : Instr} {r : Regs} {next : Nat} {queue op}
    (effect : instr.effect r next = .memory queue op) : op.Masked r := by
  cases instr
  all_goals
    simp only [Instr.effect, Location.issue, Atomic.pending] at effect
    repeat' split at effect
  all_goals
    first
    | simp only [reduceCtorEq] at effect
    | (simp only [Effect.memory.injEq] at effect
       obtain ⟨-, rfl⟩ := effect
       first
       | exact trivial
       | exact rfl
       | exact And.left ‹_ ∧ _›
       | exact (Instr.byteLoad?_full ‹_›).1)

theorem loaded_masked {r : Regs} {op : Pending} {views} (masked : op.Masked r) :
    ∀ write ∈ op.loaded views, write.Masked r.exec := by
  intro write member
  cases op with
  | store | nstore | rmw | fill | cacheControl => simp [Pending.loaded] at member
  | nload =>
    simp only [Pending.loaded, List.mem_singleton] at member
    subst member
    exact masked
  | sload =>
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp member
    trivial
  | lanewise =>
    obtain ⟨_, -, _, rfl⟩ := Atomic.results_dst member
    exact masked
  | deliver =>
    simp only [Pending.loaded] at member
    split at member
    · simp at member
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp member
      exact masked
  | vload =>
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp member
    exact masked
  | tload | bload =>
    simp only [Pending.loaded, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact (full_exec masked).symm

theorem inactive_lane_expected : InactiveLaneExpected := by
  intro instr r next lane respects off
  have kept : ∀ (later : Regs) writes, (∀ write ∈ writes, RegWrite.Masked r.exec write) →
      ∀ v, ((later.setAll writes).vgpr v)[lane] = (later.vgpr v)[lane] :=
    fun later writes masked v => setAll_lane later writes lane
      (fun dst mask value member => by
        have same : mask = r.exec := masked _ member
        rw [same, off]) v
  exact ⟨fun writes pc effect => kept r writes (regs_masked respects effect),
    fun queue op effect later views => kept later _ (loaded_masked (memory_masked effect))⟩

theorem exec_zero_expected : ExecZeroExpected := by
  intro instr r next queue op off effect
  have off' : ∀ lane : Fin 64, r.exec[lane.val] = false := off
  have partial' : r.full = false := by
    by_contra full
    have := off' 0
    rw [full_exec (by simpa using full)] at this
    simp [Pending.allLanes] at this
  cases instr
  case sload | sloadOffset => cases effect; exact .inl ⟨_, _, rfl⟩
  all_goals
    simp only [Instr.effect, partial', Bool.false_eq_true, false_and, ite_false, Location.issue,
      Atomic.pending] at effect
    repeat' split at effect
  all_goals
    first
    | simp only [reduceCtorEq] at effect
    | (simp only [Effect.memory.injEq] at effect
       obtain ⟨-, rfl⟩ := effect
       first
       | exact absurd (Instr.byteLoad?_full ‹_›).1 (by simp [partial'])
       | refine .inr ⟨?_, fun space => ?_⟩ <;>
         simp +contextual [Pending.reads, Instr.transfer?_mask ‹_›, Pending.written, off']
       | refine .inr ⟨?_, fun space => ?_⟩ <;>
         simp [Pending.reads, Pending.written, Pending.stores, Atomic.address?, off'])

end AMDGPU.Machine
