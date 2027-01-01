import AMDGPU.Reconstruct.Coherence
import AMDGPU.Semantics.MachineCoherenceSpec

/-! Proofs of the statements in `MachineCoherenceSpec`. -/

namespace AMDGPU.Machine

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- A property that no step without a write to the byte ends. -/
theorem Undisturbed.keeps {program : Program} {byte : Nat} {start last : Machine Group waves} (run : Undisturbed program byte start last)
    (P : Machine Group waves → Prop) (first : P start)
    (still : ∀ m m' : Machine Group waves, m'.global = m.global → m'.stale = m.stale → P m → P m')
    (quiet : ∀ (m : Machine Group waves) g i op rest result, P m → m.Allows g op result → ¬op.WritesAt .global byte →
      P (m.complete g i op rest result)) : P last := by
  induction run with
  | start => exact first
  | @step m m' agent _ acts calm ih =>
    cases agent with
    | issue g i => obtain ⟨_, -, rfl⟩ := acts; exact still m _ rfl rfl ih
    | barrier g => obtain ⟨-, -, rfl⟩ := acts; exact still m _ rfl rfl ih
    | vm g i =>
      obtain ⟨op, rest, result, head, allowed, rfl⟩ := acts
      exact quiet _ _ _ _ _ _ ih allowed fun writes => calm g i ⟨rfl, op, by rw [head]; rfl, writes⟩
    | lgkm g i position =>
      obtain ⟨before, op, after, result, length, split, -, allowed, rfl⟩ := acts
      exact quiet _ _ _ _ _ _ ih allowed fun writes => calm g i ⟨rfl, op, by rw [split]; simp [← length], writes⟩
    | flat g i position =>
      obtain ⟨before, op, after, result, length, split, allowed, rfl⟩ := acts
      exact quiet _ _ _ _ _ _ ih allowed fun writes => calm g i ⟨rfl, op, by rw [split]; simp [← length], writes⟩

theorem Undisturbed.trans {program : Program} {byte : Nat} {a b c : Machine Group waves} (first : Undisturbed program byte a b)
    (second : Undisturbed program byte b c) : Undisturbed program byte a c := by
  induction second with
  | start => exact first
  | step agent _ acts quiet ih => exact .step agent ih acts quiet

theorem Undisturbed.reachable {program : Program} {byte : Nat} {start m last : Machine Group waves} (run : Undisturbed program byte m last)
    (reached : Reachable program start m) : Reachable program start last := by
  induction run with
  | start => exact reached
  | step agent _ acts _ ih =>
    refine .step ih ?_
    cases agent with
    | issue g i => obtain ⟨_, issue, rfl⟩ := acts; exact .issue g i issue
    | barrier g => obtain ⟨waiting, arrived, rfl⟩ := acts; exact .release g waiting arrived
    | vm g i => obtain ⟨_, _, _, head, allowed, rfl⟩ := acts; exact .completeVm g i head allowed
    | lgkm g i position => obtain ⟨_, _, _, _, -, split, first, allowed, rfl⟩ := acts; exact .completeLgkm g i split first allowed
    | flat g i position => obtain ⟨_, _, _, _, -, split, allowed, rfl⟩ := acts; exact .completeFlat g i split allowed

theorem Undisturbed.global {program : Program} {byte : Nat} {start last : Machine Group waves} (run : Undisturbed program byte start last) :
    last.global byte = start.global byte :=
  run.keeps (fun m => m.global byte = start.global byte) rfl (fun _ _ same _ h => by rw [same]; exact h)
    fun _ _ _ _ _ _ h allowed silent => (allowed.kept silent).trans h

theorem Undisturbed.settled {program : Program} {byte : Nat} {start last : Machine Group waves} (run : Undisturbed program byte start last)
    (settled : start.Settled byte) : last.Settled byte :=
  run.keeps (fun m => m.Settled byte) settled
    (fun _ _ same old h => by unfold Settled dirty behind at h ⊢; rw [same, old]; exact h)
    fun _ _ _ _ _ _ h allowed silent => h.complete allowed fun stores => silent stores.writes

/-- No operation that leaves the byte alone writes it back for another workgroup. -/
theorem Private.quiet {m : Machine Group waves} {g h : Group} {i : Fin waves} {op : Pending} {rest : Wave} {result : Completion} {byte : Nat}
    (mine : m.Private g byte) (allowed : m.Allows h op result) (silent : ¬op.WritesAt .global byte) :
    (m.complete h i op rest result).Private g byte := by
  by_cases same : h = g
  · subst same; exact mine.complete allowed
  have cleans : ¬m.Cleans h i op byte := fun ⟨_, ⟨value, dirty⟩, _⟩ => same (mine.own h value dirty).1
  have kept : (m.complete h i op rest result).global byte = m.global byte := allowed.kept silent
  refine ⟨?_, ?_, ?_⟩
  · rintro h' value (⟨-, stores, -⟩ | ⟨dirty, -⟩)
    · exact (silent stores.writes).elim
    · rw [kept]; exact mine.own h' value dirty
  · rintro value (⟨stores, -⟩ | ⟨clean, -⟩ | ⟨-, -, old⟩)
    · exact (silent stores.writes).elim
    · exact (cleans clean).elim
    · rw [kept]; exact mine.mine value old
  · rintro value ⟨_, ⟨stores, -⟩ | ⟨clean, -⟩ | ⟨-, -, old⟩⟩
    · exact (silent stores.writes).elim
    · exact (cleans clean).elim
    · rw [kept]
      exact (mine.behind value ⟨_, old⟩).imp id fun ⟨own, dirty⟩ => ⟨own, .inr ⟨dirty, fun ⟨_, either⟩ => either.elim silent cleans⟩⟩

theorem Private.of_same {m m' : Machine Group waves} {g : Group} {byte : Nat} (mine : m.Private g byte) (same : m'.global = m.global)
    (old : m'.stale = m.stale) : m'.Private g byte := by
  obtain ⟨own, mine, behind⟩ := mine
  unfold dirty at own behind
  unfold Machine.behind at behind
  exact ⟨by unfold dirty; rw [same, old]; exact own, by rw [same, old]; exact mine,
    by unfold dirty Machine.behind; rw [same, old]; exact behind⟩

theorem Undisturbed.private {program : Program} {byte : Nat} {start last : Machine Group waves} (run : Undisturbed program byte start last)
    {g : Group} (mine : start.Private g byte) : last.Private g byte :=
  run.keeps (fun m => m.Private g byte) mine (fun _ _ same old h => h.of_same same old)
    fun _ _ _ _ _ _ h allowed silent => h.quiet allowed silent

/-- After its store only the storing workgroup has the byte in its L2 cache, if no other had it before. -/
theorem Finishes.private {m m' : Machine Group waves} {g : Group} {i : Fin waves} {store : Pending} {byte : Nat}
    (stored : m.Finishes m' g i store) (stores : store.StoresAt .global byte) (only : ∀ h value, m.dirty h byte value → h = g) :
    m'.Private g byte := by
  obtain ⟨rest, result, -, rfl⟩ := stored
  refine ⟨?_, ?_, fun _ _ => .inr ⟨_, .inl ⟨rfl, stores, rfl⟩⟩⟩
  · rintro h value (⟨same, -, now⟩ | ⟨dirty, kept⟩)
    · exact ⟨same, now⟩
    · exact (kept ⟨only h value dirty, .inl stores.writes⟩).elim
  · rintro value (⟨-, other, -⟩ | ⟨cleans, -⟩ | ⟨silent, -⟩)
    · exact absurd rfl other
    · have action := cleans.1
      subst action
      obtain ⟨_, member, _⟩ := stores
      cases member
    · exact absurd stores.writes silent

omit [DecidableEq Group] in
theorem Issue.outstanding {program : Program} {w w' : Wave} (issue : Issue program w w') {op : Pending}
    (member : op ∈ w.outstanding) : op ∈ w'.outstanding := by
  cases issue with
  | memory =>
    rename_i queue _ _ _ _
    cases queue <;> simp [Wave.outstanding, Wave.enqueue] at member ⊢ <;> tauto
  | _ => exact member

/-- The marks of a cache instruction last as long as it is outstanding. -/
theorem marks_wait {program : Program} {start m : Machine Group waves} (launched : start.Launched) (reached : Reachable program start m)
    (h : Group) (j : Fin waves) (byte : Nat) (value : BitVec 8) :
    (m.stale (.late j) h byte value → .cacheControl .writeBack ∈ (m.wave h j).outstanding) ∧
      (m.stale (.kept j) h byte value → .cacheControl .invalidate ∈ (m.wave h j).outstanding) := by
  have awaits : ∀ {m : Machine Group waves} {g i op rest result kind}, m.Awaits g i rest kind h j →
      .cacheControl kind ∈ ((m.complete g i op rest result).wave h j).outstanding := by
    rintro m g i op rest result kind ⟨j', same, member⟩
    obtain rfl := Fin.ext same
    by_cases group : h = g
    · subst group
      by_cases index : j' = i
      · subst index
        simp only [Function.update_self] at member
        simp only [complete, setWave, Function.update_self]
        exact member
      · simp only [Function.update_self, Function.update_of_ne index] at member
        simpa only [complete, setWave, Function.update_self, Function.update_of_ne index] using member
    · simp only [Function.update_of_ne group] at member
      simpa only [complete, setWave, Function.update_of_ne group] using member
  induction reached with
  | start => exact ⟨fun old => (launched.stale _ h byte value old).elim, fun old => (launched.stale _ h byte value old).elim⟩
  | step _ step ih =>
    cases step with
    | issue g i issue =>
      refine ⟨fun old => ?_, fun old => ?_⟩ <;> by_cases group : h = g
      · subst group
        by_cases index : j = i
        · subst index; simp only [setWave, Function.update_self]; exact issue.outstanding (ih.1 old)
        · simpa only [setWave, Function.update_self, Function.update_of_ne index] using ih.1 old
      · simpa only [setWave, Function.update_of_ne group] using ih.1 old
      · subst group
        by_cases index : j = i
        · subst index; simp only [setWave, Function.update_self]; exact issue.outstanding (ih.2 old)
        · simpa only [setWave, Function.update_self, Function.update_of_ne index] using ih.2 old
      · simpa only [setWave, Function.update_of_ne group] using ih.2 old
    | release g =>
      have same : ∀ m : Machine Group waves, ((m.openBarrier g).wave h j).outstanding = (m.wave h j).outstanding := fun m => by
        by_cases group : h = g
        · subst group; rw [openBarrier_self]; split <;> rfl
        · rw [openBarrier_other _ group]
      exact ⟨fun old => by rw [same]; exact ih.1 old, fun old => by rw [same]; exact ih.2 old⟩
    | completeVm | completeLgkm | completeFlat =>
      exact ⟨fun old => awaits old.2.2, fun old => awaits old.2.2⟩

omit [DecidableEq Group] in
theorem Allows.current {m : Machine Group waves} {g : Group} {op : Pending} {result : Completion} {byte : Nat} (allowed : m.Allows g op result)
    (current : m.Current g byte) : m.found g op result .global byte = m.global byte := by
  cases atomic : op.isAtomic with
  | false => simp only [Machine.found, atomic, Bool.cond_false]
  | true =>
    simp only [Machine.found, atomic, Bool.cond_true]
    exact (allowed.base byte).elim id fun h => current _ h.2

/-- Marks of stores that a write-back misses come only with a store. -/
theorem Undisturbed.covers {program : Program} {byte : Nat} {m m' : Machine Group waves} (run : Undisturbed program byte m m') {g : Group}
    {j : Fin waves} (none : ∀ value, ¬m.stale (.late j) g byte value) : ∀ value, ¬m'.stale (.late j) g byte value :=
  run.keeps (fun m => ∀ value, ¬m.stale (.late j) g byte value) none (fun _ _ _ old h => by rw [old]; exact h)
    fun _ _ _ _ _ _ h _ silent value old => old.1.elim (h value) fun own => silent own.2.writes

/-- A write-back that misses no store of the byte makes it the same for everybody. -/
theorem Private.written_back {m m' : Machine Group waves} {g : Group} {j : Fin waves} {byte : Nat} (mine : m.Private g byte)
    (early : ∀ value, ¬m.stale (.late j) g byte value) (back : m.Finishes m' g j (.cacheControl .writeBack)) :
    m'.Settled byte ∧ m'.global byte = m.global byte := by
  obtain ⟨rest, result, allowed, rfl⟩ := back
  have silent : ¬(Pending.cacheControl .writeBack).WritesAt .global byte := fun ⟨_, member, _⟩ => by cases member
  have mine' : (m.complete g j (.cacheControl .writeBack) rest result).Private g byte := mine.quiet allowed silent
  have clean : ∀ h value, ¬(m.complete g j (.cacheControl .writeBack) rest result).dirty h byte value := by
    rintro h value (⟨-, never, -⟩ | ⟨dirty, kept⟩)
    · exact silent never.writes
    · obtain ⟨rfl, -⟩ := mine.own h value dirty
      exact kept ⟨rfl, .inr ⟨rfl, ⟨value, dirty⟩, fun h value dirty => (mine.own h value dirty).1, early⟩⟩
  exact ⟨⟨clean, fun value old => (mine'.behind value old).resolve_right fun ⟨own, dirty⟩ => clean g own dirty⟩, allowed.kept silent⟩

theorem write_back_expected : WriteBackExpected := by
  intro Group _ waves program m m₁ m₂ m₃ m₄ g i j store byte stores only stored covered back after
  obtain ⟨before, early⟩ : Undisturbed program byte m₁ m₂ ∧ ∀ value, ¬m₂.stale (.late j) g byte value := by
    rcases covered with ⟨rfl, ordered, before⟩ | ⟨start, issued, launched, reached, before, none, later⟩
    · refine ⟨before, before.covers ?_⟩
      obtain ⟨rest, result, -, rfl⟩ := stored
      exact fun value old => (old.2.1 rfl stores).elim (· rfl) ordered
    · exact ⟨before.trans later, later.covers fun value old => none ((marks_wait launched (before.reachable reached) g j byte value).1 old)⟩
  obtain ⟨settled, same⟩ := (before.private (stored.private stores only)).written_back early back
  have settled := after.settled settled
  have same := after.global.trans (same.trans before.global)
  exact ⟨settled, same, fun h op result allowed => (allowed.current (settled.current h)).trans same⟩

theorem late_store_expected : LateStoreExpected := by
  rintro Group _ waves m m₁ m₂ g i j store byte apart stores waits ⟨rest, result, -, rfl⟩ ⟨rest', result', allowed, rfl⟩
  have silent : ¬(Pending.cacheControl .writeBack).WritesAt .global byte := fun ⟨_, member, _⟩ => by cases member
  refine .inr ⟨.inl ⟨rfl, stores, allowed.kept silent⟩, fun ⟨_, either⟩ => either.elim silent fun cleans => ?_⟩
  refine cleans.2.2.2 0 ⟨.inr ⟨rfl, stores⟩, fun _ _ => .inl (Fin.val_ne_of_ne (Ne.symm apart)), j, rfl, ?_⟩
  simpa only [Function.update_self, Function.update_of_ne (Ne.symm apart)] using waits

theorem own_atomic_expected : OwnAtomicExpected := by
  intro Group _ waves program m m₁ m₂ g i store byte stores only stored before op result allowed
  exact (allowed.current (before.private (stored.private stores only)).current).trans before.global

/-- What a load may return after an invalidation of its workgroup that was issued when the workgroup already found the last value. -/
theorem visible_acquired {program : Program} {start issued m m₁ m₂ : Machine Group waves} {h : Group} {j : Fin waves} {byte : Nat}
    (launched : start.Launched) (reached : Reachable program start issued) (found : issued.Private h byte)
    (none : .cacheControl .invalidate ∉ (issued.wave h j).outstanding) (before : Undisturbed program byte issued m)
    (done : m.Finishes m₁ h j (.cacheControl .invalidate)) (after : Undisturbed program byte m₁ m₂) {value : BitVec 8}
    (seen : m₂.Visible h .vector .global byte value) :
    value = issued.global byte ∨ ∃ g i, ∃ op ∈ (m₂.wave g i).outstanding, op.Early .global byte value := by
  have known : m.Private h byte ∧ m.global byte = issued.global byte ∧ ∀ value, m.stale (.kept j) h byte value → value = m.global byte :=
    before.keeps (fun m' => m'.Private h byte ∧ m'.global byte = issued.global byte ∧ ∀ value, m'.stale (.kept j) h byte value → value = m'.global byte)
      ⟨found, rfl, fun value old => (none ((marks_wait launched reached h j byte value).2 old)).elim⟩
      (fun _ _ same old ⟨mine, now, kept⟩ => ⟨mine.of_same same old, by rw [same]; exact now, by rw [same, old]; exact kept⟩)
      fun m' g i op rest result known allowed silent => by
        have kept : (m'.complete g i op rest result).global byte = m'.global byte := allowed.kept silent
        refine ⟨known.1.quiet allowed silent, kept.trans known.2.1, fun value old => ?_⟩
        rw [kept]
        exact old.1.elim (known.2.2 value) (known.1.current value)
  obtain ⟨rest, result, allowed, rfl⟩ := done
  have silent : ¬(Pending.cacheControl .invalidate).WritesAt .global byte := fun ⟨_, member, _⟩ => by cases member
  have kept : (m.complete h j (.cacheControl .invalidate) rest result).global byte = m.global byte := allowed.kept silent
  have same : m₂.global byte = issued.global byte := after.global.trans (kept.trans known.2.1)
  have fresh : m₂.Private h byte ∧ ∀ value, m₂.stale .vector h byte value → value = m₂.global byte :=
    after.keeps (fun m' => m'.Private h byte ∧ ∀ value, m'.stale .vector h byte value → value = m'.global byte)
      ⟨known.1.quiet allowed silent, fun value old => (known.2.2 value (old.2.2 rfl rfl)).trans kept.symm⟩
      (fun _ _ same old ⟨mine, held⟩ => ⟨mine.of_same same old, by rw [same, old]; exact held⟩)
      fun m' g i op rest result known allowed silent => ⟨known.1.quiet allowed silent, fun value old => by
        rw [show (m'.complete g i op rest result).global byte = m'.global byte from allowed.kept silent]
        exact old.1.elim (known.2 value) (known.1.current value)⟩
  rcases seen with now | ⟨-, held | old⟩ | ⟨g, i, -, op, member, early⟩
  · exact .inl (now.trans same)
  · exact .inl ((fresh.1.current value held).trans same)
  · exact .inl ((fresh.2 value old).trans same)
  · exact .inr ⟨g, i, op, member, early⟩

theorem invalidate_expected : InvalidateExpected := by
  intro Group _ waves program start issued m m₁ m₂ h j byte launched reached settled none before done after value seen
  exact visible_acquired launched reached (settled.private h) none before done after seen

theorem old_load_expected : OldLoadExpected := by
  rintro Group _ waves program m m₁ g h i op byte other - ⟨rest, result, -, rfl⟩
  exact .inr (.inl ⟨rfl, .inr ⟨.inr (.inl rfl), fun own => other own.1, fun own => (other own).elim⟩⟩)

omit [DecidableEq Group] in
open Classical in
/-- An atomic operation may find any value that its workgroup may find, byte by byte. -/
theorem finds_any (m : Machine Group waves) (g : Group) (op : Pending) (atomic : op.isAtomic = true) (base : Memory)
    (held : ∀ byte, op.WritesAt .global byte → m.Held g byte (base byte)) :
    ∃ result, m.Allows g op result ∧ ∀ byte, op.WritesAt .global byte → m.found g op result .global byte = base byte := by
  let base' : Memory := fun byte => if op.WritesAt .global byte then base byte else m.global byte
  let found' : Space → Memory := fun space => match space with | .global => base' | .lds => m.lds g
  let result : Completion := {
    views := fun _ lane => match op with
      | .lanewise atomic => atomic.run (found' op.space) ((lanesOf (op.written op.space)).takeWhile (· ≠ lane))
      | _ => m.memory g op.space
    order := fun space => op.written space
    base := base' }
  have same (space : Space) : m.found g op result space = found' space := by
    cases space with
    | lds => rfl
    | global => simp only [found, atomic, Bool.cond_true]; rfl
  refine ⟨result, ⟨fun plain _ _ _ => ?_, ?_, fun byte => ?_, fun space => ?_⟩, fun byte writes => ?_⟩
  · cases op with
    | lanewise own => exact absurd rfl (plain own)
    | _ => exact .inl rfl
  · rintro atomic' rfl _ _
    rw [same]
  · by_cases writes : op.WritesAt .global byte
    · exact .inr ⟨writes, by simp only [result, base', writes, ite_true]; exact held byte writes⟩
    · exact .inl (by simp only [result, base', writes, ite_false])
  · cases op <;> first | exact .refl _ | cases atomic
  · rw [same]
    exact ite_eq_left writes

/-- While the store is not written back, other workgroups may find the value before it. -/
theorem old_stays {program : Program} {byte : Nat} {m m₁ m₂ : Machine Group waves} {g h : Group} {i : Fin waves} {store : Pending}
    (other : h ≠ g) (stored : m.Finishes m₁ g i store) (stores : store.StoresAt .global byte)
    (only : ∀ h value, m.dirty h byte value → h = g) (after : Undisturbed program byte m₁ m₂) :
    m₂.Private g byte ∧ ((∃ value, m₂.dirty g byte value) → m₂.stale .memory h byte (m.global byte)) := by
  have mine := stored.private stores only
  obtain ⟨rest, result, -, rfl⟩ := stored
  refine after.keeps (fun m' => m'.Private g byte ∧ ((∃ value, m'.dirty g byte value) → m'.stale .memory h byte (m.global byte)))
    ⟨mine, fun _ => .inl ⟨stores, other, .inr (.inl rfl)⟩⟩ ?_ ?_
  · rintro m' m'' same old ⟨mine, left⟩
    exact ⟨mine.of_same same old, by unfold dirty at left ⊢; rw [old]; exact left⟩
  · rintro m' h' j op rest result ⟨mine, left⟩ allowed silent
    refine ⟨mine.quiet allowed silent, ?_⟩
    rintro ⟨value, ⟨-, never, -⟩ | ⟨dirty, kept⟩⟩
    · exact (silent never.writes).elim
    · exact .inr (.inr ⟨silent, fun cleans => kept ⟨cleans.2.2.1 g value dirty, .inr cleans⟩, left ⟨value, dirty⟩⟩)

theorem old_value_expected : OldValueExpected := by
  intro Group _ waves program m m₁ m₂ g h i store op other stored fits after late atomic
  obtain ⟨result, allowed, finds⟩ := m₂.finds_any h op atomic m.global fun byte writes => by
    obtain ⟨stores, settled⟩ := fits byte writes
    exact .inr (.inl ((old_stays other stored stores (fun h' value dirty => (settled.1 h' value dirty).elim) (after byte writes)).2
      (late byte writes)))
  exact ⟨result, allowed, finds⟩

omit [DecidableEq Group] in
/-- A value that is not written back may be the one that is left. -/
theorem dirty_left (m : Machine Group waves) {g : Group} {byte : Nat} {value : BitVec 8} (dirty : m.dirty g byte value) :
    ∃ memory, m.Leaves memory ∧ memory byte = value := by
  classical
  let memory : Memory := fun b => if b = byte then value else
    if found : b / 4 = byte / 4 ∧ ∃ own, m.dirty g b own then found.2.choose else m.global b
  refine ⟨memory, fun word => ?_, ite_eq_left rfl⟩
  by_cases here : word = byte / 4
  · refine ⟨[(g, fun _ => True)], by simp, fun k small => ?_⟩
    by_cases same : 4 * word + k = byte
    · exact .inl ⟨[], _, [], rfl, trivial, by simp only [memory, same, ite_true]; exact dirty, by simp⟩
    · by_cases found : (4 * word + k) / 4 = byte / 4 ∧ ∃ own, m.dirty g (4 * word + k) own
      · refine .inl ⟨[], _, [], rfl, trivial, ?_, by simp⟩
        simp only [memory, same, ite_false, dite_eq_left found]
        exact found.2.choose_spec
      · refine .inr ⟨fun entry member _ own held => ?_, .inl ?_⟩
        · obtain rfl := List.mem_singleton.1 member
          exact found ⟨by omega, own, held⟩
        · simp only [memory, same, ite_false, dite_eq_right found]
  · refine ⟨[], nofun, fun k small => .inr ⟨nofun, .inl ?_⟩⟩
    have far : ¬(4 * word + k) / 4 = byte / 4 := by omega
    have same : ¬4 * word + k = byte := by omega
    simp only [memory, same, far, ite_false, false_and, dite_false]

theorem overwrite_expected : OverwriteExpected := by
  intro Group _ waves program m m₁ m₂ m₃ m₄ g h i j first second byte other stores stores' clean stored before stored' after
  have mine := before.private (stored.private stores fun h value dirty => (clean h value dirty).elim)
  refine ⟨fun _ ⟨value, dirty⟩ => ?_, ⟨m₄.global, m₄.leaves_global, after.global⟩, fun settled _ memory left => ?_⟩
  · have known : ∀ value, m₄.dirty g byte value → value = m₁.global byte := by
      refine after.keeps (fun m' => ∀ value, m'.dirty g byte value → value = m₁.global byte) ?_
        (fun _ _ _ old known value dirty => known value (by unfold Machine.dirty at dirty ⊢; rwa [old] at dirty)) ?_
      · obtain ⟨rest, result, -, rfl⟩ := stored'
        rintro value (⟨same, -⟩ | ⟨dirty, -⟩)
        · exact absurd same.symm other
        · exact (mine.own g value dirty).2.trans before.global
      · rintro m' g' j' op rest result known - silent value (⟨-, never, -⟩ | ⟨dirty, -⟩)
        · exact (silent never.writes).elim
        · exact known value dirty
    obtain ⟨memory, left, same⟩ := m₄.dirty_left dirty
    exact ⟨memory, left, same.trans (known value dirty)⟩
  · have mine := after.private (stored'.private stores' fun h value dirty => (settled.1 h value dirty).elim)
    rw [← after.global]
    obtain ⟨order, -, each⟩ := left (byte / 4)
    have here := each (byte % 4) (by omega)
    simp only [show 4 * (byte / 4) + byte % 4 = byte by omega] at here
    rcases here with ⟨_, h', _, -, -, dirty, -⟩ | ⟨-, now | ⟨none, old⟩⟩
    · exact (mine.own _ _ dirty).2
    · exact now
    · exact (mine.behind _ old).resolve_right fun ⟨own, dirty⟩ => none _ _ dirty

/-! ### The sample -/

theorem sample_stores : sampleStore.StoresAt .global 0 := ⟨(0, 1), by simp [sampleStore, Pending.placed, Pending.stores], by decide, by decide⟩

theorem sample_reads : sampleRead.WritesAt .global 0 := ⟨(0, 0), by simp [sampleRead, Pending.written], by decide, by decide⟩

theorem sample_done : sampleStart.Finishes sampleStored 0 0 sampleStore := ⟨_, _, sampleStart.allows_coherent 0 sampleStore, rfl⟩

theorem sample_clean (h : Fin 2) (value : BitVec 8) : ¬sampleStart.dirty h 0 value := id

theorem sample_byte : sampleStored.global 0 = 1 := by decide

/-- What an atomic operation of workgroup 1 may find is what the workgroup may find. -/
theorem found_iff (m : Machine (Fin 2) 1) (value : BitVec 8) : Found m value ↔ m.Held 1 0 value := by
  constructor
  · rintro ⟨result, allowed, rfl⟩
    have atomic : sampleRead.isAtomic = true := rfl
    simp only [found, atomic, Bool.cond_true]
    exact (allowed.base 0).elim .inl (·.2)
  · intro held
    obtain ⟨result, allowed, finds⟩ := m.finds_any 1 sampleRead rfl (fun byte => if byte = 0 then value else m.global byte) fun byte _ => by
      by_cases zero : byte = 0
      · subst zero; exact held
      · simp only [zero, ite_false]; exact .inl rfl
    exact ⟨result, allowed, (finds 0 sample_reads).trans (ite_eq_left rfl)⟩

/-- As long as the store is not written back, both values may be found. -/
theorem sample_both {m : Machine (Fin 2) 1} (same : m.global 0 = 1) (mine : m.Private 0 0) (old : m.stale .memory 1 0 0)
    (only : ∀ value, m.stale .memory 1 0 value → value = 0) (value : BitVec 8) : Found m value ↔ value = 0 ∨ value = 1 := by
  rw [found_iff]
  constructor
  · rintro (now | left | ⟨h, dirty⟩)
    · exact .inr (now.trans same)
    · exact .inl (only value left)
    · exact .inr ((mine.own h value dirty).2.trans same)
  · rintro (rfl | rfl)
    · exact .inr (.inl old)
    · exact .inl same.symm

theorem sample_stored_behind (value : BitVec 8) (old : sampleStored.stale .memory 1 0 value) : value = 0 := by
  rcases old with ⟨-, -, left | now | dirty⟩ | ⟨-, dirty⟩ | ⟨-, -, left⟩
  · exact left.elim
  · exact now
  · exact dirty.elim
  · exact dirty.elim
  · exact left.elim

theorem sample_old : sampleStored.stale .memory 1 0 0 := .inl ⟨sample_stores, by decide, .inr (.inl rfl)⟩

theorem sample_control {g : Fin 2} {kind : CacheOp} (keeps : ¬sampleStored.Cleans g 0 (.cacheControl kind) 0) (value : BitVec 8) :
    Found (sampleControl g kind) value ↔ value = 0 ∨ value = 1 := by
  have silent : ¬(Pending.cacheControl kind).WritesAt .global 0 := fun ⟨_, member, _⟩ => by cases member
  have allowed := sampleStored.allows_coherent g (.cacheControl kind)
  have mine := sample_done.private sample_stores (byte := 0) fun h value dirty => (sample_clean h value dirty).elim
  refine sample_both (m := sampleControl g kind) ((allowed.kept silent).trans sample_byte) (mine.quiet allowed silent)
    (.inr (.inr ⟨silent, keeps, sample_old⟩)) ?_ value
  rintro value (⟨stores, -⟩ | ⟨clean, -⟩ | ⟨-, -, old⟩)
  · exact (silent stores.writes).elim
  · exact (keeps clean).elim
  · exact sample_stored_behind value old

theorem sample_expected : SampleExpected := by
  have mine := sample_done.private sample_stores (byte := 0) fun h value dirty => (sample_clean h value dirty).elim
  refine ⟨sample_both sample_byte mine sample_old sample_stored_behind, fun value => ?_,
    fun g => sample_control (fun clean => by cases clean.1),
    sample_control (fun ⟨_, ⟨value, dirty⟩, _⟩ => absurd (mine.own 1 value dirty).1 (by decide))⟩
  obtain ⟨settled, same, -⟩ := write_back_expected (Fin 2) 1 (fun _ => none) sampleStart sampleStored sampleStored (sampleControl 0 .writeBack)
    (sampleControl 0 .writeBack) 0 0 0 sampleStore 0 sample_stores (fun h value dirty => (sample_clean h value dirty).elim) sample_done
    (.inl ⟨rfl, by simp [sampleStart], .start⟩) ⟨_, _, sampleStored.allows_coherent 0 _, rfl⟩ .start
  rw [found_iff]
  exact ⟨fun held => (settled.held held).trans (same.trans sample_byte), fun now => .inl (now.trans (same.trans sample_byte).symm)⟩

/-! ### Two write-backs -/

/-- What the stores and write-backs of these samples do to the caches. -/
theorem after_stale (m : Machine (Fin 2) 1) (g : Fin 2) (op : Pending) :
    (∀ h byte value, (after m g op).dirty h byte value ↔ (h = g ∧ op.StoresAt .global byte ∧ value = (after m g op).global byte) ∨
      m.dirty h byte value ∧ ¬(h = g ∧ (op.WritesAt .global byte ∨ m.Cleans g 0 op byte))) ∧
    (∀ h byte value, (after m g op).stale .memory h byte value ↔
      (op.StoresAt .global byte ∧ h ≠ g ∧ (m.stale .memory h byte value ∨ value = m.global byte ∨ m.dirty g byte value)) ∨
      (m.Cleans g 0 op byte ∧ m.dirty g byte value) ∨
      ¬op.WritesAt .global byte ∧ ¬m.Cleans g 0 op byte ∧ m.stale .memory h byte value) ∧
    ∀ h byte value, (after m g op).stale .span h byte value ↔ (h = g ∧ op.StoresAt .global byte ∧ value = BitVec.ofNat 8 op.size) ∨
      m.stale .span h byte value ∧ ¬(h = g ∧ op.StoresAt .global byte) :=
  ⟨fun _ _ _ => .rfl, fun _ _ _ => .rfl, fun _ _ _ => .rfl⟩

theorem word_at (value : Word) (byte : Nat) : (Pending.store .global [(0, value)]).StoresAt .global byte ↔ byte < 4 := by
  simp [Pending.StoresAt, Pending.placed, Pending.stores, Pending.size]

theorem word_writes (value : Word) (byte : Nat) : (Pending.store .global [(0, value)]).WritesAt .global byte ↔ byte < 4 := by
  simp [Pending.WritesAt, Pending.written, Pending.stores, Pending.size]

theorem byte_at (byte : Nat) : (Pending.nstore .global false [(1, 3)]).StoresAt .global byte ↔ byte = 1 := by
  simp [Pending.StoresAt, Pending.placed, Pending.stores, Pending.size]; omega

theorem byte_writes (byte : Nat) : (Pending.nstore .global false [(1, 3)]).WritesAt .global byte ↔ byte = 1 := by
  simp [Pending.WritesAt, Pending.written, Pending.stores, Pending.size]; omega

theorem control_at (kind : CacheOp) (byte : Nat) : ¬(Pending.cacheControl kind).StoresAt .global byte := by
  simp [Pending.StoresAt, Pending.placed, Pending.stores]

theorem control_writes (kind : CacheOp) (byte : Nat) : ¬(Pending.cacheControl kind).WritesAt .global byte := by
  simp [Pending.WritesAt, Pending.written, Pending.stores]

/-- A store does not write back, and no write-back does while both workgroups have the byte. -/
theorem shared_cleans {m : Machine (Fin 2) 1} {g : Fin 2} {op : Pending} {byte : Nat}
    (shared : (∃ a, m.dirty 0 byte a) ∧ ∃ b, m.dirty 1 byte b) : ¬m.Cleans g 0 op byte := by
  rintro ⟨-, -, alone, -⟩
  obtain ⟨⟨a, first⟩, b, second⟩ := shared
  exact absurd ((alone 0 a first).trans (alone 1 b second).symm) (by decide)

theorem global_store (m : Machine (Fin 2) 1) (g : Fin 2) (value : Word) (byte : Nat) :
    (after m g (.store .global [(0, value)])).global byte = if byte < 4 then wordByte value byte else m.global byte := by
  simp [after, complete, setWave, Pending.land, Memory.writes, Memory.write, found, Pending.isAtomic, coherent,
    Pending.arrived, Pending.written, Pending.stores]

theorem global_byte (m : Machine (Fin 2) 1) (g : Fin 2) (byte : Nat) :
    (after m g (.nstore .global false [(1, 3)])).global byte = if byte = 1 then 3 else m.global byte := by
  simp only [after, complete, setWave, Pending.land, Memory.put, found, Pending.isAtomic, coherent,
    Pending.arrived, Pending.written, Pending.stores, Pending.size]
  by_cases same : byte = 1
  · subst same; simp; decide
  · have : ¬(1 ≤ byte ∧ byte < 1 + 1) := by omega
    simp [same, this]

theorem global_control (m : Machine (Fin 2) 1) (g : Fin 2) (kind : CacheOp) (byte : Nat) :
    (after m g (.cacheControl kind)).global byte = m.global byte := by
  simp [after, complete, setWave, Pending.land, Memory.put, found, Pending.isAtomic, coherent,
    Pending.arrived, Pending.written, Pending.stores]

/-- What the caches hold for a byte that both workgroups have stored, first workgroup 1. -/
structure Twice (m : Machine (Fin 2) 1) (byte : Nat) (first last : BitVec 8) : Prop where
  one : ∀ value, m.dirty 1 byte value ↔ value = first
  zero : ∀ value, m.dirty 0 byte value ↔ value = last
  mine : ∀ value, ¬m.stale .memory 0 byte value
  other : ∀ value, m.stale .memory 1 byte value ↔ value = first
  now : m.global byte = last
  span : ∀ h value, m.stale .span h byte value ↔ value = 4

theorem twice_stored (a b : Word) {byte : Nat} (small : byte < 4) :
    Twice (after (after sampleStart 1 (.store .global [(0, a)])) 0 (.store .global [(0, b)])) byte (wordByte a byte) (wordByte b byte) := by
  have plain (g : Fin 2) (value : Word) (m : Machine (Fin 2) 1) : ¬m.Cleans g 0 (.store .global [(0, value)]) byte := fun cleans => by
    cases cleans.1
  have first := after_stale sampleStart 1 (.store .global [(0, a)])
  have second := after_stale (after sampleStart 1 (.store .global [(0, a)])) 0 (.store .global [(0, b)])
  have none : ∀ cache h value, ¬sampleStart.stale cache h byte value := fun _ _ _ => id
  have clean : ∀ h value, ¬sampleStart.dirty h byte value := fun _ _ => id
  constructor <;> intros <;>
    simp [second.1, second.2.1, second.2.2, first.1, first.2.1, first.2.2, word_at, word_writes, plain, global_store, small, none, clean, Pending.size]
  rename_i h value
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  all_goals simp

theorem Twice.control {m : Machine (Fin 2) 1} {byte : Nat} {first last : BitVec 8} (twice : Twice m byte first last) (g : Fin 2) (kind : CacheOp) :
    Twice (after m g (.cacheControl kind)) byte first last := by
  have keeps : ¬m.Cleans g 0 (.cacheControl kind) byte := shared_cleans ⟨⟨_, (twice.zero _).mpr rfl⟩, _, (twice.one _).mpr rfl⟩
  have next := after_stale m g (.cacheControl kind)
  constructor <;> intros <;>
    simp [next.1, next.2.1, next.2.2, control_at, control_writes, keeps, global_control, twice.one, twice.zero, twice.mine, twice.other, twice.now, twice.span]

theorem hidden_expected : HiddenExpected := by
  intro value
  have twice := ((twice_stored 1 2 (byte := 0) (by decide)).control 1 .writeBack).control 0 .writeBack
  have next := after_stale (after (after (after (after sampleStart 1 (.store .global [(0, 1)])) 0 (.store .global [(0, 2)])) 1
    (.cacheControl .writeBack)) 0 (.cacheControl .writeBack)) 0 (.store .global [(0, 3)])
  have plain (m : Machine (Fin 2) 1) : ¬m.Cleans 0 0 (.store .global [(0, 3)]) 0 := fun cleans => by cases cleans.1
  have bytes : wordByte 1 0 = 1 ∧ wordByte 2 0 = 2 ∧ wordByte 3 0 = 3 := by decide
  rw [found_iff]
  unfold Held sampleHidden
  simp only [next.1, next.2.1, Fin.exists_fin_two, global_store, twice.one, twice.zero, twice.other, twice.now, word_at, word_writes, plain, bytes]
  simp
  tauto

/-- Workgroup 0 then stores 3 to byte 1. -/
theorem Twice.byte_stored {m : Machine (Fin 2) 1} {byte : Nat} {first last : BitVec 8} (twice : Twice m byte first last) :
    (∀ value, (after m 0 (.nstore .global false [(1, 3)])).dirty 1 byte value ↔ value = first) ∧
    (after m 0 (.nstore .global false [(1, 3)])).global byte = (if byte = 1 then 3 else last) ∧
    (∀ value, (after m 0 (.nstore .global false [(1, 3)])).dirty 0 byte value ↔ value = if byte = 1 then 3 else last) ∧
    (∀ value, (after m 0 (.nstore .global false [(1, 3)])).stale .span 0 byte value ↔ value = if byte = 1 then 1 else 4) ∧
    ∀ value, (after m 0 (.nstore .global false [(1, 3)])).stale .span 1 byte value ↔ value = 4 := by
  have next := after_stale m 0 (.nstore .global false [(1, 3)])
  have plain : ¬m.Cleans 0 0 (.nstore .global false [(1, 3)]) byte := fun cleans => by cases cleans.1
  have size : (Pending.nstore .global false [(1, 3)]).size = 1 := rfl
  have stores := byte_at byte
  have writes := byte_writes byte
  have now := global_byte m 0 byte
  generalize Pending.nstore .global false [(1, 3)] = op at *
  by_cases middle : byte = 1 <;> simp only [middle, ite_true, ite_false, iff_true, iff_false] at stores writes now ⊢ <;>
    (try subst middle) <;>
    refine ⟨fun value => ?_, ?_, fun value => ?_, fun value => ?_, fun value => ?_⟩ <;>
    simp [next.1, next.2.2, stores, writes, now, twice.one, twice.zero, twice.now, twice.span, plain, size]

theorem mixed_expected : MixedExpected := by
  intro a b c
  have twice := fun byte (small : byte < 4) =>
    ((twice_stored 0x010101 0x020202 (byte := byte) small).control 0 .writeBack).control 1 .writeBack
  have stored := fun byte small => (twice byte small).byte_stored
  have one : ∀ byte < 4, ∀ value, sampleMixed.dirty 1 byte value ↔ value = wordByte 0x010101 byte := fun byte small => (stored byte small).1
  have global : ∀ byte < 4, sampleMixed.global byte = if byte = 1 then 3 else wordByte 0x020202 byte := fun byte small => (stored byte small).2.1
  have zero : ∀ byte < 4, ∀ value, sampleMixed.dirty 0 byte value ↔ value = sampleMixed.global byte := fun byte small value => by
    rw [global byte small]
    exact (stored byte small).2.2.1 value
  have span : ∀ byte < 4, ∀ value, sampleMixed.stale .span 0 byte value ↔ value = if byte = 1 then 1 else 4 :=
    fun byte small => (stored byte small).2.2.2.1
  have span' : ∀ byte < 4, ∀ value, sampleMixed.stale .span 1 byte value ↔ value = 4 := fun byte small => (stored byte small).2.2.2.2
  have held : ∀ h, ∀ byte < 4, ∃ value, sampleMixed.dirty h byte value := fun h byte small => by
    obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
    · exact ⟨_, (zero byte small _).mpr rfl⟩
    · exact ⟨_, (one byte small _).mpr rfl⟩
  have tied : ∀ h, sampleMixed.Tied h 0 2 ∧ sampleMixed.Tied h 2 0 := fun h => by
    obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
    · exact ⟨⟨4, (span 0 (by decide) _).mpr rfl, (span 2 (by decide) _).mpr rfl, by decide⟩,
        4, (span 2 (by decide) _).mpr rfl, (span 0 (by decide) _).mpr rfl, by decide⟩
    · exact ⟨⟨4, (span' 0 (by decide) _).mpr rfl, (span' 2 (by decide) _).mpr rfl, by decide⟩,
        4, (span' 2 (by decide) _).mpr rfl, (span' 0 (by decide) _).mpr rfl, by decide⟩
  have known : ∀ h value, (sampleMixed.dirty h 0 value → value = if h = 1 then 1 else 2) ∧
      (sampleMixed.dirty h 1 value → value = 1 ∨ value = 3) ∧ (sampleMixed.dirty h 2 value → value = if h = 1 then 1 else 2) := by
    intro h value
    obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
    · rw [zero 0 (by decide), zero 1 (by decide), zero 2 (by decide), global 0 (by decide), global 1 (by decide), global 2 (by decide)]
      exact ⟨id, .inr, id⟩
    · rw [one 0 (by decide), one 1 (by decide), one 2 (by decide)]
      exact ⟨id, .inl, id⟩
  constructor
  · rintro ⟨memory, left, rfl, rfl, rfl⟩
    obtain ⟨order, closed, each⟩ := left 0
    simp only [Nat.mul_zero, Nat.zero_add] at closed each
    -- Every entry with the byte hides the earlier ones, because both workgroups have all bytes.
    have quiet : ∀ {k}, k < 4 → ∀ {entry : Fin 2 × (Nat → Prop)}, entry.2 k → (entry.2 k → ∀ value, ¬sampleMixed.dirty entry.1 k value) → False :=
      fun small entry covers none => (held entry.1 _ small).elim (none covers)
    refine ⟨?_, ?_, ?_⟩
    · rcases each 0 (by decide) with ⟨_, last, _, -, -, dirty, -⟩ | ⟨-, now | ⟨clean, -⟩⟩
      · rw [(known _ _).1 dirty]; split <;> simp
      · rw [now, global 0 (by decide)]; exact .inr rfl
      · exact ((held 0 0 (by decide)).elim (clean 0)).elim
    · rcases each 1 (by decide) with ⟨_, last, _, -, -, dirty, -⟩ | ⟨-, now | ⟨clean, -⟩⟩
      · exact (known _ _).2.1 dirty
      · rw [now, global 1 (by decide)]; exact .inr rfl
      · exact ((held 0 1 (by decide)).elim (clean 0)).elim
    · rcases each 0 (by decide) with ⟨before, last, later, rfl, covers, dirty, none⟩ | ⟨none, now | ⟨clean, -⟩⟩
      · have covers' := closed last (by simp) 0 (by decide) 2 (by decide) (tied _).1 covers
        rcases each 2 (by decide) with ⟨before', last', later', split, covers₂, dirty', none'⟩ | ⟨none', -⟩
        · have same : last' = last := by
            by_contra other
            have covers₀ := closed last' (by rw [split]; simp) 2 (by decide) 0 (by decide) (tied _).2 covers₂
            rcases List.append_eq_append_iff.mp split with ⟨extra, rfl, rest⟩ | ⟨extra, rfl, rest⟩
            · cases extra with
              | nil => exact other (List.cons.inj rest).1.symm
              | cons first extra =>
                obtain ⟨rfl, rfl⟩ := List.cons.inj rest
                exact quiet (by decide) covers₀ (none last' (by simp))
            · cases extra with
              | nil => exact other (List.cons.inj rest).1
              | cons first extra =>
                obtain ⟨rfl, rfl⟩ := List.cons.inj rest
                exact quiet (by decide) covers' (none' last (by simp))
          subst same
          rw [(known _ _).1 dirty, (known _ _).2.2 dirty']
        · exact (quiet (by decide) covers' (none' last (by simp))).elim
      · rcases each 2 (by decide) with ⟨before', last', later', rfl, covers₂, -, -⟩ | ⟨-, now' | ⟨clean, -⟩⟩
        · have covers₀ := closed last' (by simp) 2 (by decide) 0 (by decide) (tied _).2 covers₂
          exact (quiet (by decide) covers₀ (none last' (by simp))).elim
        · rw [now, now', global 0 (by decide), global 2 (by decide)]; decide
        · exact ((held 0 2 (by decide)).elim (clean 0)).elim
      · exact ((held 0 0 (by decide)).elim (clean 0)).elim
  · rintro ⟨first, second, rfl⟩
    let memory : Memory := fun byte => if byte = 0 ∨ byte = 2 then c else if byte = 1 then b else sampleMixed.global byte
    refine ⟨memory, fun word => ?_, rfl, rfl, rfl⟩
    by_cases start : word = 0
    swap
    · refine ⟨[], nofun, fun k small => .inr ⟨nofun, .inl ?_⟩⟩
      have far : ¬(4 * word + k = 0 ∨ 4 * word + k = 2) ∧ ¬4 * word + k = 1 := by omega
      simp only [memory, far.1, far.2, ite_false]
    subst start
    -- Workgroup 1 writes the word back, and then workgroup 0 what it is to leave.
    refine ⟨[(1, fun _ => True), (0, fun k => if k = 1 then b = 3 else c = 2)], ?_, fun k small => ?_⟩
    · intro entry member j small k small' same covers
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · trivial
      · obtain ⟨size, here, there, -⟩ := same
        simp only [Nat.mul_zero, Nat.zero_add] at here there
        rw [span j small] at here
        rw [span k small'] at there
        by_cases middle : j = 1 <;> by_cases middle' : k = 1 <;> simp_all
    · simp only [Nat.mul_zero, Nat.zero_add]
      by_cases takes : if k = 1 then b = 3 else c = 2
      · refine .inl ⟨[(1, fun _ => True)], (0, _), [], rfl, takes, (zero k small _).mpr ?_, by simp⟩
        obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        all_goals simp [memory, global] at takes ⊢
        all_goals rw [takes]; try rfl
      · refine .inl ⟨[], (1, _), [_], rfl, trivial, (one k small _).mpr ?_, fun later member covers => ?_⟩
        · obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          all_goals simp [memory, global] at takes ⊢
          all_goals first | rw [first.resolve_right takes]; rfl | rw [second.resolve_right takes]; rfl | rfl
        · obtain rfl := List.mem_singleton.1 member
          exact absurd covers takes

end AMDGPU.Machine
