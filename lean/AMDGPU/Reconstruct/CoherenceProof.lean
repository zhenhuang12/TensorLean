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
  have cleans : ¬m.Cleans h op byte := fun ⟨_, ⟨value, dirty⟩, _⟩ => same (mine.own h value dirty).1
  have kept : (m.complete h i op rest result).global byte = m.global byte := allowed.kept silent
  refine ⟨?_, ?_⟩
  · rintro h' value (⟨-, stores, -⟩ | ⟨dirty, -⟩)
    · exact (silent stores.writes).elim
    · rw [kept]; exact mine.own h' value dirty
  · rintro value ⟨_, ⟨stores, -⟩ | ⟨clean, -⟩ | ⟨-, -, old⟩⟩
    · exact (silent stores.writes).elim
    · exact (cleans clean).elim
    · rw [kept]
      exact (mine.behind value old).imp id fun ⟨own, dirty⟩ => ⟨own, .inr ⟨dirty, fun ⟨_, either⟩ => either.elim silent cleans⟩⟩

theorem Undisturbed.private {program : Program} {byte : Nat} {start last : Machine Group waves} (run : Undisturbed program byte start last)
    {g : Group} (mine : start.Private g byte) : last.Private g byte :=
  run.keeps (fun m => m.Private g byte) mine
    (fun m m' same old h => ⟨fun h' value dirty => by rw [same]; exact h.own h' value (by unfold Machine.dirty at dirty ⊢; rwa [old] at dirty),
      fun value left => by
        rw [same]
        refine (h.behind value (by unfold behind at left ⊢; rwa [old] at left)).imp id fun ⟨own, dirty⟩ => ⟨own, ?_⟩
        unfold Machine.dirty at dirty ⊢; rwa [old]⟩)
    fun _ _ _ _ _ _ h allowed silent => h.quiet allowed silent

/-- After its store only the storing workgroup has the byte in its L2 cache, if no other had it before. -/
theorem Finishes.private {m m' : Machine Group waves} {g : Group} {i : Fin waves} {store : Pending} {byte : Nat}
    (stored : m.Finishes m' g i store) (stores : store.StoresAt .global byte) (only : ∀ h value, m.dirty h byte value → h = g) :
    m'.Private g byte := by
  obtain ⟨rest, result, -, rfl⟩ := stored
  refine ⟨?_, fun _ _ => .inr ⟨_, .inl ⟨rfl, stores, rfl⟩⟩⟩
  rintro h value (⟨same, -, now⟩ | ⟨dirty, kept⟩)
  · exact ⟨same, now⟩
  · exact (kept ⟨only h value dirty, .inl stores.writes⟩).elim

omit [DecidableEq Group] in
theorem Allows.current {m : Machine Group waves} {g : Group} {op : Pending} {result : Completion} {byte : Nat} (allowed : m.Allows g op result)
    (current : m.Current g byte) : m.found g op result .global byte = m.global byte := by
  cases atomic : op.isAtomic with
  | false => simp only [Machine.found, atomic, Bool.cond_false]
  | true =>
    simp only [Machine.found, atomic, Bool.cond_true]
    exact (allowed.base byte).elim id fun h => current _ h.2

theorem write_back_expected : WriteBackExpected := by
  intro Group _ waves program m m₁ m₂ m₃ m₄ g i j store byte stores only stored before back after
  have mine := before.private (stored.private stores only)
  obtain ⟨rest, result, allowed, rfl⟩ := back
  have silent : ¬(Pending.cacheControl .writeBack).WritesAt .global byte := fun ⟨_, member, _⟩ => by cases member
  have mine' : (m₂.complete g j (.cacheControl .writeBack) rest result).Private g byte := mine.quiet allowed silent
  have clean : ∀ h value, ¬(m₂.complete g j (.cacheControl .writeBack) rest result).dirty h byte value := by
    rintro h value (⟨-, never, -⟩ | ⟨dirty, kept⟩)
    · exact silent never.writes
    · obtain ⟨rfl, -⟩ := mine.own h value dirty
      exact kept ⟨rfl, .inr ⟨rfl, ⟨value, dirty⟩, fun h value dirty => (mine.own h value dirty).1⟩⟩
  have settled := after.settled ⟨clean, fun value old => (mine'.behind value old).resolve_right fun ⟨own, dirty⟩ => clean g own dirty⟩
  have same : m₄.global byte = m₁.global byte := after.global.trans ((allowed.kept silent).trans before.global)
  exact ⟨settled, same, fun h op result allowed => (allowed.current (settled.current h)).trans same⟩

theorem own_atomic_expected : OwnAtomicExpected := by
  intro Group _ waves program m m₁ m₂ g i store byte stores only stored before op result allowed
  exact (allowed.current (before.private (stored.private stores only)).current).trans before.global

theorem invalidate_expected : InvalidateExpected := by
  intro Group _ waves program m m₁ m₂ h j byte settled done after value seen
  obtain ⟨rest, result, allowed, rfl⟩ := done
  have silent : ¬(Pending.cacheControl .invalidate).WritesAt .global byte := fun ⟨_, member, _⟩ => by cases member
  have settled' := settled.complete (i := j) (rest := rest) allowed fun stores => silent stores.writes
  have same : m₂.global byte = m.global byte := after.global.trans (allowed.kept silent)
  have fresh : m₂.Settled byte ∧ ∀ value, m₂.stale .vector h byte value → value = m₂.global byte :=
    after.keeps (fun m' => m'.Settled byte ∧ ∀ value, m'.stale .vector h byte value → value = m'.global byte)
      ⟨settled', fun value old => (old.2 ⟨rfl, rfl, .inr rfl⟩).elim⟩
      (fun _ _ same old h => by unfold Settled dirty behind at h ⊢; rw [same, old]; exact h)
      fun m' g i op rest result known allowed silent => ⟨known.1.complete allowed fun stores => silent stores.writes, fun value old => by
        rw [show (m'.complete g i op rest result).global byte = m'.global byte from allowed.kept silent]
        exact old.1.elim (known.2 value) known.1.held⟩
  rcases seen with now | ⟨-, held | old⟩ | ⟨g, i, -, op, member, early⟩
  · exact .inl (now.trans same)
  · exact .inl ((fresh.1.held held).trans same)
  · exact .inl ((fresh.2 value old).trans same)
  · exact .inr ⟨g, i, op, member, early⟩

theorem old_load_expected : OldLoadExpected := by
  rintro Group _ waves program m m₁ g h i op byte other - ⟨rest, result, -, rfl⟩
  exact .inr (.inl ⟨rfl, .inr ⟨.inr (.inl rfl), fun own => other own.2.1⟩⟩)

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

/-- While the store is not written back, the value before it stays behind the cache. -/
theorem old_stays {program : Program} {byte : Nat} {m m₁ m₂ : Machine Group waves} {g : Group} {i : Fin waves} {store : Pending}
    (stored : m.Finishes m₁ g i store) (stores : store.StoresAt .global byte) (only : ∀ h value, m.dirty h byte value → h = g)
    (after : Undisturbed program byte m₁ m₂) : m₂.Private g byte ∧ ((∃ value, m₂.dirty g byte value) → m₂.behind byte (m.global byte)) := by
  have mine := stored.private stores only
  obtain ⟨rest, result, -, rfl⟩ := stored
  refine after.keeps (fun m' => m'.Private g byte ∧ ((∃ value, m'.dirty g byte value) → m'.behind byte (m.global byte)))
    ⟨mine, fun _ => ⟨g, .inl ⟨stores, .inr (.inl rfl)⟩⟩⟩ ?_ ?_
  · rintro m' m'' same old ⟨mine, left⟩
    unfold dirty behind at left ⊢
    refine ⟨⟨fun h value now => ?_, fun value now => ?_⟩, by rw [old]; exact left⟩
    · rw [same]; exact mine.own h value (by unfold dirty at now ⊢; rwa [old] at now)
    · rw [same]; unfold dirty; rw [old]; exact mine.behind value (by unfold behind at now ⊢; rwa [old] at now)
  · rintro m' h j op rest result ⟨mine, left⟩ allowed silent
    refine ⟨mine.quiet allowed silent, ?_⟩
    rintro ⟨value, ⟨-, never, -⟩ | ⟨dirty, kept⟩⟩
    · exact (silent never.writes).elim
    · refine ⟨g, .inr (.inr ⟨silent, fun cleans => kept ⟨cleans.2.2 g value dirty, .inr ?_⟩, left ⟨value, dirty⟩⟩)⟩
      exact cleans

theorem old_value_expected : OldValueExpected := by
  intro Group _ waves program m m₁ m₂ g h i store op other stored fits after late atomic
  obtain ⟨result, allowed, finds⟩ := m₂.finds_any h op atomic m.global fun byte writes => by
    obtain ⟨stores, settled⟩ := fits byte writes
    obtain ⟨mine, left⟩ := old_stays stored stores (fun h' value dirty => (settled.1 h' value dirty).elim) (after byte writes)
    exact .inr (.inl ⟨fun own dirty => other (mine.own h own dirty).1, left (late byte writes)⟩)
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
  · refine ⟨[g], fun k small => ?_⟩
    by_cases same : 4 * word + k = byte
    · exact .inl ⟨[], g, [], rfl, by simp only [memory, same, ite_true]; exact dirty, by simp⟩
    · by_cases found : (4 * word + k) / 4 = byte / 4 ∧ ∃ own, m.dirty g (4 * word + k) own
      · refine .inl ⟨[], g, [], rfl, ?_, by simp⟩
        simp only [memory, same, ite_false, dite_eq_left found]
        exact found.2.choose_spec
      · refine .inr ⟨fun h member own held => ?_, .inl ?_⟩
        · obtain rfl := List.mem_singleton.1 member
          exact found ⟨by omega, own, held⟩
        · simp only [memory, same, ite_false, dite_eq_right found]
  · refine ⟨[], fun k small => .inr ⟨nofun, .inl ?_⟩⟩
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
    obtain ⟨order, each⟩ := left (byte / 4)
    have here := each (byte % 4) (by omega)
    simp only [show 4 * (byte / 4) + byte % 4 = byte by omega] at here
    rcases here with ⟨_, h', _, -, dirty, -⟩ | ⟨-, now | ⟨none, old⟩⟩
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
theorem sample_both {m : Machine (Fin 2) 1} (same : m.global 0 = 1) (mine : m.Private 0 0) (late : ∃ value, m.dirty 0 0 value)
    (old : m.behind 0 0) (only : ∀ value, m.behind 0 value → value = 0 ∨ value = 1) (value : BitVec 8) : Found m value ↔ value = 0 ∨ value = 1 := by
  rw [found_iff]
  constructor
  · rintro (now | ⟨-, left⟩ | ⟨h, dirty⟩)
    · exact .inr (now.trans same)
    · exact only value left
    · exact .inr ((mine.own h value dirty).2.trans same)
  · rintro (rfl | rfl)
    · exact .inr (.inl ⟨fun own dirty => absurd (mine.own 1 own dirty).1 (by decide), old⟩)
    · exact .inl same.symm

theorem sample_stored_behind (value : BitVec 8) (old : sampleStored.behind 0 value) : value = 0 := by
  obtain ⟨_, ⟨-, left | now | dirty⟩ | ⟨-, dirty⟩ | ⟨-, -, left⟩⟩ := old
  · exact left.elim fun _ => False.elim
  · exact now
  · exact dirty.elim
  · exact dirty.elim
  · exact left.elim fun _ => False.elim

theorem sample_control {g : Fin 2} {kind : CacheOp} (keeps : ¬sampleStored.Cleans g (.cacheControl kind) 0) (value : BitVec 8) :
    Found (sampleControl g kind) value ↔ value = 0 ∨ value = 1 := by
  have silent : ¬(Pending.cacheControl kind).WritesAt .global 0 := fun ⟨_, member, _⟩ => by cases member
  have allowed := sampleStored.allows_coherent g (.cacheControl kind)
  have mine := sample_done.private sample_stores (byte := 0) fun h value dirty => (sample_clean h value dirty).elim
  refine sample_both (m := sampleControl g kind) ((allowed.kept silent).trans sample_byte) (mine.quiet allowed silent) ⟨_, .inr ⟨.inl ⟨rfl, sample_stores, rfl⟩, ?_⟩⟩
    ⟨0, .inr (.inr ⟨silent, keeps, 0, .inl ⟨sample_stores, .inr (.inl rfl)⟩⟩)⟩ ?_ value
  · exact fun ⟨_, either⟩ => either.elim silent keeps
  · rintro value ⟨_, ⟨stores, -⟩ | ⟨clean, -⟩ | ⟨-, -, old⟩⟩
    · exact (silent stores.writes).elim
    · exact (keeps clean).elim
    · exact .inl (sample_stored_behind value old)

theorem sample_expected : SampleExpected := by
  have mine := sample_done.private sample_stores (byte := 0) fun h value dirty => (sample_clean h value dirty).elim
  refine ⟨sample_both sample_byte mine ⟨_, .inl ⟨rfl, sample_stores, rfl⟩⟩ ⟨0, .inl ⟨sample_stores, .inr (.inl rfl)⟩⟩
    fun value old => .inl (sample_stored_behind value old), fun value => ?_, fun g => sample_control (fun clean => by cases clean.1),
    sample_control (fun ⟨_, ⟨value, dirty⟩, _⟩ => absurd (mine.own 1 value dirty).1 (by decide))⟩
  obtain ⟨settled, same, -⟩ := write_back_expected (Fin 2) 1 (fun _ => none) sampleStart sampleStored sampleStored (sampleControl 0 .writeBack)
    (sampleControl 0 .writeBack) 0 0 0 sampleStore 0 sample_stores (fun h value dirty => (sample_clean h value dirty).elim) sample_done .start
    ⟨_, _, sampleStored.allows_coherent 0 _, rfl⟩ .start
  rw [found_iff]
  exact ⟨fun held => (settled.held held).trans (same.trans sample_byte), fun now => .inl (now.trans (same.trans sample_byte).symm)⟩

end AMDGPU.Machine
