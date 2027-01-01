import AMDGPU.Reconstruct.Frame
import AMDGPU.Semantics.MachineBehaviour

/-!
What the L2 caches may hold for one byte, and how a completing operation changes that. Each workgroup has at most one
value that is not written back, and where no workgroup has one, all of them agree.
-/

namespace AMDGPU.Machine

variable {Group : Type} {waves : Nat}

/-- A byte that only plain stores have changed. -/
structure Tidy (m : Machine Group waves) (byte : Nat) : Prop where
  one : ∀ h a b, m.dirty h byte a → m.dirty h byte b → a = b
  /-- The store that completed last is among those that are not written back. -/
  last : ∀ h value, m.dirty h byte value → ∃ h', m.dirty h' byte (m.global byte)
  behind : ∀ value, m.behind byte value → value = m.global byte ∨ ∃ h own, m.dirty h byte own

theorem Settled.tidy {m : Machine Group waves} {byte : Nat} (settled : m.Settled byte) : m.Tidy byte :=
  ⟨fun h a _ dirty => (settled.1 h a dirty).elim, fun h a dirty => (settled.1 h a dirty).elim,
    fun value old => .inl (settled.2 value old)⟩

theorem Settled.held {m : Machine Group waves} {byte : Nat} (settled : m.Settled byte) {g : Group} {value}
    (held : m.Held g byte value) : value = m.global byte := by
  rcases held with now | old | ⟨h, dirty⟩
  · exact now
  · exact settled.2 _ ⟨g, old⟩
  · exact (settled.1 _ _ dirty).elim

theorem Settled.current {m : Machine Group waves} {byte : Nat} (settled : m.Settled byte) (g : Group) : m.Current g byte :=
  fun _ => settled.held

theorem Settled.private {m : Machine Group waves} {byte : Nat} (settled : m.Settled byte) (g : Group) : m.Private g byte :=
  ⟨fun h value dirty => (settled.1 h value dirty).elim, fun value old => settled.2 value ⟨g, old⟩, fun value old => .inl (settled.2 value old)⟩

theorem Private.current {m : Machine Group waves} {g : Group} {byte : Nat} (mine : m.Private g byte) : m.Current g byte := by
  rintro value (now | old | ⟨h, dirty⟩)
  · exact now
  · exact mine.mine value old
  · exact (mine.own h value dirty).2

theorem Settled.stays {m : Machine Group waves} {byte : Nat} (settled : m.Settled byte) {memory : Memory}
    (leaves : m.Leaves memory) : memory byte = m.global byte := by
  obtain ⟨order, -, each⟩ := leaves (byte / 4)
  have here := each (byte % 4) (by omega)
  simp only [show 4 * (byte / 4) + byte % 4 = byte by omega] at here
  rcases here with ⟨_, h, _, -, -, dirty, -⟩ | ⟨-, now | ⟨-, old⟩⟩
  · exact (settled.1 _ _ dirty).elim
  · exact now
  · exact settled.2 _ old

theorem Tidy.settled {m : Machine Group waves} {byte : Nat} (tidy : m.Tidy byte)
    (clean : ∀ h value, ¬m.dirty h byte value) : m.Settled byte :=
  ⟨clean, fun value old => (tidy.behind value old).resolve_right fun ⟨h, own, dirty⟩ => clean h own dirty⟩

/-- An atomic operation finds the current memory where every workgroup agrees on what it changes. -/
theorem Allows.found {m : Machine Group waves} {g : Group} {op : Pending} {result : Completion}
    (allowed : m.Allows g op result)
    (settled : op.isAtomic = true → ∀ byte, op.WritesAt .global byte → m.Settled byte) :
    m.found g op result = m.memory g := by
  funext space
  cases space with
  | lds => rfl
  | global =>
    cases atomic : op.isAtomic with
    | false => simp only [Machine.found, atomic, Bool.cond_false]; rfl
    | true =>
      simp only [Machine.found, atomic, Bool.cond_true]
      refine funext fun byte => (allowed.base byte).elim id fun ⟨writes, held⟩ => ?_
      exact (settled atomic byte writes).held held

theorem Finds.eq {m : Machine Group waves} {g : Group} {op : Pending} {memory : Memory} (finds : m.Finds g op memory)
    (current : ∀ byte, op.WritesAt .global byte → m.Current g byte) : memory = m.memory g op.space :=
  funext fun byte => (finds byte).elim id fun ⟨space, writes, held⟩ => by
    rw [space]; exact current byte writes _ held

theorem Allows.finds {m : Machine Group waves} {g : Group} {op : Pending} {result : Completion}
    (allowed : m.Allows g op result) : m.Finds g op (m.found g op result op.space) := by
  intro byte
  cases space : op.space with
  | lds => exact .inl rfl
  | global =>
    cases atomic : op.isAtomic with
    | false => exact .inl (by simp only [Machine.found, atomic, Bool.cond_false]; rfl)
    | true =>
      simp only [Machine.found, atomic, Bool.cond_true]
      exact (allowed.base byte).imp id fun both => ⟨trivial, both⟩

variable [DecidableEq Group]

/-- What a workgroup may find after an operation completes, it may have found before, or the operation left it. -/
theorem held_complete {m : Machine Group waves} {g : Group} {i : Fin waves} {op : Pending} {rest : Wave}
    {result : Completion} {h : Group} {byte : Nat} {value : BitVec 8}
    (held : (m.complete g i op rest result).Held h byte value) :
    m.Held h byte value ∨ value = (m.complete g i op rest result).global byte := by
  rcases held with now | old | ⟨h', now⟩
  · exact .inr now
  · rcases old with ⟨-, -, old | now | dirty⟩ | ⟨-, dirty⟩ | ⟨-, -, old⟩
    · exact .inl (.inr (.inl old))
    · exact .inl (.inl now)
    · exact .inl (.inr (.inr ⟨g, dirty⟩))
    · exact .inl (.inr (.inr ⟨g, dirty⟩))
    · exact .inl (.inr (.inl old))
  · rcases now with ⟨-, -, now⟩ | ⟨dirty, -⟩
    · exact .inr now
    · exact .inl (.inr (.inr ⟨h', dirty⟩))

/-- So no L1 cache gains a value that the workgroup could not find before. -/
theorem stale_complete {m : Machine Group waves} {g : Group} {i : Fin waves} {op : Pending} {rest : Wave}
    {result : Completion} {cache : Cache} (loads : cache = .scalar ∨ cache = .vector) {h : Group} {byte : Nat} {value : BitVec 8}
    (old : (m.complete g i op rest result).stale cache h byte value) :
    m.stale cache h byte value ∨ m.Held h byte value := by
  rcases loads with rfl | rfl
  · exact old
  · exact old.1

theorem Tidy.complete {m : Machine Group waves} {g : Group} {i : Fin waves} {op : Pending} {rest : Wave}
    {result : Completion} {byte : Nat} (tidy : m.Tidy byte)
    (settled : op.isAtomic = true → op.WritesAt .global byte → m.Settled byte)
    (same : ¬op.WritesAt .global byte → (m.complete g i op rest result).global byte = m.global byte) :
    (m.complete g i op rest result).Tidy byte := by
  have only : m.Cleans g i op byte → ∀ value, m.dirty g byte value → value = m.global byte := by
    rintro ⟨-, -, alone, -⟩ value dirty
    obtain ⟨h, last⟩ := tidy.last g value dirty
    exact tidy.one g _ _ dirty (alone h _ last ▸ last)
  by_cases stores : op.StoresAt .global byte
  · refine ⟨?_, fun _ _ _ => ⟨g, .inl ⟨rfl, stores, rfl⟩⟩, fun _ _ => .inr ⟨g, _, .inl ⟨rfl, stores, rfl⟩⟩⟩
    rintro h a b (⟨one, -, first⟩ | ⟨first, other⟩) (⟨two, -, second⟩ | ⟨second, other'⟩)
    · exact first.trans second.symm
    · exact (other' ⟨one, .inl stores.writes⟩).elim
    · exact (other ⟨two, .inl stores.writes⟩).elim
    · exact tidy.one h a b first second
  by_cases writes : op.WritesAt .global byte
  · -- Only an atomic operation writes without a store.
    have atomic : op.isAtomic = true := by
      by_contra plain
      exact stores (Pending.writes_stores (by simpa using plain) writes)
    have settled := settled atomic writes
    have clean : ∀ h value, ¬(m.complete g i op rest result).dirty h byte value := by
      rintro h value (⟨-, never, -⟩ | ⟨dirty, -⟩)
      · exact stores never
      · exact settled.1 h value dirty
    refine Settled.tidy ⟨clean, ?_⟩
    rintro value ⟨_, ⟨never, -⟩ | ⟨⟨-, ⟨own, dirty⟩, -⟩, -⟩ | ⟨never, -⟩⟩
    · exact (stores never).elim
    · exact (settled.1 _ _ dirty).elim
    · exact (never writes).elim
  have same := same writes
  by_cases cleans : m.Cleans g i op byte
  · have clean : ∀ h value, ¬(m.complete g i op rest result).dirty h byte value := by
      rintro h value (⟨-, never, -⟩ | ⟨dirty, kept⟩)
      · exact stores never
      · exact kept ⟨cleans.2.2.1 h value dirty, .inr cleans⟩
    refine Settled.tidy ⟨clean, ?_⟩
    rintro value ⟨_, ⟨never, -⟩ | ⟨-, dirty⟩ | ⟨-, never, -⟩⟩
    · exact (stores never).elim
    · exact (only cleans value dirty).trans same.symm
    · exact (never cleans).elim
  · have keeps : ∀ h value, (m.complete g i op rest result).dirty h byte value ↔ m.dirty h byte value := by
      refine fun h value => ⟨?_, fun dirty => .inr ⟨dirty, fun ⟨_, either⟩ => either.elim writes cleans⟩⟩
      rintro (⟨-, never, -⟩ | ⟨dirty, -⟩)
      · exact (stores never).elim
      · exact dirty
    refine ⟨fun h a b first second => tidy.one h a b ((keeps h a).mp first) ((keeps h b).mp second),
      fun h value dirty => ?_, ?_⟩
    · obtain ⟨h', last⟩ := tidy.last h value ((keeps h value).mp dirty)
      exact ⟨h', (keeps h' _).mpr (same ▸ last)⟩
    · rintro value ⟨_, ⟨never, -⟩ | ⟨never, -⟩ | ⟨-, -, old⟩⟩
      · exact (stores never).elim
      · exact (cleans never).elim
      · rw [same]
        exact (tidy.behind value ⟨_, old⟩).imp id fun ⟨h, own, dirty⟩ => ⟨h, own, (keeps h own).mpr dirty⟩

/-- Operations other than plain stores keep a byte that every workgroup finds. -/
theorem Settled.complete {m : Machine Group waves} {g : Group} {i : Fin waves} {op : Pending} {rest : Wave}
    {result : Completion} {byte : Nat} (settled : m.Settled byte) (allowed : m.Allows g op result)
    (plain : ¬op.StoresAt .global byte) : (m.complete g i op rest result).Settled byte := by
  refine ⟨?_, ?_⟩
  · rintro h value (⟨-, stores, -⟩ | ⟨dirty, -⟩)
    · exact plain stores
    · exact settled.1 h value dirty
  · rintro value ⟨_, ⟨stores, -⟩ | ⟨-, dirty⟩ | ⟨silent, -, old⟩⟩
    · exact (plain stores).elim
    · exact (settled.1 _ _ dirty).elim
    · exact (settled.2 value ⟨_, old⟩).trans (allowed.kept silent).symm

/-- So do steps without a plain store to the byte. -/
theorem Settled.step {program : Program} {m m' : Machine Group waves} {byte : Nat} (settled : m.Settled byte)
    (step : m.Step program m') (plain : ∀ h j, ∀ op ∈ (m.wave h j).outstanding, ¬op.StoresAt .global byte) : m'.Settled byte := by
  cases step with
  | issue | release => exact settled
  | completeVm h j head allowed => exact settled.complete allowed (plain h j _ (by simp [Wave.outstanding, head]))
  | completeLgkm h j split _ allowed | completeFlat h j split allowed =>
    exact settled.complete allowed (plain h j _ (by simp [Wave.outstanding, split]))

/-- The operations of a workgroup keep the bytes that only it stores to. -/
theorem Private.complete {m : Machine Group waves} {g : Group} {i : Fin waves} {op : Pending} {rest : Wave}
    {result : Completion} {byte : Nat} (mine : m.Private g byte) (allowed : m.Allows g op result) :
    (m.complete g i op rest result).Private g byte := by
  have cleaned : ∀ value, m.Cleans g i op byte → m.dirty g byte value → value = (m.complete g i op rest result).global byte := by
    intro value cleans dirty
    have silent : ¬op.WritesAt .global byte := by
      have action := cleans.1
      subst action
      rintro ⟨_, member, _⟩
      cases member
    exact (mine.own g value dirty).2.trans (allowed.kept silent).symm
  refine ⟨?_, ?_, ?_⟩
  · rintro h value (⟨same, -, now⟩ | ⟨dirty, kept⟩)
    · exact ⟨same, now⟩
    · obtain ⟨same, now⟩ := mine.own h value dirty
      exact ⟨same, now.trans (allowed.kept fun writes => kept ⟨same, .inl writes⟩).symm⟩
  · rintro value (⟨-, other, -⟩ | ⟨cleans, dirty⟩ | ⟨silent, -, old⟩)
    · exact absurd rfl other
    · exact cleaned value cleans dirty
    · exact (mine.mine value old).trans (allowed.kept silent).symm
  · rintro value ⟨_, ⟨stores, -⟩ | ⟨cleans, dirty⟩ | ⟨silent, dirty, old⟩⟩
    · exact .inr ⟨_, .inl ⟨rfl, stores, rfl⟩⟩
    · exact .inl (cleaned value cleans dirty)
    · rw [show (m.complete g i op rest result).global byte = m.global byte from allowed.kept silent]
      refine (mine.behind value ⟨_, old⟩).imp id fun ⟨own, held⟩ => ⟨own, .inr ⟨held, fun ⟨_, either⟩ => either.elim silent dirty⟩⟩

theorem left_expected : LeftExpected := by
  intro Group _ waves program start m reachable byte settled memory leaves changed
  by_contra quiet
  suffices keeps : m.Settled byte ∧ m.global byte = start.global byte from
    changed ((keeps.1.stays leaves).trans keeps.2)
  clear leaves changed
  induction reachable with
  | start => exact ⟨settled, rfl⟩
  | @step m m' before step ih =>
    obtain ⟨settled, same⟩ := ih
    have landed : ∀ {g i op rest result}, op ∈ (m.wave g i).outstanding → m.Allows g op result →
        (m.complete g i op rest result).Settled byte ∧
          (m.complete g i op rest result).global byte = start.global byte := by
      intro g i op rest result member chosen
      have silent : ¬op.WritesAt .global byte := fun writes => quiet ⟨m, before, g, i, op, member, writes⟩
      have keeps := chosen.kept silent
      refine ⟨⟨?_, ?_⟩, keeps.trans same⟩
      · rintro h value (⟨-, stores, -⟩ | ⟨dirty, -⟩)
        · exact silent stores.writes
        · exact settled.1 h value dirty
      · rintro value ⟨_, ⟨stores, -⟩ | ⟨-, dirty⟩ | ⟨-, -, old⟩⟩
        · exact (silent stores.writes).elim
        · exact (settled.1 _ _ dirty).elim
        · exact (settled.2 value ⟨_, old⟩).trans keeps.symm
    cases step with
    | issue | release => exact ⟨settled, same⟩
    | completeVm g i head chosen => exact landed (by simp [Wave.outstanding, head]) chosen
    | completeLgkm g i split _ chosen | completeFlat g i split chosen =>
      exact landed (by simp [Wave.outstanding, split]) chosen

/-- Bytes that the launch does not allow writing keep their value, in whatever order the caches are written back. -/
theorem kept_of_no_fault {program : Program} {access : Access} {start m : Machine Group waves}
    (launched : start.Launched)
    (no_fault : ∀ m, Reachable program start m → ∀ g i, ¬(m.wave g i).Faulty program access)
    (reachable : Reachable program start m) {memory : Memory} (leaves : m.Leaves memory) {byte : Nat}
    (denied : ¬access.writable byte) : memory byte = start.global byte := by
  by_contra changed
  obtain ⟨before, reached, g, i, op, member, entry, inside, low, high⟩ :=
    left_expected _ _ _ _ _ reachable byte (settled_of_stale launched.stale byte) memory leaves changed
  refine denied ?_
  have := ((footprint_of_no_fault launched no_fault reached g i op member).2.1 entry inside).2 (byte - entry.1) (by omega)
  rwa [Nat.add_sub_cancel' low] at this

theorem frame_expected : FrameExpected := by
  intro Group _ waves program access start m final bound launched correct reachable
  have keeps := fun m => frame_of_no_fault (m := m) launched correct.no_fault
  obtain ⟨last, later, done⟩ := correct.finishes .start
  refine ⟨fun byte denied => ⟨(keeps m reachable).1 byte denied, ?_, fun memory left =>
    kept_of_no_fault launched correct.no_fault reachable left denied⟩, (keeps m reachable).2⟩
  rw [← correct.result last later done]
  exact (keeps last later).1 byte denied

end AMDGPU.Machine
