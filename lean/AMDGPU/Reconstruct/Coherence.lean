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
  rcases held with now | ⟨-, old⟩ | ⟨h, dirty⟩
  · exact now
  · exact settled.2 _ old
  · exact (settled.1 _ _ dirty).elim

theorem Settled.stays {m : Machine Group waves} {byte : Nat} (settled : m.Settled byte) {memory : Memory}
    (leaves : m.Leaves memory) : memory byte = m.global byte := by
  obtain ⟨order, each⟩ := leaves (byte / 4)
  have here := each (byte % 4) (by omega)
  simp only [show 4 * (byte / 4) + byte % 4 = byte by omega] at here
  rcases here with ⟨_, h, _, -, dirty, -⟩ | ⟨-, now | ⟨-, old⟩⟩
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
    (settled : ∀ byte, op.WritesAt .global byte → m.Settled byte) : memory = m.memory g op.space :=
  funext fun byte => (finds byte).elim id fun ⟨space, writes, held⟩ => by
    rw [space]; exact (settled byte writes).held held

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
  rcases held with now | ⟨clean, old⟩ | ⟨h', now⟩
  · exact .inr now
  · obtain ⟨_, old⟩ := old
    rcases old with ⟨stores, old | now | dirty⟩ | ⟨-, dirty⟩ | ⟨quiet, still, old⟩
    · refine .inl (.inr (.inl ⟨fun own dirty => ?_, old⟩))
      by_cases same : h = g
      · exact clean _ (.inl ⟨same, stores, rfl⟩)
      · exact clean own (.inr ⟨dirty, fun both => same both.1⟩)
    · exact .inl (.inl now)
    · exact .inl (.inr (.inr ⟨g, dirty⟩))
    · exact .inl (.inr (.inr ⟨g, dirty⟩))
    · refine .inl (.inr (.inl ⟨fun own dirty => ?_, old⟩))
      exact clean own (.inr ⟨dirty, fun ⟨_, either⟩ => either.elim quiet still⟩)
  · rcases now with ⟨-, -, now⟩ | ⟨dirty, -⟩
    · exact .inr now
    · exact .inl (.inr (.inr ⟨h', dirty⟩))

/-- So no cache gains a value that the workgroup could not find before, except the one that the operation left. -/
theorem stale_complete {m : Machine Group waves} {g : Group} {i : Fin waves} {op : Pending} {rest : Wave}
    {result : Completion} {cache : Cache} {h : Group} {byte : Nat} {value : BitVec 8}
    (old : (m.complete g i op rest result).stale cache h byte value) :
    (m.stale cache h byte value ∨ m.Held h byte value) ∨ m.behind byte value ∨ (∃ h', m.dirty h' byte value) ∨
      value = (m.complete g i op rest result).global byte := by
  cases cache with
  | scalar | vector => exact .inl old.1
  | l2 =>
    rcases old with ⟨-, -, now⟩ | ⟨dirty, -⟩
    · exact .inr (.inr (.inr now))
    · exact .inl (.inl dirty)
  | memory =>
    rcases old with ⟨-, old | now | dirty⟩ | ⟨-, dirty⟩ | ⟨-, -, old⟩
    · exact .inr (.inl old)
    · exact .inl (.inr (.inl now))
    · exact .inr (.inr (.inl ⟨g, dirty⟩))
    · exact .inr (.inr (.inl ⟨g, dirty⟩))
    · exact .inr (.inl old)

theorem Tidy.complete {m : Machine Group waves} {g : Group} {i : Fin waves} {op : Pending} {rest : Wave}
    {result : Completion} {byte : Nat} (tidy : m.Tidy byte)
    (settled : op.isAtomic = true → op.WritesAt .global byte → m.Settled byte)
    (same : ¬op.WritesAt .global byte → (m.complete g i op rest result).global byte = m.global byte) :
    (m.complete g i op rest result).Tidy byte := by
  have only : m.Cleans g op byte → ∀ value, m.dirty g byte value → value = m.global byte := by
    rintro ⟨-, -, alone⟩ value dirty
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
  by_cases cleans : m.Cleans g op byte
  · have clean : ∀ h value, ¬(m.complete g i op rest result).dirty h byte value := by
      rintro h value (⟨-, never, -⟩ | ⟨dirty, kept⟩)
      · exact stores never
      · exact kept ⟨cleans.2.2 h value dirty, .inr cleans⟩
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
        exact (tidy.behind value old).imp id fun ⟨h, own, dirty⟩ => ⟨h, own, (keeps h own).mpr dirty⟩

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
        · exact (settled.2 value old).trans keeps.symm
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

end AMDGPU.Machine
