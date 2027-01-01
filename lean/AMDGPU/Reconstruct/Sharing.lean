import AMDGPU.Reconstruct.CoherenceProof
import AMDGPU.Semantics.SharingSpec
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Nat.Pairing

/-! Proofs of the statements in `SharingSpec`. -/

namespace AMDGPU

/-- An operation may only show a value early where it writes. -/
theorem Pending.Early.writesAt {op : Pending} {space : Space} {byte : Nat} {value : BitVec 8} (early : op.Early space byte value) :
    op.WritesAt space byte := by
  rcases early with ⟨entry, stored, k, small, rfl, -⟩ | ⟨-, writes⟩
  · refine ⟨entry, ?_, Nat.le_add_right _ _, by omega⟩
    cases op <;> first | exact stored | simp [Pending.stores] at stored
  · exact writes

end AMDGPU

namespace AMDGPU.Machine

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program}

omit [DecidableEq Group] in
/-- The caches of one workgroup can only leave its last value. -/
theorem Private.leaves {m : Machine Group waves} {g : Group} {byte : Nat} (mine : m.Private g byte) {memory : Memory}
    (left : m.Leaves memory) : memory byte = m.global byte := by
  obtain ⟨order, -, each⟩ := left (byte / 4)
  have here := each (byte % 4) (by omega)
  simp only [show 4 * (byte / 4) + byte % 4 = byte by omega] at here
  rcases here with ⟨_, h', _, -, -, dirty, -⟩ | ⟨-, now | ⟨none, old⟩⟩
  · exact (mine.own _ _ dirty).2
  · exact now
  · exact (mine.behind _ old).resolve_right fun ⟨own, dirty⟩ => none _ _ dirty

theorem Reachable.trans' {a b c : Machine Group waves} (first : Reachable program a b) (second : Reachable program b c) :
    Reachable program a c := by
  induction second with
  | start => exact first
  | step _ step ih => exact ih.step step

/-- One step, for what an operation that completes in it may do. -/
theorem Step.keeps_private {m m' : Machine Group waves} {g : Group} {byte : Nat} (step : m.Step program m') (mine : m.Private g byte)
    (others : ∀ h i, h ≠ g → ∀ op ∈ (m.wave h i).outstanding, ¬op.WritesAt .global byte) : m'.Private g byte := by
  have landed {h i op rest result} (member : op ∈ (m.wave h i).outstanding) (allowed : m.Allows h op result) :
      (m.complete h i op rest result).Private g byte := by
    by_cases same : h = g
    · subst same; exact mine.complete allowed
    · exact mine.quiet allowed (others h i same op member)
  cases step with
  | issue | release => exact mine.of_same rfl rfl
  | completeVm h i head allowed => exact landed (by simp [Wave.outstanding, head]) allowed
  | completeLgkm h i split _ allowed | completeFlat h i split allowed => exact landed (by simp [Wave.outstanding, split]) allowed

theorem one_group_expected : OneGroupExpected := by
  intro Group _ waves program start m g byte mine reached others
  suffices keeps : m.Private g byte from ⟨keeps, fun _ => keeps.leaves⟩
  induction reached with
  | start => exact mine
  | @step m m' before step ih =>
    exact step.keeps_private (ih fun seen first second => others seen first (second.step step))
      (others m before (.step .start step))

theorem release_acquire_expected : ReleaseAcquireExpected := by
  rintro Group _ waves program m m₁ g byte ⟨⟨start, launched, reached⟩, mine, j, before, none, first, after, back, second⟩
  obtain ⟨settled, same⟩ := (first.private mine).written_back
    (first.covers fun value old => none ((marks_wait launched reached g j byte value).1 old)) back
  have settled := second.settled settled
  have same := second.global.trans (same.trans first.global)
  refine ⟨settled, same, fun memory left => (settled.stays left).trans same, fun h op result allowed => (allowed.current (settled.current h)).trans same, ?_⟩
  rintro m₂ h ⟨⟨start', launched', reached'⟩, j', before', none', first', after', done, second'⟩ value seen
  rw [← same]
  exact visible_acquired launched' reached' (settled.private h) none' first' done second' seen

theorem sample_shared_expected : SampleSharedExpected := by
  have mine := sample_done.private sample_stores (byte := 0) fun h value dirty => (sample_clean h value dirty).elim
  obtain ⟨settled, same⟩ := mine.written_back (j := 0) (fun value old => (old.2.1 rfl sample_stores).elim (· rfl) (by simp [sampleStart]))
    (m' := sampleControl 0 .writeBack) ⟨_, _, sampleStored.allows_coherent 0 _, rfl⟩
  have now : (sampleControl 0 .writeBack).global 0 = 1 := same.trans sample_byte
  have silent (kind : CacheOp) : ¬(Pending.cacheControl kind).WritesAt .global 0 := control_writes kind 0
  have allowed := (sampleControl 0 .writeBack).allows_coherent 1 (.cacheControl .invalidate)
  have settled' := settled.complete (i := 0) (rest := (sampleControl 0 .writeBack).wave 1 0) allowed (control_at .invalidate 0)
  have now' : (after (sampleControl 0 .writeBack) 1 (.cacheControl .invalidate)).global 0 = 1 := (allowed.kept (silent _)).trans now
  have held (value : BitVec 8) (found : (sampleControl 0 .writeBack).Held 1 0 value) : value = 1 := (settled.held found).trans now
  have idle (m : Machine (Fin 2) 1) (none : ∀ h j, (m.wave h j).outstanding = []) (cache : Cache) (value : BitVec 8) :
      m.Visible 1 cache .global 0 value ↔ m.Held 1 0 value ∨ m.stale cache 1 0 value := by
    constructor
    · rintro (now | ⟨-, seen⟩ | ⟨h, j, -, op, member, -⟩)
      · exact .inl (.inl now)
      · exact seen
      · rw [none] at member; cases member
    · exact fun seen => .inr (.inl ⟨rfl, seen⟩)
  have waves₀ : ∀ h j, ((sampleControl 0 .writeBack).wave h j).outstanding = [] := by decide
  have waves₁ : ∀ h j, ((after (sampleControl 0 .writeBack) 1 (.cacheControl .invalidate)).wave h j).outstanding = [] := by decide
  have old : sampleStored.stale .vector 1 0 0 := ⟨.inr (.inl rfl), fun own => absurd own.1 (by decide), nofun⟩
  refine ⟨fun value => ?_, fun value => ?_, ?_⟩
  · rw [idle _ waves₀]
    constructor
    · rintro (found | ⟨before, -⟩)
      · exact .inr (held value found)
      · rcases before with ⟨before, -⟩ | before
        · rcases before with none | found
          · exact none.elim
          · exact .inl (found.elim id fun found => found.elim False.elim fun ⟨_, dirty⟩ => dirty.elim)
        · exact (sample_both sample_byte mine sample_old sample_stored_behind value).1 ((found_iff _ _).2 before)
    · rintro (rfl | rfl)
      · exact .inr ⟨.inl old, fun own => absurd own.1 (by decide), nofun⟩
      · exact .inl (.inl now.symm)
  · rw [idle _ waves₁]
    constructor
    · rintro (found | ⟨-, -, kept⟩)
      · exact (settled'.held found).trans now'
      · obtain ⟨-, -, j, -, member⟩ := kept rfl rfl
        change _ ∈ (sampleStart.wave 1 j).outstanding at member
        cases member
    · exact fun same => .inl (.inl (same.trans now'.symm))
  · rintro memory (left | left)
    · exact (mine.leaves left).trans sample_byte
    · exact (settled'.stays left).trans now'

theorem fair_run_expected : FairRunExpected := by
  classical
  intro Group _ _ waves program start
  let key : Agent Group waves → Group × Nat × Nat × Nat := fun agent => match agent with
    | .issue g i => (g, i, 0, 0) | .vm g i => (g, i, 1, 0) | .lgkm g i position => (g, i, 2, position)
    | .flat g i position => (g, i, 3, position) | .barrier g => (g, 0, 4, 0)
  have : Countable (Agent Group waves) := Function.Injective.countable (f := key) fun a b same => by
    cases a <;> cases b <;> simp [key, Fin.val_inj] at same ⊢ <;> tauto
  obtain ⟨code, separate⟩ := exists_injective_nat (Agent Group waves)
  -- At step `n` the agent with the number `(Nat.unpair n).2` acts if it can. Every agent gets infinitely many turns.
  let next (n : Nat) (m : Machine Group waves) : Machine Group waves :=
    if able : ∃ agent m', code agent = (Nat.unpair n).2 ∧ Agent.Acts program m m' agent then able.choose_spec.choose else m
  let run : Nat → Machine Group waves := Nat.rec start next
  have turn (n : Nat) : run (n + 1) = next n (run n) := rfl
  refine ⟨run, rfl, fun k => ?_, fun agent from' able => ?_⟩
  · rw [turn]
    by_cases able : ∃ agent m', code agent = (Nat.unpair k).2 ∧ Agent.Acts program (run k) m' agent
    · simp only [next, dite_eq_left able]
      exact .inr ((agent_expected _ _ _ _ _).mpr ⟨_, able.choose_spec.choose_spec.2⟩)
    · exact .inl (by simp only [next, dite_eq_right able])
  · let k := Nat.pair from' (code agent)
    have mine : (Nat.unpair k).2 = code agent := by simp [k]
    have late : from' ≤ k := Nat.left_le_pair _ _
    obtain ⟨m', acts⟩ := able k late
    have able' : ∃ agent m', code agent = (Nat.unpair k).2 ∧ Agent.Acts program (run k) m' agent := ⟨agent, m', mine.symm, acts⟩
    refine ⟨k, late, ?_⟩
    rw [turn]
    simp only [next, dite_eq_left able']
    have same := separate (able'.choose_spec.choose_spec.1.trans mine)
    have other {a b : Agent Group waves} {m'} (same : a = b) (acts : Agent.Acts program (run k) m' a) : Agent.Acts program (run k) m' b := same ▸ acts
    exact other same able'.choose_spec.choose_spec.2

end AMDGPU.Machine
