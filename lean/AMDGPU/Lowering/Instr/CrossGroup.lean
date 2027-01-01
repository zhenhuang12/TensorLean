import AMDGPU.Lowering.Instr.Access
import AMDGPU.Lowering.Instr.Among
import AMDGPU.Lowering.Instr.CrossGroupSpec
import AMDGPU.Lowering.Instr.MemoryRows
import AMDGPU.Reconstruct.Sharing

/-! Proofs of the statements in `CrossGroupSpec`. -/

namespace AMDGPU.Lowering.Rows

open Machine

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program}

/-- What is shown for the completion holds for everybody. -/
theorem stores_for_all {op : Pending} {byte : Nat} {value : BitVec 8} (stores : op.StoresAt .global byte)
    (lands : ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (m m₁ : Machine Group waves) g i, m.Finishes m₁ g i op → m₁.global byte = value) :
    StoresForAll op byte value := by
  intro Group _ waves program m m₁ g i only stored
  have now := lands Group waves m m₁ g i stored
  have mine := stored.private stores only
  refine ⟨fun m₂ quiet => ?_, fun m₂ released => ?_⟩
  · have mine := quiet.private mine
    have same := quiet.global.trans now
    exact ⟨fun memory left => (mine.leaves left).trans same, fun later result allowed => (allowed.current mine.current).trans same⟩
  · obtain ⟨-, -, leaves, finds, loads⟩ := release_acquire_expected Group waves program m₁ m₂ g byte released
    rw [now] at leaves finds
    refine ⟨leaves, finds, fun m₃ h acquired seen visible => ?_⟩
    have := loads m₃ h acquired seen visible
    rwa [now] at this

theorem store_words_for_all_expected : StoreWordsForAllExpected := by
  intro r address location queue count src next located queued global stores target apart
  obtain ⟨list, effect, entries⟩ := store_words_entries count src next located queued
  rw [global] at effect
  refine ⟨_, effect, fun index stored k small => stores_for_all ⟨(target index, (r.vgpr (src + index.2.val))[index.1]), ?_, Nat.le_add_right _ _, Nat.add_lt_add_left small _⟩ ?_, ?_⟩
  · simp only [Pending.placed, Pending.stores, ite_true]
    exact (entries _).mpr ⟨index, stored, rfl⟩
  · rintro Group _ waves m m₁ g i ⟨rest, result, allowed, rfl⟩
    obtain ⟨op, effect', lands⟩ := store_words_expected (Group := Group) (waves := waves) r address location queue count src next located queued apart
    obtain rfl := (Effect.memory.inj (effect.symm.trans effect')).2
    have := (lands m g i rest result allowed).1.1 index stored k small
    rwa [global] at this
  · rintro byte away ⟨entry, member, low, high⟩
    simp only [Pending.written, Pending.stores, ite_true] at member
    obtain ⟨index, stored, rfl⟩ := (entries entry).mp member
    have := away index stored
    simp only [Pending.size] at high
    simp only [target] at this
    omega

theorem store_narrow_for_all_expected : StoreNarrowForAllExpected := by
  intro r address location queue short src next located queued global size stores target apart
  obtain ⟨list, effect, entries⟩ := store_narrow_entries short src next located queued
  rw [global] at effect
  refine ⟨_, effect, fun lane stored k small => stores_for_all ⟨(target lane, (r.vgpr src)[lane]), ?_, Nat.le_add_right _ _, Nat.add_lt_add_left small _⟩ ?_, ?_⟩
  · simp only [Pending.placed, Pending.stores, ite_true]
    exact (entries _).mpr ⟨lane, stored, rfl⟩
  · rintro Group _ waves m m₁ g i ⟨rest, result, allowed, rfl⟩
    obtain ⟨op, effect', lands⟩ := store_narrow_expected (Group := Group) (waves := waves) r address location queue short src next located queued apart
    obtain rfl := (Effect.memory.inj (effect.symm.trans effect')).2
    have := (lands m g i rest result allowed).1.1 lane stored k small
    rwa [global] at this
  · rintro byte away ⟨entry, member, low, high⟩
    simp only [Pending.written, Pending.stores, ite_true] at member
    obtain ⟨lane, stored, rfl⟩ := (entries entry).mp member
    have := away lane stored
    simp only [Pending.size] at high
    simp only [target, size] at this
    omega

/-- A load after the acquire has one value to return. -/
theorem Handed.only {m m₁ : Machine Group waves} {h : Group} {place size : Nat} (handed : Handed program m m₁ h place size) {k : Nat} (small : k < size)
    {value : BitVec 8} (seen : m₁.Visible h .vector .global (place + k) value) : value = m.global (place + k) := by
  obtain ⟨settled, ⟨⟨start, launched, reached⟩, j, before, none, first, after, done, second⟩, quiet⟩ := handed k small
  rcases visible_acquired launched reached (settled.private h) none first done second seen with same | ⟨g, i, op, member, early⟩
  · exact same
  · exact absurd early.writesAt (quiet g i op member)

theorem load_words_handed_expected : LoadWordsHandedExpected := by
  intro r address location queue count dst next located queued global
  have effect : (Instr.load count dst address).effect r next = .memory queue (.vload location.space dst r.exec
      ((List.range count).map fun word => location.address (4 * word))) := by
    simp only [Instr.effect, located, Location.issue, queued]
  refine ⟨_, effect, ?_⟩
  generalize Pending.vload location.space dst r.exec _ = op at effect ⊢
  intro Group _ waves program m m₁ h i rest result allowed word small lane place active here handed
  obtain ⟨op', effect', lands⟩ := load_words_expected (Group := Group) (waves := waves) r address location queue count dst next located queued
  obtain rfl : op = op' := (Effect.memory.inj (effect.symm.trans effect')).2
  have loaded := (load_visible (lands m₁ h i rest) allowed).1 word small lane active (by rw [here]; rfl)
  simp only [here, Option.getD_some, global] at loaded
  exact (read_bytes _ _ _ fun k small => (handed.only small (loaded k small)).symm).symm

theorem load_narrow_handed_expected : LoadNarrowHandedExpected := by
  intro r address location queue short signed dst next located queued global size
  have effect : (Instr.narrowLoad ⟨short, signed, .word⟩ dst address).effect r next = .memory queue
      (.nload location.space ⟨short, signed, .word⟩ dst r.exec (location.address 0) (Vector.replicate 64 0)) := by
    simp only [Instr.effect, located, Location.issue, queued]
  refine ⟨_, effect, ?_⟩
  generalize Pending.nload location.space _ dst r.exec _ _ = op at effect ⊢
  intro Group _ waves program m m₁ h i rest result allowed lane place active here handed
  obtain ⟨op', effect', lands⟩ := load_narrow_split (Group := Group) (waves := waves) r address location queue short signed dst next located queued
  obtain rfl : op = op' := (Effect.memory.inj (effect.symm.trans effect')).2
  have loaded := (lands m₁ h i rest result allowed).1 lane active (by rw [here]; rfl)
  simp only [here, Option.getD_some, global] at loaded
  obtain ⟨bits, value, bytes⟩ := loaded
  exact ⟨bits, value, fun k small => handed.only small (bytes k small)⟩

/-! ### The code -/

/-- A step leaves a byte alone that no outstanding operation writes. -/
theorem undisturbed_of_step {m m' : Machine Group waves} {byte : Nat} (step : m.Step program m')
    (calm : ∀ h j, ∀ op ∈ (m.wave h j).outstanding, ¬op.WritesAt .global byte) : m.Undisturbed program byte m' := by
  obtain ⟨agent, acts⟩ := (agent_expected _ _ _ _ _).mp step
  refine .step agent .start acts fun g i completes => ?_
  cases agent with
  | issue | barrier => exact completes
  | vm =>
    obtain ⟨-, op, head, writes⟩ := completes
    exact calm g i op (by simp [Wave.outstanding, List.mem_of_mem_head? head]) writes
  | lgkm | flat =>
    obtain ⟨-, op, here, writes⟩ := completes
    exact calm g i op (by simp [Wave.outstanding, List.mem_of_getElem? here]) writes

/-- So does an execution in which no such operation is outstanding on the way. -/
theorem undisturbed_of_quiet {start m : Machine Group waves} {byte : Nat} (reached : start.Reachable program m)
    (quiet : ∀ seen, start.Reachable program seen → seen.Reachable program m → ∀ h j, ∀ op ∈ (seen.wave h j).outstanding, ¬op.WritesAt .global byte) :
    start.Undisturbed program byte m := by
  induction reached with
  | start => exact .start
  | @step m m' before step ih =>
    exact (ih fun seen first second => quiet seen first (second.step step)).trans
      (undisturbed_of_step step (quiet m before (.step .start step)))

/-- A cache instruction and its wait: where it completes, and that nothing else changes. -/
theorem control_code (kind : CacheOp) {g : Group} {i : Fin waves} {own : Space → Nat → Prop} (start : Machine Group waves) :
    Performs program g i own [.cacheControl kind, waitAll] start fun m =>
      (∃ before after, start.Reachable program before ∧ before.Step program after ∧ after.Reachable program m ∧
        before.Finishes after g i (.cacheControl kind)) ∧ OwnSame own g start m ∧ (m.wave g i).regs = (start.wave g i).regs := by
  refine (Performs.memory (queue := .vm) (op := .cacheControl kind) fun _ => rfl).weaken ?_
  rintro m - ⟨before, rest, result, done⟩
  have silent (space : Space) (byte : Nat) : ¬(Pending.cacheControl kind).WritesAt space byte := fun ⟨_, member, _⟩ => by cases member
  refine ⟨⟨before, _, done.before, done.lands, done.after, rest, result, done.allowed, rfl⟩, done.own_same fun space byte _ => ?_, ?_⟩
  · cases space with
    | global => exact done.allowed.kept (silent _ _)
    | lds =>
      refine (congrFun (Function.update_self (β := fun _ => Memory) ..) byte).trans ?_
      exact Pending.land_apart (done.allowed.order .lds) (before.lds g) (silent _ _)
  · rw [done.kept, complete_wave]
    exact done.regs

theorem release_code_expected : ReleaseCodeExpected := by
  intro Group _ waves program g i own start launched pc stop placed rests fresh
  refine (control_code .writeBack start pc stop placed rests fresh).weaken ?_
  rintro m - - ⟨⟨before, after, reached, step, later, done⟩, same, regs⟩
  refine ⟨fun byte mine quiet => ⟨launched, fresh byte mine, i, before, by rw [rests.idle]; exact List.not_mem_nil, ?_, after, done, ?_⟩, same, regs⟩
  · exact undisturbed_of_quiet reached fun seen first second => quiet seen first ((second.step step).trans later)
  · exact undisturbed_of_quiet later fun seen first second => quiet seen ((reached.step step).trans first) second

theorem acquire_code_expected : AcquireCodeExpected := by
  intro Group _ waves program g i own start launched pc stop placed rests fresh
  refine (control_code .invalidate start pc stop placed rests fresh).weaken ?_
  rintro m - - ⟨⟨before, after, reached, step, later, done⟩, same, regs⟩
  refine ⟨fun byte quiet => ⟨launched, i, before, by rw [rests.idle]; exact List.not_mem_nil, ?_, after, done, ?_⟩, same, regs⟩
  · exact undisturbed_of_quiet reached fun seen first second => quiet seen first ((second.step step).trans later)
  · exact undisturbed_of_quiet later fun seen first second => quiet seen ((reached.step step).trans first) second

theorem performs_leaves_expected : PerformsLeavesExpected := fun _ _ _ _ _ _ _ _ _ _ fresh run byte mine _ left =>
  ((run.fresh fresh) byte mine).leaves left

end AMDGPU.Lowering.Rows
