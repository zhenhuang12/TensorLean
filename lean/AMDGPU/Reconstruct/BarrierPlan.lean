import AMDGPU.Reconstruct.BarrierPlanSpec
import AMDGPU.Reconstruct.BarrierLoop
import AMDGPU.Symbolic.MetaTheory.GridSoundVal

/-! A plan from a check of LDS accesses. -/

namespace AMDGPU.Timeline

open Symbolic

variable {Group : Type} {waves : Nat} (issued : Issued Group waves)

/-- The stores to LDS in one interval. -/
def storesIn (g : Group) (lds : Nat → Memory) (interval : Nat) (i : Fin waves) : List Stored :=
  ((issued g i lds).filter fun entry => entry.1 == interval).flatMap fun entry => entriesOf entry.2 .lds

/-- LDS at the start of the intervals up to `t`, each computed from the ones before. -/
noncomputable def upTo (start : Memory) (g : Group) : Nat → Nat → Memory
  | 0, _ => start
  | t + 1, k =>
    if k ≤ t then upTo start g t k else landed (storesIn issued g (upTo start g t) t) (upTo start g t t)

noncomputable def content (start : Group → Memory) (g : Group) (t : Nat) : Memory := upTo issued (start g) g t t

variable {issued}

theorem upTo_eq (start : Group → Memory) (g : Group) : ∀ {t k : Nat}, k ≤ t →
    upTo issued (start g) g t k = content issued start g k
  | 0, k, le => by cases Nat.le_zero.mp le; rfl
  | t + 1, k, le => by
    rcases Nat.lt_or_ge k (t + 1) with less | last
    · rw [upTo, ite_eq_left (Nat.le_of_lt_succ less), upTo_eq start g (Nat.le_of_lt_succ less)]
    · cases Nat.le_antisymm le last; rfl

theorem content_succ (causal : issued.Causal) (start : Group → Memory) (g : Group) (t : Nat) :
    content issued start g (t + 1) =
      landed ((issued.stores (content issued start)).lds g t) (content issued start g t) := by
  rw [content, upTo, ite_eq_right (Nat.not_succ_le_self t)]
  refine congrArg (landed · _) (funext fun i => congrArg (List.flatMap _) ?_)
  exact causal g i _ _ t fun k le => upTo_eq start g le

theorem Clear.symm {count : Nat} {a b : Use waves} (clear : Clear count a b) : Clear count b a :=
  fun t less b₁ b₂ a₁ a₂ writes byte both => clear t less a₁ a₂ b₁ b₂ writes.symm byte both.symm

/-- Two different accesses of a checked list do not meet. -/
theorem checked_apart {count : Nat} {uses : List (Use waves)} (passed : check count uses = true) {a b : Use waves}
    (inA : a ∈ uses) (inB : b ∈ uses) (different : a ≠ b) : Clear count a b :=
  haveI : Std.Symm (Clear (waves := waves) count) := ⟨fun _ _ clear => clear.symm⟩
  ((check_iff ..).mp passed).forall inA inB different

theorem covered_bit {op : Pending} {stored : Stored} (member : stored ∈ entriesOf op .lds) :
    ∃ store ∈ op.stores .lds, ∀ {bytes byte : Nat}, (∀ k < op.size, bytes.testBit (store.1 + k) = true) →
      At stored byte → bytes.testBit byte = true := by
  obtain ⟨store, inside, rfl⟩ := List.mem_map.mp member
  refine ⟨store, inside, fun {bytes byte} bits here => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le here.1
  exact bits k (Nat.lt_of_add_lt_add_left here.2)

theorem plan_expected : PlanExpected := by
  intro Group waves issued uses count global lds causal listed passed
  refine ⟨content issued lds, ?_, fun g interval i j a inA b inB byte atA atB => ?_, ?_⟩
  · funext g t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [content_succ causal]
      exact congrArg (landed _) ih
  · obtain ⟨⟨t, op⟩, memberA, storedA⟩ := List.mem_flatMap.mp inA
    obtain ⟨⟨t', op'⟩, memberB, storedB⟩ := List.mem_flatMap.mp inB
    obtain ⟨realA, nowA⟩ := List.mem_filter.mp memberA
    obtain ⟨realB, nowB⟩ := List.mem_filter.mp memberB
    obtain rfl : t = interval := by simpa using nowA
    obtain rfl : t' = t := by simpa using nowB
    have less := (listed g).within i _ _ realA
    obtain ⟨n, boundA, foundA⟩ := List.mem_iff_getElem.mp realA
    obtain ⟨m, boundB, foundB⟩ := List.mem_iff_getElem.mp realB
    obtain ⟨parts, matching, flat⟩ := (listed g).operations i (content issued lds g)
    obtain ⟨parts', matching', flat'⟩ := (listed g).operations j (content issued lds g)
    have count_eq := matching.length_eq
    have count_eq' := matching'.length_eq
    have mine := matching.get boundA (count_eq ▸ boundA)
    have its := matching'.get boundB (count_eq' ▸ boundB)
    simp only [List.get_eq_getElem, foundA, foundB] at mine its
    obtain ⟨store, inside, bits⟩ := covered_bit storedA
    obtain ⟨store', inside', bits'⟩ := covered_bit storedB
    obtain ⟨use, inUse, writes, first, last, covers⟩ := mine.stores store inside
    obtain ⟨use', inUse', -, first', last', covers'⟩ := its.stores store' inside'
    have listedA : use ∈ (uses g).filter (·.wave = i) := flat ▸ List.mem_flatten_of_mem (List.getElem_mem _) inUse
    have listedB : use' ∈ (uses g).filter (·.wave = j) := flat' ▸ List.mem_flatten_of_mem (List.getElem_mem _) inUse'
    obtain ⟨inA, waveA⟩ := List.mem_filter.mp listedA
    obtain ⟨inB, waveB⟩ := List.mem_filter.mp listedB
    have meet (clear : Clear (count g) use use') : False :=
      clear t' less first last first' last' (.inl writes) byte ⟨bits covers atA, bits' covers' atB⟩
    by_cases waves_eq : i = j
    swap
    · refine (meet (checked_apart (passed g) inA inB fun same => waves_eq ?_)).elim
      rw [same] at waveA
      exact (of_decide_eq_true waveA).symm.trans (of_decide_eq_true waveB)
    subst waves_eq
    refine ⟨rfl, ?_⟩
    -- The accesses of different operations of a wave are at different places in the list.
    have clear : parts.flatten.Pairwise (Clear (count g)) :=
      flat ▸ ((check_iff ..).mp (passed g)).filter _
    have apart := List.pairwise_iff_getElem.mp (List.pairwise_flatten.mp clear).2
    have again := matching.get boundB (count_eq ▸ boundB)
    simp only [List.get_eq_getElem, foundB] at again
    obtain ⟨use'', inUse'', -, first'', last'', covers''⟩ := again.stores store' inside'
    have both := And.intro (bits covers atA) (bits' covers'' atB)
    rcases Nat.lt_trichotomy n m with before | same | after
    · exact (apart n m _ _ before use inUse use'' inUse'' t' less first last first'' last'' (.inl writes) byte both).elim
    · subst same
      rw [foundA] at foundB
      cases foundB
      exact mine.single a storedA b storedB byte atA atB
    · exact (apart m n _ _ after use'' inUse'' use inUse t' less first'' last'' first last (.inr writes) byte both.symm).elim
  · rintro g i ⟨t, op⟩ member read reads space j stored inB k small atB
    obtain ⟨⟨t', op'⟩, memberB, storedB⟩ := List.mem_flatMap.mp inB
    obtain ⟨realB, nowB⟩ := List.mem_filter.mp memberB
    obtain rfl : t' = t := by simpa using nowB
    have found {i entry} (member : entry ∈ issued g i (content issued lds g)) :
        ∃ part, Matches entry part ∧ ∀ use ∈ part, use ∈ uses g := by
      obtain ⟨parts, matching, flat⟩ := (listed g).operations i (content issued lds g)
      obtain ⟨n, bound, rfl⟩ := List.mem_iff_getElem.mp member
      refine ⟨_, matching.get bound (matching.length_eq ▸ bound), fun use inUse => ?_⟩
      exact List.mem_of_mem_filter (flat ▸ List.mem_flatten_of_mem (List.getElem_mem _) inUse)
    obtain ⟨part, mine, inside⟩ := found member
    obtain ⟨part', its, inside'⟩ := found realB
    obtain ⟨use, inUse, only, first, last, bits⟩ := mine.reads read reads space
    obtain ⟨store', stored', bits'⟩ := covered_bit storedB
    obtain ⟨use', inUse', writes', first', last', covers'⟩ := its.stores store' stored'
    refine checked_apart (passed g) (inside use inUse) (inside' use' inUse') (fun same => ?_) t'
      ((listed g).within i _ _ member) first last first' last' (.inr writes') _ ⟨bits k small, bits' covers' atB⟩
    rw [same, writes'] at only
    cases only

end AMDGPU.Timeline
