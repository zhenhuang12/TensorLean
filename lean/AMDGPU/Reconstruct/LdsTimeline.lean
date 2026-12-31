import AMDGPU.Reconstruct.LdsTimelineSpec

/-! The check of LDS accesses over barrier intervals. -/

namespace AMDGPU.Timeline

variable {waves : Nat}

theorem disjoint_bits {a b : Nat} (free : (a &&& b).beq 0 = true) (byte : Nat) :
    ¬(a.testBit byte = true ∧ b.testBit byte = true) := by
  rintro ⟨left, right⟩
  have := congrArg (·.testBit byte) (Nat.eq_of_beq_eq_true free)
  simp [left, right] at this

/-- Two accesses share no byte that one of them writes. -/
def Apart (a b : Use waves) : Prop := ∀ byte,
  a.writes || b.writes → ¬(a.bytes.testBit byte = true ∧ b.bytes.testBit byte = true)

theorem scan_sound : ∀ {uses : List (Use waves)} {written read : Nat}, scan uses written read = true →
    uses.Pairwise Apart ∧ ∀ use ∈ uses, ∀ byte, use.bytes.testBit byte = true →
      written.testBit byte = false ∧ (use.writes = true → read.testBit byte = false)
  | [], _, _, _ => by simp
  | use :: rest, written, read, passed => by
    rw [scan, Bool.and_eq_true] at passed
    obtain ⟨fresh, passed⟩ := passed
    have here : ∀ byte, use.bytes.testBit byte = true → written.testBit byte = false := fun byte set => by
      cases seen : written.testBit byte with
      | false => rfl
      | true => exact absurd ⟨seen, set⟩ (disjoint_bits fresh byte)
    cases kind : use.writes with
    | true =>
      rw [kind] at passed
      simp only [Bool.and_eq_true] at passed
      obtain ⟨apart, later⟩ := scan_sound passed.2
      refine ⟨List.pairwise_cons.mpr ⟨fun other member byte _ ⟨mine, its⟩ => ?_, apart⟩, ?_⟩
      · have := (later other member byte its).1
        rw [Nat.testBit_or, mine, Bool.or_true] at this
        cases this
      · intro other member byte set
        rcases List.mem_cons.mp member with rfl | member
        · refine ⟨here byte set, fun _ => ?_⟩
          cases seen : read.testBit byte with
          | false => rfl
          | true => exact absurd ⟨seen, set⟩ (disjoint_bits passed.1 byte)
        · obtain ⟨before, reads⟩ := later other member byte set
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at before
          exact ⟨before.1, reads⟩
    | false =>
      rw [kind] at passed
      obtain ⟨apart, later⟩ := scan_sound passed
      refine ⟨List.pairwise_cons.mpr ⟨fun other member byte either ⟨mine, its⟩ => ?_, apart⟩, ?_⟩
      · rw [kind, Bool.false_or] at either
        have := (later other member byte its).2 either
        rw [Nat.testBit_or, mine, Bool.or_true] at this
        cases this
      · intro other member byte set
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨here byte set, fun writes => by rw [kind] at writes; cases writes⟩
        · obtain ⟨before, reads⟩ := later other member byte set
          refine ⟨before, fun writes => ?_⟩
          have := reads writes
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
          exact this.1

theorem bits_disjoint {a b : Nat} (free : ∀ byte, ¬(a.testBit byte = true ∧ b.testBit byte = true)) :
    (a &&& b).beq 0 = true := by
  refine Nat.beq_eq.mpr (Nat.eq_of_testBit_eq fun byte => ?_)
  have := free byte
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases left : a.testBit byte <;> cases right : b.testBit byte <;> simp_all

theorem scan_complete : ∀ {uses : List (Use waves)} {written read : Nat}, uses.Pairwise Apart →
    (∀ use ∈ uses, ∀ byte, use.bytes.testBit byte = true →
      written.testBit byte = false ∧ (use.writes = true → read.testBit byte = false)) →
    scan uses written read = true
  | [], _, _, _, _ => rfl
  | use :: rest, written, read, apart, free => by
    obtain ⟨here, apart⟩ := List.pairwise_cons.mp apart
    have mine := free use List.mem_cons_self
    have later := fun other member => free other (List.mem_cons_of_mem _ member)
    rw [scan, Bool.and_eq_true]
    refine ⟨bits_disjoint fun byte both => by simp [(mine byte both.2).1] at both, ?_⟩
    cases kind : use.writes with
    | true =>
      refine Bool.and_eq_true_iff.mpr ⟨bits_disjoint fun byte both => by simp [(mine byte both.2).2 kind] at both, ?_⟩
      refine scan_complete apart fun other member byte set => ⟨?_, (later other member byte set).2⟩
      rw [Nat.testBit_or, (later other member byte set).1, Bool.false_or, Bool.eq_false_iff]
      exact fun shared => here other member byte (by simp [kind]) ⟨shared, set⟩
    | false =>
      refine scan_complete apart fun other member byte set => ⟨(later other member byte set).1, fun writes => ?_⟩
      rw [Nat.testBit_or, (later other member byte set).2 writes, Bool.false_or, Bool.eq_false_iff]
      exact fun shared => here other member byte (by simp [writes]) ⟨shared, set⟩

theorem live_iff (use : Use waves) (interval : Nat) :
    use.live interval = true ↔ use.first ≤ interval ∧ interval ≤ use.last := by
  simp [Use.live]

theorem decision_expected : DecisionExpected := by
  intro waves intervals uses
  have scans (list : List (Use waves)) : scan list 0 0 = true ↔ list.Pairwise Apart :=
    ⟨fun passed => (scan_sound passed).1, fun apart => scan_complete apart (by simp)⟩
  simp only [check, List.all_eq_true, List.mem_range, scans]
  simp only [List.pairwise_filter]
  simp only [List.pairwise_iff_getElem]
  constructor
  · intro apart m n a b less foundA foundB interval small a₁ a₂ b₁ b₂ writes
    obtain ⟨boundA, rfl⟩ := List.getElem?_eq_some_iff.mp foundA
    obtain ⟨boundB, rfl⟩ := List.getElem?_eq_some_iff.mp foundB
    exact fun byte => apart interval small m n boundA boundB less ((live_iff ..).mpr ⟨a₁, a₂⟩)
      ((live_iff ..).mpr ⟨b₁, b₂⟩) byte (Bool.or_eq_true_iff.mpr writes)
  · intro apart interval small m n boundA boundB less liveA liveB byte writes
    have liveA := (live_iff ..).mp liveA
    have liveB := (live_iff ..).mp liveB
    exact apart m n _ _ less (List.getElem?_eq_getElem boundA) (List.getElem?_eq_getElem boundB) interval small
      liveA.1 liveA.2 liveB.1 liveB.2 (Bool.or_eq_true_iff.mp writes) byte

/-- An access that meets a writer of an interval is that writer. -/
theorem writer_unique : ∀ {uses : List (Use waves)} {interval byte : Nat},
    (uses.filter (·.live interval)).Pairwise Apart → ∀ use ∈ uses, use.live interval = true →
      use.bytes.testBit byte = true →
        writer uses interval byte = if use.writes then some use else none
  | first :: rest, interval, byte, apart, use, member, live, set => by
    have step : writer (first :: rest) interval byte =
        if (first.live interval && (first.writes && first.bytes.testBit byte)) = true then some first
          else writer rest interval byte := by
      unfold writer
      rw [List.find?_cons]
      split <;> simp_all
    rw [step]
    by_cases active : first.live interval = true
    · rw [List.filter_cons_of_pos (p := fun use : Use waves => use.live interval) active] at apart
      obtain ⟨here, apart⟩ := List.pairwise_cons.mp apart
      rcases List.mem_cons.mp member with rfl | member
      · cases kind : use.writes with
        | true => simp [live, kind, set]
        | false =>
          simp only [kind, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false]
          refine List.find?_eq_none.mpr fun other member hits => ?_
          simp only [Bool.and_eq_true] at hits
          exact here other (List.mem_filter.mpr ⟨member, hits.1⟩) byte (by simp [hits.2.1]) ⟨set, hits.2.2⟩
      · have away := here use (List.mem_filter.mpr ⟨member, live⟩) byte
        rw [ite_eq_right fun hits => ?_]
        · exact writer_unique apart use member live set
        · simp only [Bool.and_eq_true] at hits
          exact away (by simp [hits.2.1]) ⟨hits.2.2, set⟩
    · rw [List.filter_cons_of_neg (p := fun use : Use waves => use.live interval) active] at apart
      rcases List.mem_cons.mp member with rfl | member
      · exact absurd live active
      · rw [ite_eq_right (by simp [active])]
        exact writer_unique apart use member live set

theorem check_expected : CheckExpected := by
  intro Group waves P g uses intervals passed follows
  have apart : ∀ interval < intervals, (uses.filter (·.live interval)).Pairwise Apart :=
    fun interval small => (scan_sound (List.all_eq_true.mp passed interval (List.mem_range.mpr small))).1
  have issued : ∀ use ∈ uses, ∀ op, use.Describes P.globalEnd op → ∀ interval < intervals,
      use.live interval = true →
      (∀ entry ∈ op.puts P.globalEnd .lds, ∀ k < op.size,
        P.Owned g use.wave interval .lds (entry.1 + k) ∧
        P.target g interval .lds (entry.1 + k) = wordByte entry.2 k) ∧
      ∀ entry ∈ op.reads, entry.1 = .lds → ∀ k < op.size, P.Free g interval .lds (entry.2 + k) ∧
        P.target g interval .lds (entry.2 + k) = P.view g interval .lds (entry.2 + k) := by
    intro use member op describes interval small live
    have found := fun byte set => writer_unique (byte := byte) (apart interval small) use member live set
    have after : ∀ byte, P.target g interval .lds byte = match writer uses interval byte with
        | some use => use.value byte
        | none => P.view g interval .lds byte := fun byte => by
      change P.ldsAt g (interval + 1) byte = match writer uses interval byte with
        | some use => use.value byte
        | none => P.ldsAt g interval byte
      rw [follows.lds (interval + 1), follows.lds interval]
      rfl
    refine ⟨fun entry inside k less => ?_, fun entry inside space k less => ?_⟩
    · obtain ⟨writes, bytes⟩ := describes.writes entry inside
      obtain ⟨set, value⟩ := bytes k less
      have same := found _ set
      rw [writes, ite_eq_left rfl] at same
      refine ⟨?_, ?_⟩
      · change P.ldsOwner g interval _ = _
        rw [follows.owner, same]; rfl
      · rw [after, same, value]
    · obtain ⟨reads, bytes⟩ := describes.reads entry inside space
      have same := found _ (bytes k less)
      rw [reads, ite_eq_right (by simp)] at same
      refine ⟨?_, ?_⟩
      · change P.ldsOwner g interval _ = _
        rw [follows.owner, same]; rfl
      · rw [after, same]
  refine ⟨issued, fun use member op describes interval small live C outstanding filled => ?_, apart⟩
  obtain ⟨stores, reads⟩ := issued use member op describes _ small live
  exact ⟨stores, fun entry inside space k less => .inl (reads entry inside space k less),
    fun late byte _ => filled late byte⟩

theorem examples_expected : ExamplesExpected := by
  unfold ExamplesExpected
  decide +kernel

end AMDGPU.Timeline
