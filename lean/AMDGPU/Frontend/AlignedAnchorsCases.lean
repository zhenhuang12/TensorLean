import AMDGPU.Frontend.AnchorsCases

/-! Registers of source variables from a compilation that differs from the captured code in a few places. -/

namespace AMDGPU.Frontend

theorem firstDifference_none_get {found expected : List Nat} {word : Nat}
    (same : firstDifference word found expected = none) (index : Nat) : found[index]? = expected[index]? := by
  rw [firstDifference_none same]

theorem alignedFrom_ok {size otherSize : Nat} : ∀ {parts : List Aligned} {word other : Nat},
    alignedFrom size otherSize word other parts = true →
    (∀ part ∈ parts, word ≤ part.start ∧ other ≤ part.other ∧ part.start < part.stop ∧ part.stop ≤ size ∧
      part.other + (part.stop - part.start) ≤ otherSize) ∧
    parts.Pairwise fun first second => first.stop ≤ second.start ∧
      first.other + (first.stop - first.start) ≤ second.other := by
  intro parts
  induction parts with
  | nil => intro _ _ _; simp
  | cons first rest ih =>
    intro word other ordered
    simp only [alignedFrom, Bool.and_eq_true, decide_eq_true_eq] at ordered
    obtain ⟨⟨low, inside, within, otherLow, otherWithin⟩, later⟩ := ordered
    obtain ⟨each, pairs⟩ := ih later
    refine ⟨?_, List.pairwise_cons.2 ⟨fun part member => ⟨(each part member).1, (each part member).2.1⟩, pairs⟩⟩
    intro part member
    rcases List.mem_cons.1 member with rfl | member
    · exact ⟨low, otherLow, inside, within, otherWithin⟩
    · obtain ⟨first', second', rest'⟩ := each part member
      exact ⟨by omega, by omega, rest'⟩

theorem moved_iff {part : Aligned} {range : HeldRange} {word : Nat} {held : List Held} :
    (∃ moved, part.moved? range = some moved ∧ moved.start ≤ word ∧ word < moved.stop ∧ moved.parts = held) ↔
      part.start ≤ word ∧ word < part.stop ∧ range.start ≤ part.other + (word - part.start) ∧
        part.other + (word - part.start) < range.stop ∧ range.parts = held := by
  unfold Aligned.moved?
  dsimp only
  constructor
  · rintro ⟨moved, found, low, high, same⟩
    split at found
    · cases found
      dsimp only at low high same
      refine ⟨by omega, by omega, by omega, by omega, same⟩
    · cases found
  · rintro ⟨low, high, first, last, same⟩
    rw [ite_eq_left (by omega)]
    exact ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, same⟩

theorem aligned_anchors_expected : AlignedAnchorsExpected := by
  intro k debug parts anchors made
  unfold Kernel.alignedAnchors at made
  obtain ⟨other, only, made⟩ := Result.bind_ok made
  obtain ⟨_, name, made⟩ := Result.bind_ok made
  obtain ⟨_, id, made⟩ := Result.bind_ok made
  obtain ⟨_, descriptor, made⟩ := Result.bind_ok made
  obtain ⟨_, ordered, made⟩ := Result.bind_ok made
  split at made
  · cases made
  rename_i same
  obtain ⟨found, own, made⟩ := Result.bind_ok made
  obtain ⟨_, count, made⟩ := Result.bind_ok made
  cases made
  have name : other.name = k.name := by simpa using require_ok name
  have id : other.id = k.id := by simpa using require_ok id
  have descriptor := require_ok descriptor
  simp only [Bool.and_eq_true, beq_iff_eq] at descriptor
  obtain ⟨each, pairs⟩ := alignedFrom_ok (require_ok ordered)
  refine ⟨other, found, only, own, name, id, descriptor.1, rfl, by simpa using require_ok count, pairs, ?_, ?_, ?_⟩
  · intro part member
    obtain ⟨-, -, inside, within, otherWithin⟩ := each part member
    refine ⟨inside, within, fun word low high => ?_⟩
    have equal := firstDifference_none_get (List.findSome?_eq_none_iff.1 same part member) (word - part.start)
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      List.getElem?_drop, show part.start + (word - part.start) = word by omega] at equal
    exact ⟨k.words[word]'(by omega), List.getElem?_eq_getElem _,
      by rw [← equal]; exact List.getElem?_eq_getElem _⟩
  · intro name word held
    simp only [held_at_expected _ _ _ _, List.mem_map]
    constructor
    · rintro ⟨_, ⟨anchor, member, rfl⟩, named, range, inside, low, high, parts'⟩
      obtain ⟨part, partMember, inside⟩ := List.mem_flatMap.1 inside
      obtain ⟨old, oldMember, moved⟩ := List.mem_filterMap.1 inside
      obtain ⟨first, last, oldLow, oldHigh, parts'⟩ := moved_iff.1 ⟨range, moved, low, high, parts'⟩
      exact ⟨part, partMember, first, last, anchor, member, named, old, oldMember, oldLow, oldHigh, parts'⟩
    · rintro ⟨part, partMember, first, last, anchor, member, named, old, oldMember, oldLow, oldHigh, parts'⟩
      obtain ⟨range, moved, low, high, parts'⟩ := moved_iff.2 ⟨first, last, oldLow, oldHigh, parts'⟩
      exact ⟨_, ⟨anchor, member, rfl⟩, named, range,
        List.mem_flatMap.2 ⟨part, partMember, List.mem_filterMap.2 ⟨old, oldMember, moved⟩⟩, low, high, parts'⟩
  · intro _ mapped range inside
    obtain ⟨anchor, member, rfl⟩ := List.mem_map.1 mapped
    obtain ⟨part, partMember, inside⟩ := List.mem_flatMap.1 inside
    obtain ⟨old, oldMember, moved⟩ := List.mem_filterMap.1 inside
    obtain ⟨-, -, -, within, -⟩ := each part partMember
    obtain ⟨-, -, allocated⟩ := (anchors_expected other debug found own).2.2 anchor member old oldMember
    unfold Aligned.moved? at moved
    dsimp only at moved
    split at moved
    · cases moved
      refine ⟨by dsimp only; omega, by dsimp only; omega, fun held heldMember place placed => ?_⟩
      have := allocated held heldMember place placed
      unfold Kernel.hasPlace at this ⊢
      rwa [descriptor.2] at this
    · cases moved

end AMDGPU.Frontend
