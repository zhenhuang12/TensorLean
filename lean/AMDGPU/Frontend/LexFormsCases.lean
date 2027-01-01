import AMDGPU.Frontend.KernelBytesCases
import AMDGPU.Frontend.LexFormsSpec

/-! Only headers, sections and segments of the listed forms are read. -/

namespace AMDGPU.Frontend

open Bytes

/-! ### The header -/

theorem expect_iff {file : File} {offset count expected : Nat} {what : String} :
    file.expect offset count expected what = .ok () ↔
      offset + count ≤ file.size ∧ file.field offset count = expected := by
  constructor
  · intro found
    obtain ⟨_, read, _⟩ := Result.bind_ok found
    exact ⟨(read_ok read).1, expect_ok found⟩
  · rintro ⟨inside, same⟩
    unfold File.expect
    rw [(read_expected _ _ _ _).2 ⟨inside, rfl⟩, same]
    change require (expected == expected) _ = _
    rw [beq_self_eq_true]; rfl

theorem targetOf_name (id : TargetId) : targetOf ((match id.target with | .gfx950 => 0x4f | .gfx942 => 0x4c) +
    256 * (match id.xnack with | none => 1 | some false => 2 | some true => 3) +
    1024 * (match id.sramecc with | none => 1 | some false => 2 | some true => 3)) = .ok id := by
  rcases id with ⟨_ | _, _ | _ | _, _ | _ | _⟩ <;> rfl

theorem header_expected : HeaderExpected := by
  intro file id
  constructor
  · intro read
    have target := target_ok read
    unfold File.target at read
    obtain ⟨_, a, read⟩ := Result.bind_ok read
    obtain ⟨_, b, read⟩ := Result.bind_ok read
    obtain ⟨_, c, read⟩ := Result.bind_ok read
    obtain ⟨_, d, read⟩ := Result.bind_ok read
    obtain ⟨_, e, read⟩ := Result.bind_ok read
    obtain ⟨version, versionAt, read⟩ := Result.bind_ok read
    obtain ⟨_, known, read⟩ := Result.bind_ok read
    obtain ⟨_, f, read⟩ := Result.bind_ok read
    obtain ⟨_, g, read⟩ := Result.bind_ok read
    obtain ⟨_, h, read⟩ := Result.bind_ok read
    obtain ⟨_, i, read⟩ := Result.bind_ok read
    obtain ⟨_, j, read⟩ := Result.bind_ok read
    obtain ⟨_, k, read⟩ := Result.bind_ok read
    obtain ⟨_, l, read⟩ := Result.bind_ok read
    obtain rfl := (read_ok versionAt).2
    refine ⟨(expect_iff.1 l).1, ?_, by simpa using require_ok known, target⟩
    simp only [headerFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨expect_ok a, expect_ok b, expect_ok c, expect_ok d, expect_ok e, expect_ok f, expect_ok g,
      expect_ok h, expect_ok i, expect_ok j, expect_ok k, expect_ok l⟩
  · rintro ⟨inside, fields, version, flags⟩
    simp only [headerFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      at fields
    obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩ := fields
    have expect {offset count expected : Nat} (what : String) (small : offset + count ≤ 60)
        (same : file.field offset count = expected) : file.expect offset count expected what = .ok () :=
      expect_iff.2 ⟨by omega, same⟩
    have read {offset count : Nat} (small : offset + count ≤ 60) :
        file.read offset count = .ok (file.field offset count) :=
      (read_expected _ _ _ _).2 ⟨by omega, rfl⟩
    have known : (file.field 8 1 == 3 || file.field 8 1 == 4) = true := by simpa using version
    unfold File.target
    rw [expect _ (by decide) a, expect _ (by decide) b, expect _ (by decide) c, expect _ (by decide) d,
      expect _ (by decide) e, read (by decide), expect _ (by decide) f, expect _ (by decide) g,
      expect _ (by decide) h, expect _ (by decide) i, expect _ (by decide) j, expect _ (by decide) k,
      expect _ (by decide) l, read (by decide)]
    unfold TargetIs at flags
    simp only [bind, Except.bind, known, require, if_true, flags]
    exact targetOf_name id

/-! ### Sections -/

theorem debug_name {name : String} :
    ".debug_".toList.isPrefixOf name.toList = true ↔ ∃ rest, name = ".debug_" ++ rest := by
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨rest, same⟩
    exact ⟨String.ofList rest, String.toList_inj.1 (by rw [String.toList_append, String.toList_ofList (l := rest), same])⟩
  · rintro ⟨rest, rfl⟩
    exact ⟨rest.toList, by rw [String.toList_append]⟩

theorem section_check_expected : SectionCheckExpected := by
  intro s
  have loaded : s.isLoaded = true ↔ s.flags / 2 % 2 = 1 := beq_iff_eq
  have form : (∃ kind flags, sectionForm? s.name = some (kind, flags) ∧ s.kind = kind ∧ s.flags ∈ flags) ↔
      SectionForm s.name s.kind s.flags := by
    unfold sectionForm? SectionForm
    rw [← debug_name]
    split
    · rename_i debug
      simp only [Option.some.injEq, Prod.mk.injEq, debug, true_and]
      constructor
      · rintro ⟨_, _, ⟨rfl, rfl⟩, kind, flags⟩
        exact .inr ⟨kind, by simpa using flags⟩
      · rintro (listed | ⟨kind, flags⟩)
        · exfalso
          simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at listed
          rcases listed with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
            (rw [h.1] at debug; revert debug; decide)
        · exact ⟨1, [0, 0x30], ⟨rfl, rfl⟩, kind, by simpa using flags⟩
    · rename_i other
      constructor
      · rintro ⟨kind, flags, found, rfl, own⟩
        refine .inl ?_
        have member : (s.name, s.kind, flags) ∈ sectionForms := by
          obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.1 found
          rw [same]; simp
        simp only [sectionForms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
        rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          (obtain ⟨name, kind, rfl⟩ := h
           simp only [List.mem_cons, List.not_mem_nil, or_false] at own
           first
           | (rw [name, kind, own]; decide)
           | (rcases own with own | own <;> (rw [name, kind, own]; decide)))
      · rintro (listed | ⟨debug, _⟩)
        swap
        · exact absurd debug other
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at listed
        rcases listed with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          (rw [h.1, h.2.1, h.2.2]; exact ⟨_, _, rfl, rfl, by decide⟩)
  rw [← form, ← loaded]
  unfold Section.check
  constructor
  · intro checked
    split at checked
    · cases checked
    · rename_i kind flags found
      obtain ⟨_, own, checked⟩ := Result.bind_ok checked
      have own := require_ok own
      have place := require_ok checked
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at own
      exact ⟨⟨kind, flags, found, own⟩, by simpa using place⟩
  · rintro ⟨⟨kind, flags, found, same, own⟩, place⟩
    rw [found]
    have own : (s.kind == kind && flags.contains s.flags) = true := by
      rw [same, beq_self_eq_true, Bool.true_and]; exact List.contains_iff_mem.2 own
    have place : (s.isLoaded || s.address == 0) = true := by simpa using place
    change (require _ _ >>= fun _ => require _ _) = _
    rw [own, place]; rfl

theorem section_forms_expected : SectionFormsExpected := by
  intro file sections read
  obtain ⟨length, distinct, listed⟩ := sections_ok read
  refine ⟨length, distinct, fun index s here => ?_⟩
  obtain ⟨_, checked, named, _⟩ := listed index s here
  obtain ⟨form, place⟩ := (section_check_expected s).1 checked
  suffices s = _ ∧ (s.kind = 8 ∨ s.offset + s.size ≤ file.size) from
    ⟨named, this.1, form, place, this.2⟩
  obtain ⟨table, tableAt, read⟩ := Result.bind_ok read
  obtain ⟨count, countAt, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨found, all, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  cases read
  obtain rfl := (read_ok tableAt).2
  have made := (mapM_range all).2 index s here
  unfold File.sectionHeader at made
  obtain ⟨header, headerAt, made⟩ := Result.bind_ok made
  obtain rfl := (read_ok headerAt).2
  dsimp only at made
  obtain ⟨name, _, made⟩ := Result.bind_ok made
  obtain ⟨_, ends, made⟩ := Result.bind_ok made
  obtain ⟨_, _, made⟩ := Result.bind_ok made
  cases made
  have part := fun start width inside => field_part file (file.field 40 8 + 64 * index) 64 start width inside
  refine ⟨?_, by simpa [Section.isZero] using require_ok ends⟩
  simp only [part 4 4 (by omega), part 8 8 (by omega), part 16 8 (by omega), part 24 8 (by omega),
    part 32 8 (by omega), part 40 4 (by omega), part 44 4 (by omega), part 56 8 (by omega), sectionHeader]

/-! ### Segments -/

theorem segments_ordered : ∀ {segments : List Segment} {stop : Nat}, File.requireOrdered stop segments = .ok () →
    (∀ s ∈ segments, stop ≤ s.address) ∧
      segments.Pairwise fun a b => a.address + a.memory ≤ b.address := by
  intro segments
  induction segments with
  | nil => intro _ _; exact ⟨by simp, .nil⟩
  | cons first rest ih =>
    intro stop checked
    obtain ⟨_, own, later⟩ := Result.bind_ok checked
    have own := of_decide_eq_true (require_ok own)
    obtain ⟨after, ordered⟩ := ih later
    refine ⟨fun s member => ?_, .cons after ordered⟩
    rcases List.mem_cons.1 member with rfl | member
    · exact own
    · have := after s member; omega

theorem any_some {α : Type} {option : Option α} {test : α → Bool} (passes : option.any test = true) :
    ∃ value, option = some value ∧ test value = true := by
  cases option with
  | none => cases passes
  | some value => exact ⟨value, rfl, passes⟩

theorem segment_forms_expected : SegmentFormsExpected := by
  intro file segments read
  obtain ⟨table, tableAt, read⟩ := Result.bind_ok read
  obtain ⟨count, countAt, read⟩ := Result.bind_ok read
  obtain ⟨found, all, read⟩ := Result.bind_ok read
  obtain ⟨_, ordered, read⟩ := Result.bind_ok read
  cases read
  obtain rfl := (read_ok tableAt).2
  obtain rfl := (read_ok countAt).2
  obtain ⟨length, each⟩ := mapM_range all
  refine ⟨length, ?_, fun index s here => ?_⟩
  · have := (segments_ordered ordered).2
    simpa only [show File.isLoad = fun s => decide (s.kind = 1) from rfl] using this
  have made := each index s here
  unfold File.segment at made
  obtain ⟨header, headerAt, made⟩ := Result.bind_ok made
  obtain rfl := (read_ok headerAt).2
  dsimp only at made
  obtain ⟨_, form, made⟩ := Result.bind_ok made
  obtain ⟨_, bounds, made⟩ := Result.bind_ok made
  cases made
  have form := require_ok form
  have bounds := require_ok bounds
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
  have part := fun start width inside => field_part file (file.field 32 8 + 56 * index) 56 start width inside
  have first := part 0 4 (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at first
  refine ⟨?_, ?_, bounds⟩
  · simp only [Nat.mul_zero, first, part 4 4 (by omega), part 8 8 (by omega), part 16 8 (by omega),
      part 32 8 (by omega), part 40 8 (by omega)]
  · obtain ⟨flags, found, own⟩ := any_some form
    dsimp only at found own ⊢
    generalize file.field _ 56 >>> (8 * 0) % 2 ^ (8 * 4) = kind at found ⊢
    generalize file.field _ 56 >>> (8 * 4) % 2 ^ (8 * 4) = value at own ⊢
    have member : (kind, flags) ∈ File.segmentForms := by
      obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.1 found
      rw [same]; simp
    have own := List.contains_iff_mem.1 own
    simp only [File.segmentForms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h <;>
      (obtain ⟨rfl, rfl⟩ := h
       simp only [List.mem_cons, List.not_mem_nil, or_false] at own
       first | (rw [own]; decide) | (rcases own with own | own | own <;> (rw [own]; decide)))

end AMDGPU.Frontend
