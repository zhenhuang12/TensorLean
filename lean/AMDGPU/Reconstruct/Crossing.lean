import AMDGPU.Reconstruct.CrossingSpec
import AMDGPU.Reconstruct.LoopedLds

/-! LDS operations that stay outstanding across barriers. -/

namespace AMDGPU.Timeline

open Symbolic

variable {waves : Nat}

theorem mem_crossed {events : List Event} {event : Event} : event ∈ crossed events ↔
    (event ∈ events ∧ ∀ pc interval ops, event ≠ .unwaited pc interval false ops) ∨
    ∃ pc interval ops op, Event.unwaited pc interval false ops ∈ events ∧ op ∈ ops ∧ event = .access (interval + 1) op := by
  simp only [crossed, List.mem_flatMap]
  constructor
  · rintro ⟨source, here, member⟩
    cases source with
    | unwaited pc interval older ops =>
      cases older with
      | true =>
        obtain rfl := List.mem_singleton.mp member
        exact .inl ⟨here, by simp⟩
      | false =>
        obtain ⟨op, inside, rfl⟩ := List.mem_map.mp member
        exact .inr ⟨pc, interval, ops, op, here, inside, rfl⟩
    | _ =>
      obtain rfl := List.mem_singleton.mp member
      exact .inl ⟨here, by simp⟩
  · rintro (⟨here, other⟩ | ⟨pc, interval, ops, op, here, inside, rfl⟩)
    · refine ⟨event, here, ?_⟩
      cases event with
      | unwaited pc interval older ops =>
        cases older with
        | true => exact List.mem_singleton_self _
        | false => exact (other _ _ _ rfl).elim
      | _ => exact List.mem_singleton_self _
    · exact ⟨_, here, List.mem_map_of_mem inside⟩

theorem crossed_expected : CrossedExpected := by
  intro env G events known entry
  have simple : entry ∈ operations env G (crossed events) ↔ entry ∈ operations env G events ∨
      ∃ pc interval ops op, Event.unwaited pc interval false ops ∈ events ∧ op ∈ ops ∧
        entry = (env.start + (interval + 1), op.denote env G) := by
    simp only [operations, List.mem_filterMap]
    constructor
    · rintro ⟨event, member, found⟩
      rcases mem_crossed.mp member with ⟨here, -⟩ | ⟨pc, interval, ops, op, here, inside, rfl⟩
      · exact .inl ⟨event, here, found⟩
      · cases found; exact .inr ⟨pc, interval, ops, op, here, inside, rfl⟩
    · rintro (⟨event, here, found⟩ | ⟨pc, interval, ops, op, here, inside, rfl⟩)
      · refine ⟨event, mem_crossed.mpr (.inl ⟨here, ?_⟩), found⟩
        rintro _ _ _ rfl
        cases found
      · exact ⟨_, mem_crossed.mpr (.inr ⟨pc, interval, ops, op, here, inside, rfl⟩), rfl⟩
  rw [simple]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨pc, interval, ops, op, here, inside, rfl⟩
    exact ⟨env.start + interval, rfl, pc, interval, false, ops, op, here, inside, rfl, rfl⟩
  · rintro ⟨_, first, pc, interval, older, ops, op, here, inside, rfl, second⟩
    obtain rfl := known _ _ _ _ here
    exact ⟨pc, interval, ops, op, here, inside, Prod.ext (first.trans (Nat.add_assoc ..)) second⟩

theorem older_expected : OlderExpected := by
  intro waves log limit wave events pc interval ops member
  have refuse : ∀ list : List Event, Event.unwaited pc interval true ops ∈ list → parts log limit wave list = none := by
    intro list
    induction list with
    | nil => intro member; cases member
    | cons event rest ih =>
      intro member
      rcases List.mem_cons.mp member with rfl | member
      · rfl
      have none := ih member
      cases event with
      | access =>
        simp only [parts, none]
        cases (Footprint.touched? log _).bind _ <;> rfl
      | readback _ op | update _ op => simp only [parts, none]; cases op.isGlobal <;> rfl
      | unwaited => rfl
      | check | decided => exact none
  exact refuse _ (mem_crossed.mpr (.inl ⟨member, by simp⟩))

theorem carries_expected : CarriesExpected := by
  intro Group waves P access g i interval outstanding op valid
  refine ⟨fun entry member => ?_, fun entry member space => ?_, fun late => ?_⟩
  · have plain := valid.plain
    have : op.puts P.globalEnd .lds = op.stores .lds := by
      cases op with
      | fill => cases plain
      | _ => rfl
    exact valid.stores .lds entry (this ▸ member)
  · intro k small
    have := valid.reads entry member k small
    rw [space] at this
    exact .inl this
  · rw [valid.plain] at late; cases late

theorem events_expected : EventsExpected := by
  intro Group waves P access g i env G events holds event member
  cases event with
  | unwaited pc interval older ops =>
    cases older with
    | true => exact holds _ (mem_crossed.mpr (.inl ⟨member, by simp⟩))
    | false =>
      refine ⟨rfl, fun op inside => ?_⟩
      have := holds _ (mem_crossed.mpr (.inr ⟨pc, interval, ops, op, member, inside, rfl⟩))
      exact carries_expected Group waves P access g i _ _ _ this
  | _ => exact holds _ (mem_crossed.mpr (.inl ⟨member, by simp⟩))

end AMDGPU.Timeline
