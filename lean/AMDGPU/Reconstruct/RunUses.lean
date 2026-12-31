import AMDGPU.Reconstruct.RunUsesSpec
import AMDGPU.Reconstruct.FootprintSound

/-! The LDS accesses of one symbolic run. -/

namespace AMDGPU.Timeline

open Symbolic Footprint

variable {waves : Nat}

theorem part_matches {limit interval start : Nat} {wave : Fin waves} {touched : Touched} {op : Pending}
    {list : List (Use waves)} (touches : Touches op touched) (found : part limit wave interval touched = some list) :
    Matches (start + interval, op) (list.map (·.shift start)) ∧ (∀ use ∈ list, use.wave = wave) ∧
      (∀ read ∈ op.reads, read.1 = .lds → read.2 % op.size = 0 ∧ read.2 + op.size ≤ limit) ∧
      ∀ store ∈ op.stores .lds, store.1 % op.size = 0 ∧ store.1 + op.size ≤ limit := by
  unfold part at found
  split at found
  swap
  · cases found
  rename_i reads writes markedReads markedWrites
  cases found
  obtain ⟨-, readSpec, -⟩ := mark_spec markedReads
  obtain ⟨-, writeSpec, apart⟩ := mark_spec markedWrites
  have stored (store) (member : store ∈ op.stores .lds) : (store.1, op.size) ∈ touched.writes := by
    rw [← touches.writes]
    exact List.mem_map.mpr ⟨⟨store.1, op.size, store.2⟩, List.mem_map.mpr ⟨store, member, rfl⟩, rfl⟩
  refine ⟨⟨fun read member space => ?_, fun store member => ?_, fun a inA b inB byte atA atB => ?_⟩, by simp,
    fun read member space => inside_spec (readSpec _ (touches.reads read member space)).1,
    fun store member => inside_spec (writeSpec _ (stored store member)).1⟩
  · refine ⟨_, List.mem_map_of_mem List.mem_cons_self, rfl, ?_, ?_, fun k small => ?_⟩
    · simp only [Use.shift]; omega
    · simp only [Use.shift]; omega
    · exact ((readSpec _ (touches.reads read member space)).2 _ (Nat.le_add_right ..) (Nat.add_lt_add_left small _)).1
  · refine ⟨_, List.mem_map_of_mem (List.mem_cons_of_mem _ List.mem_cons_self), rfl, ?_, ?_, fun k small => ?_⟩
    · simp only [Use.shift]; omega
    · simp only [Use.shift]; omega
    · exact ((writeSpec _ (stored store member)).2 _ (Nat.le_add_right ..) (Nat.add_lt_add_left small _)).1
  · by_cases same : a = b
    · rw [same]
    have disjoint := (apart rfl).1
    rw [← touches.writes, List.pairwise_map] at disjoint
    have : Std.Symm fun a b : Stored => Footprint.Disjoint (range a) (range b) := ⟨fun _ _ free byte both => free byte both.symm⟩
    exact (disjoint.forall inA inB same byte ⟨atA, atB⟩).elim

theorem empty_matches {op : Pending} {entry : Nat} (touches : Touches op ⟨[], []⟩) :
    Matches (waves := waves) (entry, op) [] ∧ (∀ read ∈ op.reads, read.1 ≠ .lds) ∧ op.stores .lds = [] := by
  have none : op.stores .lds = [] := List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp touches.writes)
  have reads : ∀ read ∈ op.reads, read.1 ≠ .lds := fun read member space => by
    have := touches.reads read member space
    cases this
  refine ⟨⟨fun read member space => (reads read member space).elim, fun store member => ?_, fun a inA => ?_⟩, reads, none⟩
  · rw [none] at member; cases member
  · rw [entriesOf, none] at inA; cases inA

theorem parts_correct {log : Log (Option Nat)} {env : Env} {G : Graph} (correct : Correct log env G) {limit : Nat}
    {wave : Fin waves} {events : List Event} {lists : List (List (Use waves))} (bounded : Bounded G events)
    (found : parts log limit wave events = some lists) :
    List.Forall₂ Matches (operations env G events) (lists.map (·.map (·.shift env.start))) ∧
    (∀ list ∈ lists, ∀ use ∈ list, use.wave = wave) ∧
    ∀ entry ∈ operations env G events,
      (∀ read ∈ entry.2.reads, read.1 = .lds → read.2 % entry.2.size = 0 ∧ read.2 + entry.2.size ≤ limit) ∧
      ∀ store ∈ entry.2.stores .lds, store.1 % entry.2.size = 0 ∧ store.1 + entry.2.size ≤ limit := by
  induction events generalizing lists with
  | nil => cases found; exact ⟨.nil, by simp, by simp [operations]⟩
  | cons event rest ih =>
    have mine := bounded event List.mem_cons_self
    have others : Bounded G rest := fun event member => bounded event (List.mem_cons_of_mem _ member)
    rw [operations_eq]
    cases event with
    | check | decided =>
      have := ih others found
      rw [operations_eq] at this
      exact this
    | unwaited => cases found
    | access interval op =>
      simp only [parts, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
      obtain ⟨first, ⟨touched, own, here⟩, more, later, eq⟩ := found
      cases eq
      obtain ⟨matching, owned, allowed⟩ := ih others later
      rw [operations_eq] at matching allowed
      obtain ⟨this, owned', reads, stores⟩ := part_matches (start := env.start) (touched_spec correct mine own) here
      rw [List.filterMap_cons_some (by rfl)]
      refine ⟨.cons this matching, ?_, ?_⟩
      · rintro list member
        rcases List.mem_cons.mp member with rfl | member
        · exact owned'
        · exact owned list member
      · rintro entry member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨reads, stores⟩
        · exact allowed entry member
    | readback interval op stores | update interval op =>
      rw [parts] at found
      cases easy : op.isGlobal with
      | false => rw [easy] at found; cases found
      | true =>
        rw [easy, Bool.cond_true] at found
        obtain ⟨more, later, rfl⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨matching, owned, allowed⟩ := ih others later
        rw [operations_eq] at matching allowed
        obtain ⟨this, reads, none⟩ := empty_matches (waves := waves) (entry := env.start + interval)
          (isGlobal_touches (env := env) (G := G) easy)
        rw [List.filterMap_cons_some (by rfl)]
        refine ⟨.cons this matching, ?_, ?_⟩
        · rintro list member
          rcases List.mem_cons.mp member with rfl | member
          · simp
          · exact owned list member
        · rintro entry member
          rcases List.mem_cons.mp member with rfl | member
          · exact ⟨fun read member space => (reads read member space).elim, fun store member => by
              rw [none] at member; cases member⟩
          · exact allowed entry member

theorem parts_expected : PartsExpected := fun _ G known env _ _ _ _ wf bounded holds found =>
  parts_correct (fun id small packed value => values_expected G known env id packed wf small holds value) bounded found

theorem known_get {known : Known} {op : Op} {packed : Nat} (found : known.get op = some packed) :
    (op, packed) ∈ known := by
  obtain ⟨⟨op', packed'⟩, here, rfl⟩ := Option.map_eq_some_iff.mp found
  have := List.find?_some here
  obtain rfl : op' = op := by simpa using this
  exact List.mem_of_find?_eq_some here

theorem lanes_same (words : LaneWord) (packed : Nat) (same : Lanes.ofWords words = packed) :
    Lanes.ofWords (fun _ => words 0) = Lanes.lane packed 0 * Lanes.ones := by
  subst same
  have first : Lanes.lane (Lanes.ofWords words) 0 = (words 0).toNat := Lanes.read_expected words 0
  rw [first]
  exact (ofWords_uniform (words 0).isLt fun _ => rfl).symm

theorem after_correct {last : SymPoint} {env : Env} {known next : Known} {registers : List Op}
    {log : Log (Option Nat)} (correct : Correct log env last.regs.graph)
    (inside : ∀ index id, last.regs.sgpr.get index = some id ∨ last.regs.vgpr.get index = some id →
      id < last.regs.graph.size) (holds : known.Holds env)
    (found : after last log known registers = some next) : next.Holds (last.after env) := by
  intro entry member
  have found := all_some found
  obtain ⟨register, here, same⟩ := List.mem_map.mp (found ▸ List.mem_map_of_mem (f := some) member)
  obtain ⟨packed, value, rfl⟩ := Option.map_eq_some_iff.mp same
  split at value
  · rename_i index
    split at value
    · rename_i id at_id
      obtain ⟨lanes, seen, rfl⟩ := Option.map_eq_some_iff.mp value
      have := correct id (inside index id (.inl at_id)) lanes seen
      refine Eq.trans ?_ (lanes_same _ lanes this)
      show Lanes.ofWords (fun _ => (last.regs.values env).sgpr index) = _
      simp only [SymRegs.values, at_id]
    · rename_i none
      refine Eq.trans ?_ (holds _ (known_get value))
      show Lanes.ofWords (fun _ => (last.regs.values env).sgpr index) = Lanes.ofWords (fun _ => env.regs.sgpr index)
      simp only [SymRegs.values, none]
  · rename_i index
    split at value
    · rename_i id at_id
      refine Eq.trans ?_ (correct id (inside index id (.inr at_id)) packed value)
      show Lanes.ofWords (fun lane => ((last.regs.values env).vgpr index)[lane]) = _
      simp only [SymRegs.values, at_id, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    · rename_i none
      refine Eq.trans ?_ (holds _ (known_get value))
      show Lanes.ofWords (fun lane => ((last.regs.values env).vgpr index)[lane]) =
        Lanes.ofWords (fun lane => (env.regs.vgpr index)[lane])
      simp only [SymRegs.values, none]
  · cases value

theorem after_expected : AfterExpected := fun _ env known _ _ wf inside holds found =>
  after_correct (fun id small packed value => values_expected _ known env id packed wf small holds value) inside holds
    found

theorem iterate_expected : IterateExpected := by
  intro last env known registers wf inside holds kept passes
  induction passes with
  | zero => exact ⟨holds, by simp [SymPoint.iterate]⟩
  | succ passes ih =>
    refine ⟨after_expected last _ known known registers wf inside ih.1 kept, ?_⟩
    show (last.iterate env passes).start + last.interval = _
    rw [ih.2, Nat.succ_mul, Nat.add_assoc]

end AMDGPU.Timeline
