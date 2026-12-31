import AMDGPU.Lowering.Instr.AccessSpec
import AMDGPU.Lowering.Instr.Transfer

/-! Proofs for accesses with the code before or after them. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- The code after a load, from registers that differ from `r` in active lanes of `temps` only. -/
theorem run_converted {code : Code} {inputs outputs : List RegWidth}
    {result : List Nat → List Bool → Option (List Nat × List Bool)} {place : Placement} {temp count : Nat}
    (implemented : Implements code inputs 0 outputs result) (reads : ReadsLoaded place code inputs temp count)
    (r r₁ : Regs) (temps : List Nat) (keeps : Keeps r r₁ temps [])
    (off : ∀ (index : Nat) (lane : Fin 64), r.exec[lane] = false → (r₁.vgpr index)[lane] = (r.vgpr index)[lane]) :
    ∃ r', Run (place.instrs code) r₁ r' ∧ Converted place code inputs outputs result r r' temps fun lane =>
      (List.range count).map fun k => (r₁.vgpr (temp + k))[lane] := by
  obtain ⟨fits, sources, size, predicates, masks, noMasks⟩ := reads
  obtain ⟨-, -, all⟩ := implemented
  obtain ⟨r₂, words, flags, run, correct, writes, -, keeps₂⟩ := all place r₁ fits
    (by rw [sources, List.length_map, List.length_range, size]) (by rw [predicates]; rfl) (by rw [masks, noMasks])
  have exec : r₁.exec = r.exec := keeps.sameExec (by simp)
  have read : ∀ lane : Fin 64, place.sources.map (r₁.vsrc lane) =
      (List.range count).map fun k => (r₁.vgpr (temp + k))[lane] := fun lane => by
    rw [sources, List.map_map]
    rfl
  refine ⟨r₂, run, words, fun lane _ expected found => (correct lane expected ?_).1, fun index inside lane => ?_,
    by simpa using keeps.append keeps₂⟩
  · rw [read, predicates]
    exact found
  · rw [writes index inside lane, exec]
    cases on : r.exec[lane] with
    | false => rw [off _ lane on]
    | true => rfl

/-- A lane that does not load keeps every register. -/
theorem keeps_inactive {r r₁ : Regs} {temps : List Nat} (keeps : Keeps r r₁ temps [])
    (loaded : ∀ index ∈ temps, ∀ lane : Fin 64, r.exec[lane] = false → (r₁.vgpr index)[lane] = (r.vgpr index)[lane]) :
    ∀ (index : Nat) (lane : Fin 64), r.exec[lane] = false → (r₁.vgpr index)[lane] = (r.vgpr index)[lane] := by
  intro index lane off
  by_cases member : index ∈ temps
  · exact loaded index member lane off
  · rw [keeps.1 index member]

theorem load_converted_expected : LoadConvertedExpected Group waves := by
  intro code inputs outputs result r address location queue count temp next place implemented located queued reads inside
  obtain ⟨op, effect, lands⟩ := load_words_expected (Group := Group) (waves := waves) r address location queue count temp
    next located queued
  refine ⟨op, effect, fun m g i rest completion allowed same => ?_⟩
  obtain ⟨words, keeps⟩ := load_visible (lands m g i rest) allowed
  have off := load_inactive (lands m g i rest) allowed
  rw [same] at keeps off
  generalize ((m.complete g i op rest completion).wave g i).regs = r₁ at words keeps off ⊢
  obtain ⟨r', run, converted⟩ := run_converted implemented reads r r₁ _ keeps (keeps_inactive keeps fun index member => by
    obtain ⟨word, small, rfl⟩ := List.mem_map.mp member
    exact off word (List.mem_range.mp small))
  refine ⟨r', _, run, fun lane on => ⟨by simp, fun word small k bound => ?_⟩, converted⟩
  have value : ((List.range count).map fun k => (r₁.vgpr (temp + k))[lane]).getD word 0 = (r₁.vgpr (temp + word))[lane] := by
    simp [List.getD, small]
  rw [value]
  exact words word small lane on (inside lane on word small) k bound

/-- What a narrow load gives a lane. -/
def NarrowLoaded (m : Machine Group waves) (g : Group) (space : Space) (signed : Bool) (size place : Nat) (value : Word) :
    Prop :=
  ∃ bits : Word, (if signed then value.toInt else value.toNat) = lowInteger signed size bits ∧
    ∀ k < size, m.Visible g .vector space (place + k) (wordByte bits k)

theorem load_narrow_split (r : Regs) (address : Address) (location : Location) (queue : Queue) (short signed : Bool)
    (temp next : Nat) (located : r.locate address = some location) (queued : location.queue = some queue) :
    ∃ op, (Instr.narrowLoad ⟨short, signed, .word⟩ temp address).effect r next = .memory queue op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (completion : Completion),
        m.Allows g op completion →
        (∀ lane : Fin 64, r.exec[lane] = true → ((location.address 0)[lane]).isSome →
          NarrowLoaded m g location.space signed (if short then 2 else 1) (((location.address 0)[lane]).getD 0)
            (((m.complete g i op rest completion).wave g i).regs.vgpr temp)[lane]) ∧
        (∀ lane : Fin 64, r.exec[lane] = false →
          (((m.complete g i op rest completion).wave g i).regs.vgpr temp)[lane] = (rest.regs.vgpr temp)[lane]) ∧
        Keeps rest.regs ((m.complete g i op rest completion).wave g i).regs [temp] [] := by
  let form : NarrowLoad := ⟨short, signed, .word⟩
  let op : Pending := .nload location.space form temp r.exec (location.address 0) (Vector.replicate 64 0)
  refine ⟨op, by simp only [Instr.effect, located, Location.issue, queued]; rfl, fun m g i rest completion allowed => ?_⟩
  have value : ∀ lane : Fin 64, (((m.complete g i op rest completion).wave g i).regs.vgpr temp)[lane] =
      if r.exec[lane] then form.value (((location.address 0)[lane].map (completion.views 0 lane).read).getD 0) 0
      else (rest.regs.vgpr temp)[lane] := fun lane => by
    rw [complete_wave]
    change ((rest.regs.set (.v temp r.exec (Vector.ofFn fun lane =>
      form.value (((location.address 0)[lane].map (completion.views 0 lane).read).getD 0)
        (Vector.replicate 64 (0 : Word))[lane]))).vgpr temp)[lane] = _
    simp
  refine ⟨fun lane on some_ => ?_, fun lane off => by rw [value, off]; rfl, fun index outside => ?_, fun _ _ => ?_⟩
  · rw [value, on, getD_of_isSome some_]
    generalize ((location.address 0)[lane]).getD 0 = place
    refine ⟨(completion.views 0 lane).read place, narrow_value short signed _ 0, fun k small => ?_⟩
    have bound : k < 4 := by split_ifs at small <;> omega
    rw [Memory.wordByte_read _ _ _ bound]
    exact allowed.views nofun 0 lane (place + k)
  · rw [complete_wave]
    change (rest.regs.set (.v temp r.exec _)).vgpr index = _
    rw [vgpr_set_v, ite_eq_right (by simpa using outside)]
  · rw [complete_wave]
    rfl

theorem load_narrow_converted_expected : LoadNarrowConvertedExpected Group waves := by
  intro code input outputs result r address location queue short signed temp next place implemented located queued reads
    inside size
  obtain ⟨op, effect, lands⟩ := load_narrow_split (Group := Group) (waves := waves) r address location queue short signed
    temp next located queued
  refine ⟨op, effect, fun m g i rest completion allowed same => ?_⟩
  obtain ⟨on_, off, keeps⟩ := lands m g i rest completion allowed
  rw [same] at keeps off
  generalize ((m.complete g i op rest completion).wave g i).regs = r₁ at on_ off keeps ⊢
  obtain ⟨r', run, converted⟩ := run_converted implemented reads r r₁ [temp] keeps
    (keeps_inactive keeps fun index member lane idle_ => by
      obtain rfl := List.mem_singleton.mp member
      exact off lane idle_)
  have one : (fun lane : Fin 64 => (List.range 1).map fun k => (r₁.vgpr (temp + k))[lane]) =
      fun lane => [(r₁.vgpr temp)[lane]] := by
    funext lane
    rw [List.range_one, List.map_singleton, Nat.add_zero]
  rw [one] at converted
  exact ⟨r', fun lane => (r₁.vgpr temp)[lane], run, fun lane on => on_ lane on (inside lane on), converted⟩

theorem store_converted_expected : StoreConvertedExpected Group waves := by
  intro code inputs outputs result r address location queue next place implemented located queued fits sources predicates
    masks noMasks vector scalar
  obtain ⟨-, -, all⟩ := implemented
  obtain ⟨r', words, flags, run, correct, writes, -, keeps⟩ := all place r fits sources (by rw [predicates]; rfl)
    (by rw [masks, noMasks])
  have exec : r'.exec = r.exec := by
    refine keeps.sameExec ?_
    have room := fits.exec
    simp only [Placement.sregs, masks, List.flatMap_nil, List.nil_append, List.mem_map, List.mem_range]
    omega
  have located' := locate_congr located queued (fun index member => keeps.1 index (vector index member))
    (fun index member => keeps.2 index (scalar index member)) fun _ => exec
  refine ⟨r', words, run, fun lane expected found => (correct lane expected (by rw [predicates]; exact found)).1, keeps, ?_,
    fun short some_ => ?_⟩
  · intro count position stores target apart
    obtain ⟨op, effect, lands⟩ := store_words_expected (Group := Group) (waves := waves) r' address location queue count
      place.dst next located' queued (by rw [exec]; exact apart)
    refine ⟨op, effect, fun m g i rest completion allowed => ?_⟩
    obtain ⟨⟨landed, away⟩, only⟩ := lands m g i rest completion allowed
    rw [exec] at landed away
    refine ⟨⟨fun index stored k small => ?_, away⟩, only⟩
    rw [landed index stored k small]
    exact congrArg (wordByte · k) ((writes index.2.val index.2.isLt).active index.1 stored.1)
  · intro size stores target apart
    obtain ⟨op, effect, lands⟩ := store_narrow_expected (Group := Group) (waves := waves) r' address location queue short
      place.dst next located' queued (by rw [exec]; exact apart)
    refine ⟨op, effect, fun m g i rest completion allowed => ?_⟩
    obtain ⟨⟨landed, away⟩, only⟩ := lands m g i rest completion allowed
    rw [exec] at landed away
    refine ⟨⟨fun lane stored k small => ?_, away⟩, only⟩
    rw [landed lane stored k small]
    exact congrArg (wordByte · k) ((writes 0 some_).active lane stored.1)

end AMDGPU.Lowering.Rows
