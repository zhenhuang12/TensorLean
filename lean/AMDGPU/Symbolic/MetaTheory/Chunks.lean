import AMDGPU.Semantics.WaitStates
import AMDGPU.Symbolic.LdsTables

/-!
The checks of a long run in parts. Each part is one evaluation in the kernel, and the parts of a certificate can be
in different modules, so that none of them needs much memory.
-/

namespace AMDGPU.Symbolic

/-- A check of every element, by pieces of `size` elements. -/
theorem all_of_chunks {α : Type} {list : List α} {check : α → Bool} (size count : Nat)
    (enough : list.length.ble (size * count) = true)
    (parts : ∀ k < count, ((list.drop (size * k)).take size).all check = true) : list.all check = true := by
  rw [List.all_eq_true]
  intro x member
  obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp member
  have enough := Nat.le_of_ble_eq_true enough
  have positive : 0 < size := by
    rcases Nat.eq_zero_or_pos size with rfl | positive
    · omega
    · exact positive
  have small : i / size < count := Nat.div_lt_of_lt_mul (by omega)
  have split := Nat.div_add_mod i size
  have rest := Nat.mod_lt i positive
  refine List.all_eq_true.mp (parts _ small) _ (List.mem_iff_getElem.mpr ⟨i % size, ?_, ?_⟩)
  · simp only [List.length_take, List.length_drop]
    omega
  · simp only [List.getElem_take, List.getElem_drop, split]

/-- A piece of one element. -/
theorem all_of_one {α : Type} {list : List α} {check : α → Bool} {x : α} (one : list = [x]) (ok : check x = true) :
    list.all check = true := by
  rw [one, List.all_cons, List.all_nil, ok, Bool.and_self]

/-- The wait states of a program, by ranges of its program counter. -/
theorem unspaced_of_chunks {target : AMDGPU.Target} {program : Program} {length : Nat} (size count : Nat)
    (enough : length.ble (size * count) = true)
    (parts : ∀ k < count, (List.range' (size * k) size).all (Instr.spacedAt target program) = true) :
    Instr.unspaced target program length = [] := by
  have enough := Nat.le_of_ble_eq_true enough
  refine List.filter_eq_nil_iff.mpr fun pc member => ?_
  have inside := List.mem_range.mp member
  have positive : 0 < size := by
    rcases Nat.eq_zero_or_pos size with rfl | positive
    · omega
    · exact positive
  have split := Nat.div_add_mod pc size
  have rest := Nat.mod_lt pc positive
  have here := List.all_eq_true.mp (parts (pc / size) (Nat.div_lt_of_lt_mul (by omega))) pc
    (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp [here]

theorem formsOk_of_chunks {G : Graph} {known : Nat → Known} {depth waves : Nat} {forms : Forms} (size count : Nat)
    (enough : forms.length.ble (size * count) = true)
    (parts : ∀ k < count, formsOk G known depth waves ((forms.drop (size * k)).take size) = true) :
    formsOk G known depth waves forms = true :=
  all_of_chunks size count enough parts

theorem placesOk_of_chunks {G : Graph} {known : Nat → Known} {depth waves : Nat} {places : Places} (size count : Nat)
    (enough : places.length.ble (size * count) = true)
    (parts : ∀ k < count, placesOk G known depth waves ((places.drop (size * k)).take size) = true) :
    placesOk G known depth waves places = true :=
  all_of_chunks size count enough parts

/-- One more place in front of a list of places. -/
theorem placesOk_cons {G : Graph} {known : Nat → Known} {depth waves : Nat} {place : Id × (Nat → Nat → Nat)}
    {places : Places} (first : placesOk G known depth waves [place] = true)
    (rest : placesOk G known depth waves places = true) : placesOk G known depth waves (place :: places) = true := by
  unfold placesOk at first rest ⊢
  rw [List.all_cons, List.all_nil, Bool.and_true] at first
  rw [List.all_cons, first, rest, Bool.and_self]

namespace LdsTables

variable {tables : LdsTables} {G : Graph} {events : List Event}

/-- The accesses of a list of events. -/
def accessesOk (tables : LdsTables) (G : Graph) (events : List Event) : Bool :=
  events.all fun event => ldsEventSpares tables.storing event && (!covers event ||
    ldsEventOk G tables.places tables.waves tables.bytes tables.storing event)

theorem sites_of_parts (places : placesOk G tables.known tables.depth tables.waves tables.places = true)
    (accesses : tables.accessesOk G events = true)
    (intervals : tables.storing.all (tables.writersListed G events) = true) : tables.sitesOk G events = true := by
  unfold accessesOk at accesses
  simp only [List.all_eq_true, Bool.and_eq_true] at accesses
  unfold sitesOk
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨places, List.all_eq_true.mpr fun event member => (accesses event member).1⟩,
    List.all_eq_true.mpr fun event member => (accesses event member).2⟩, intervals⟩

theorem sites_of_check (ok : tables.check G events = true) : tables.sitesOk G events = true := by
  unfold check at ok
  unfold sitesOk
  simp only [Bool.and_eq_true] at ok ⊢
  refine ⟨ok.1, List.all_eq_true.mpr fun interval member => ?_⟩
  have each := List.all_eq_true.mp ok.2 interval member
  unfold checkInterval at each
  exact (Bool.and_eq_true_iff.mp each).1

theorem check_of_parts (places : placesOk G tables.known tables.depth tables.waves tables.places = true)
    (accesses : tables.accessesOk G events = true)
    (intervals : tables.storing.all (tables.checkInterval G events) = true) : tables.check G events = true := by
  unfold accessesOk at accesses
  simp only [List.all_eq_true, Bool.and_eq_true] at accesses
  unfold check
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨places, List.all_eq_true.mpr fun event member => (accesses event member).1⟩,
    List.all_eq_true.mpr fun event member => (accesses event member).2⟩, intervals⟩

/-- An interval whose lanes exchange operands, wave by wave. -/
theorem checkInterval_of_waves {interval : Nat} (swapped : tables.swapped.contains interval = true)
    (listed : tables.writersListed G events interval = true)
    (waves : ∀ wave < tables.waves, swappedOk.waveOk tables G interval events wave = true) :
    tables.checkInterval G events interval = true := by
  unfold checkInterval swappedOk
  rw [listed, swapped, cond_true, Bool.true_and, List.all_eq_true]
  exact fun wave member => waves wave (List.mem_range.mp member)

/-- `swappedOk.waveOk` for the lanes `first ≤ lane < first + count` of a wave. -/
def lanesOk (tables : LdsTables) (G : Graph) (interval : Nat) (events : List Event) (wave first count : Nat) : Bool :=
  (List.range' first count).all fun lane =>
    force (tables.canon interval lane) fun other => other.beq lane ||
      G.agreeLinks (tables.known wave) tables.numbers tables.depth (Fin.ofNat 64 other) (Fin.ofNat 64 lane) []
          tables.links &&
        (stores interval events).all fun store => store.2.all fun entry =>
          G.agreeNumbers (tables.known wave) tables.numbers
            (isLink (Fin.ofNat 64 other) (Fin.ofNat 64 lane) tables.links) tables.depth (Fin.ofNat 64 other)
            (Fin.ofNat 64 lane) entry.2 entry.2

theorem lanesOk_append {interval wave first m n : Nat} (front : lanesOk tables G interval events wave first m = true)
    (back : lanesOk tables G interval events wave (first + m) n = true) :
    lanesOk tables G interval events wave first (m + n) = true := by
  unfold lanesOk at front back ⊢
  rw [← List.range'_append_1, List.all_append, front, back, Bool.and_self]

/-- The lanes of a wave in three parts. Lanes that store their own word need no evaluation, so the first part is long. -/
theorem waveOk_of_lanes {interval wave : Nat} (first : lanesOk tables G interval events wave 0 43 = true)
    (second : lanesOk tables G interval events wave 43 11 = true)
    (third : lanesOk tables G interval events wave 54 10 = true) :
    swappedOk.waveOk tables G interval events wave = true := by
  have all := lanesOk_append (lanesOk_append first second) third
  unfold lanesOk at all
  unfold swappedOk.waveOk
  rw [List.range_eq_range']
  exact all

theorem accessesOk_of_chunks (size count : Nat) (enough : events.length.ble (size * count) = true)
    (parts : ∀ k < count, tables.accessesOk G ((events.drop (size * k)).take size) = true) :
    tables.accessesOk G events = true :=
  all_of_chunks size count enough parts

end LdsTables

end AMDGPU.Symbolic
