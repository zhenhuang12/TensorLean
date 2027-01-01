import AMDGPU.Frontend.KernelUniqueCases
import AMDGPU.Frontend.MemorySpec

/-! Loaded sections, variables and several kernels in one file. -/

namespace AMDGPU.Frontend

open Bytes

/-! ### Checks over lists -/

theorem ordered_ok : ∀ {segments : List Segment} {stop : Nat},
    File.requireOrdered stop segments = .ok () →
      (∀ s ∈ segments, stop ≤ s.address) ∧
      ((∀ s ∈ segments, s.size ≤ s.memory) →
        segments.Pairwise fun a b => a.address + a.memory ≤ b.address) := by
  intro segments
  induction segments with
  | nil => intro _ _; exact ⟨by simp, fun _ => .nil⟩
  | cons first rest ih =>
    intro stop checked
    unfold File.requireOrdered at checked
    obtain ⟨_, low, checked⟩ := Result.bind_ok checked
    have low : stop ≤ first.address := of_decide_eq_true (require_ok low)
    obtain ⟨above, apart⟩ := ih checked
    refine ⟨fun s member => ?_, fun sizes => .cons above
      (apart fun s member => sizes s (List.mem_cons_of_mem _ member))⟩
    rcases List.mem_cons.1 member with rfl | member
    · exact low
    · have := above s member
      omega

theorem apart_ok : ∀ {sections : List Section} {stop : Nat}, File.requireApart stop sections = .ok () →
    (∀ s ∈ sections, stop ≤ s.address) ∧
      sections.Pairwise fun a b => a.address + a.size ≤ b.address := by
  intro sections
  induction sections with
  | nil => intro _ _; exact ⟨by simp, .nil⟩
  | cons first rest ih =>
    intro stop checked
    unfold File.requireApart at checked
    obtain ⟨_, low, checked⟩ := Result.bind_ok checked
    have low : stop ≤ first.address := of_decide_eq_true (require_ok low)
    obtain ⟨above, apart⟩ := ih checked
    refine ⟨fun s member => ?_, .cons above apart⟩
    rcases List.mem_cons.1 member with rfl | member
    · exact low
    · have := above s member
      omega

theorem symbols_apart_ok : ∀ {symbols : List Symbol}, File.requireSymbolsApart symbols = .ok () →
    symbols.Pairwise fun a b => File.apart a b = true := by
  intro symbols
  induction symbols with
  | nil => intro _; exact .nil
  | cons first rest ih =>
    intro checked
    unfold File.requireSymbolsApart at checked
    split at checked
    · cases checked
    · rename_i none
      refine .cons (fun other member => ?_) (ih checked)
      simpa using List.find?_eq_none.1 none other member

theorem symbols_separate {symbols : List Symbol} (all : symbols.Pairwise fun a b => File.apart a b = true)
    {a b : Symbol} (inA : a ∈ symbols) (inB : b ∈ symbols) (differ : a ≠ b) :
    a.address + max 1 a.size ≤ b.address ∨ b.address + max 1 b.size ≤ a.address := by
  obtain ⟨i, smallI, rfl⟩ := List.getElem_of_mem inA
  obtain ⟨j, smallJ, rfl⟩ := List.getElem_of_mem inB
  have apart := List.pairwise_iff_getElem.1 all
  rcases Nat.lt_trichotomy i j with less | rfl | more
  · exact of_decide_eq_true (apart i j smallI smallJ less)
  · exact absurd rfl differ
  · exact (of_decide_eq_true (apart j i smallJ smallI more)).symm

/-! ### The container -/

theorem segment_size {file : File} {segments : List Segment} (read : file.segments = .ok segments)
    {s : Segment} (member : s ∈ segments) : s.size ≤ s.memory := by
  obtain ⟨table, _, read⟩ := Result.bind_ok read
  obtain ⟨number, _, read⟩ := Result.bind_ok read
  obtain ⟨list, all, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  cases read
  obtain ⟨_, each⟩ := mapM_range all
  obtain ⟨index, small, here⟩ := List.getElem_of_mem member
  have made := each index s (by rw [List.getElem?_eq_getElem small, here])
  unfold File.segment at made
  obtain ⟨header, _, made⟩ := Result.bind_ok made
  dsimp only at made
  obtain ⟨_, _, made⟩ := Result.bind_ok made
  obtain ⟨_, bounds, made⟩ := Result.bind_ok made
  cases made
  have bounds := require_ok bounds
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
  exact bounds.2

theorem segments_ok {file : File} {segments : List Segment} (read : file.segments = .ok segments) :
    (segments.filter File.isLoad).Pairwise fun a b => a.address + a.memory ≤ b.address := by
  have sizes := fun s => segment_size read (s := s)
  obtain ⟨table, _, read⟩ := Result.bind_ok read
  obtain ⟨number, _, read⟩ := Result.bind_ok read
  obtain ⟨list, _, read⟩ := Result.bind_ok read
  obtain ⟨_, ordered, read⟩ := Result.bind_ok read
  cases read
  exact (ordered_ok ordered).2 fun s member => sizes s (List.mem_of_mem_filter member)

theorem container_checks {file : File} {c : Container} (read : file.container = .ok c) :
    (∀ s ∈ c.sections, File.checkPlace c.segments s = .ok ()) ∧
    ((c.sections.filter (·.isLoaded)).Pairwise fun a b => a.address + a.size ≤ b.address) ∧
    c.symbols.Pairwise fun a b => File.apart a b = true := by
  unfold File.container at read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, placed, read⟩ := Result.bind_ok read
  obtain ⟨_, apart, read⟩ := Result.bind_ok read
  iterate 5 obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, symbolsAt, read⟩ := Result.bind_ok read
  cases read
  refine ⟨forM_ok placed, (apart_ok apart).2, ?_⟩
  iterate 6 obtain ⟨_, _, symbolsAt⟩ := Result.bind_ok symbolsAt
  obtain ⟨_, symbolsApart, symbolsAt⟩ := Result.bind_ok symbolsAt
  iterate 4 obtain ⟨_, _, symbolsAt⟩ := Result.bind_ok symbolsAt
  cases symbolsAt
  exact symbols_apart_ok symbolsApart

/-- The segment that has an address is the one whose bytes are there. -/
theorem initialByte_of {file : File} {segments : List Segment} {s : Segment} {address : Nat}
    (apart : (segments.filter File.isLoad).Pairwise fun a b => a.address + a.memory ≤ b.address)
    (member : s ∈ segments) (loaded : File.isLoad s = true) (low : s.address ≤ address)
    (high : address < s.address + s.memory) :
    file.initialByte segments address =
      some (if address < s.address + s.size then file.field (s.offset + (address - s.address)) 1 else 0) := by
  unfold File.initialByte
  cases found : segments.find? fun s => File.isLoad s &&
      decide (s.address ≤ address ∧ address < s.address + s.memory) with
  | none =>
    have := List.find?_eq_none.1 found s member
    simp [loaded, low, high] at this
  | some other =>
    have holds := List.find?_some found
    have inside := List.mem_of_find?_eq_some found
    simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
    obtain ⟨i, inI, atI⟩ := List.getElem_of_mem (List.mem_filter.2 ⟨member, loaded⟩)
    obtain ⟨j, inJ, atJ⟩ := List.getElem_of_mem (List.mem_filter.2 ⟨inside, holds.1⟩)
    have order := List.pairwise_iff_getElem.1 apart
    have same : s = other := by
      rcases Nat.lt_trichotomy i j with less | rfl | more
      · have := order i j inI inJ less
        rw [atI, atJ] at this
        omega
      · exact atI.symm.trans atJ
      · have := order j i inJ inI more
        rw [atI, atJ] at this
        omega
    subst same
    rfl

theorem loaded_sections_expected : LoadedSectionsExpected := by
  intro file c read
  obtain ⟨_, segmentsAt, _⟩ := container_ok read
  obtain ⟨placed, sectionsApart, _⟩ := container_checks read
  have apart := segments_ok segmentsAt
  refine ⟨fun s member loaded i small => ?_, sectionsApart⟩
  have checked := placed s member
  have isLoaded : s.isLoaded = true := beq_iff_eq.2 loaded
  unfold File.checkPlace at checked
  rw [isLoaded] at checked
  simp only [Bool.not_true, Bool.false_eq_true, if_false] at checked
  split at checked
  · rename_i zero
    have zero : s.kind = 8 := beq_iff_eq.1 zero
    obtain ⟨segment, inside, holds⟩ := List.any_eq_true.1 (require_ok checked)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
    rw [initialByte_of apart inside holds.1.1 (by omega) (by omega), if_pos zero, if_neg (by omega)]
  · rename_i bytes
    have bytes : s.kind ≠ 8 := fun same => bytes (beq_iff_eq.2 same)
    split at checked
    · cases checked
    · rename_i offset found
      have same : offset = s.offset := beq_iff_eq.1 (require_ok checked)
      unfold File.place at found
      split at found
      · rename_i segment only
        obtain ⟨inside, holds, _⟩ := filter_single only
        obtain ⟨_, _, found⟩ := Result.bind_ok found
        cases found
        simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
        have sizes : segment.address + segment.size ≤ segment.address + segment.memory :=
          Nat.add_le_add_left (segment_size segmentsAt inside) _
        rw [initialByte_of apart inside holds.1 (by omega) (by omega), if_neg bytes, if_pos (by omega)]
        congr 2
        omega
      · cases found
      · cases found

theorem variables_expected : VariablesExpected := by
  intro file c read v member
  obtain ⟨sectionsAt, _, symbolsAt, _⟩ := container_ok read
  obtain ⟨_, _, _, _, _, _, distinct, checked⟩ := symbols_ok symbolsAt
  obtain ⟨_, _, apart⟩ := container_checks read
  obtain ⟨s, chosen, rfl⟩ := List.mem_map.1 member
  obtain ⟨inside, isVariable⟩ := List.mem_filter.1 chosen
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at isVariable
  have check := checked s inside
  unfold File.checkSymbol at check
  split at check
  swap
  · cases check
  rename_i owner there
  obtain ⟨_, form, check⟩ := Result.bind_ok check
  have form := require_ok form
  have bounds := require_ok check
  simp only [File.symbolForm, isVariable.1, isVariable.2, Bool.false_eq_true, if_false, Bool.and_eq_true,
    beq_iff_eq] at form
  simp only [isVariable.1, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at bounds
  have positive : 0 < s.size := by simpa using bounds.1.1.1
  have ownerIn := List.mem_of_getElem? there
  obtain ⟨kind, flags⟩ := check_form (kind := 8) (flags := [3])
    ((sections_ok sectionsAt).2.2 _ _ there).2.1 (by rw [form.2.1]; decide)
  have flags := List.mem_singleton.1 flags
  have bytes := (loaded_sections_expected file c read).1 owner ownerIn (by rw [flags])
  refine ⟨positive, fun i small => ?_, ⟨owner, ownerIn, form.2.1, bounds.1.1.2, bounds.2⟩,
    s, inside, rfl, rfl, rfl, fun other otherIn differs => ?_⟩
  · dsimp only at small ⊢
    have := bytes (s.address - owner.address + i) (by omega)
    rw [if_pos kind] at this
    rw [← this]
    congr 1
    omega
  · have ne : other ≠ s := fun same => differs (congrArg Symbol.name same)
    have separate := symbols_separate apart otherIn inside ne
    dsimp only
    omega

/-! ### Several kernels -/

/-- The symbol that a kernel is read from. -/
theorem kernel_function {file : File} {name : String} {k : Kernel} (read : file.kernel name = .ok k) :
    file.target = .ok k.id ∧ ∃ c s, file.container = .ok c ∧ s ∈ c.symbols ∧ s.name = name ∧
      s.address = k.address := by
  unfold File.kernel File.kernelIn at read
  obtain ⟨id, target, read⟩ := Result.bind_ok read
  obtain ⟨c, contained, read⟩ := Result.bind_ok read
  obtain ⟨_, _, symbolsAt, _⟩ := container_ok contained
  dsimp only at read
  obtain ⟨⟨function, text⟩, functionAt, read⟩ := Result.bind_ok read
  iterate 13 obtain ⟨_, _, read⟩ := Result.bind_ok read
  split at read
  swap
  · cases read
  iterate 8 obtain ⟨_, _, read⟩ := Result.bind_ok read
  cases read
  obtain ⟨_, _, _, _, length, each, distinct, _⟩ := symbols_ok symbolsAt
  obtain ⟨member, named, _⟩ :=
    symbol_defined (tableIndex := 0) (namesIndex := 0) length each distinct functionAt
  exact ⟨target, c, function, contained, member, named, rfl⟩

theorem kernels_apart_expected : KernelsApartExpected := by
  intro file first second a b readA readB differ
  obtain ⟨targetA, c, s, contained, inS, nameS, addressS⟩ := kernel_function readA
  obtain ⟨targetB, c', t, contained', inT, nameT, addressT⟩ := kernel_function readB
  cases contained.symm.trans contained'
  have id : a.id = b.id := by
    have := targetA.symm.trans targetB
    simpa using this
  have separate : a.address ≠ b.address := by
    have ne : s ≠ t := fun same => differ (by rw [← nameS, ← nameT, same])
    have := symbols_separate (container_checks contained).2.2 inS inT ne
    omega
  obtain ⟨text, _, table, names, _, _, _, _, _, textIs, _, tableIs, namesIs, _, _, _, definedA, _, endsA,
    offsetA, _⟩ := kernel_expected file first a readA
  obtain ⟨text', _, table', names', _, _, _, _, _, textIs', _, tableIs', namesIs', _, _, _, definedB, _,
    endsB, offsetB, _⟩ := kernel_expected file second b readB
  obtain rfl := section_unique textIs textIs'
  obtain rfl := section_unique tableIs tableIs'
  obtain ⟨i, symbolA, _⟩ := definedA
  obtain ⟨j, symbolB, _⟩ := definedB
  have lowA := symbolA.2.2.2.2.2.1
  have lowB := symbolB.2.2.2.2.2.1
  have after : a.address < b.address → a.address + 4 * a.words.length ≤ b.address :=
    endsA.2.2.2 j _ symbolB
  have before : b.address < a.address → b.address + 4 * b.words.length ≤ a.address :=
    endsB.2.2.2 i _ symbolA
  refine ⟨id, ?_, ?_⟩ <;> omega

end AMDGPU.Frontend
