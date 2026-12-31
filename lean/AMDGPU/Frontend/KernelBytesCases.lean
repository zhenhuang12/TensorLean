import AMDGPU.Frontend.KernelBytesSpec
import AMDGPU.Frontend.LexCases

/-! What the reader returns for a kernel is what the bytes of the file say. -/

namespace AMDGPU.Frontend

open Bytes

/-! ### Steps of the reader -/

theorem mapM_pairs {α β : Type} {step : α → Result β} : ∀ {list : List α} {found : List β},
    list.mapM step = .ok found → List.Forall₂ (fun a b => step a = .ok b) list found := by
  intro list
  induction list with
  | nil => intro found made; cases made; exact .nil
  | cons first rest ih =>
    intro found made
    rw [List.mapM_cons] at made
    obtain ⟨own, here, made⟩ := Result.bind_ok made
    obtain ⟨later, tail, made⟩ := Result.bind_ok made
    cases made
    exact .cons here (ih tail)

/-- The results for the numbers below `count`, by their position. -/
theorem mapM_range {β : Type} {step : Nat → Result β} {count : Nat} {found : List β}
    (made : (List.range count).mapM step = .ok found) :
    found.length = count ∧ ∀ index value, found[index]? = some value → step index = .ok value := by
  have all := mapM_pairs made
  have same := all.length_eq
  rw [List.length_range] at same
  refine ⟨same.symm, fun index value here => ?_⟩
  obtain ⟨small, rfl⟩ := List.getElem?_eq_some_iff.1 here
  have := List.forall₂_iff_get.1 all
  have := this.2 index (by simpa [same] using small) small
  simpa using this

theorem forM_ok {α : Type} {step : α → Result Unit} : ∀ {list : List α},
    list.forM step = .ok () → ∀ a ∈ list, step a = .ok () := by
  intro list
  induction list with
  | nil => simp
  | cons first rest ih =>
    intro made a member
    obtain ⟨_, own, later⟩ := Result.bind_ok made
    rcases List.mem_cons.1 member with rfl | member
    · exact own
    · exact ih later a member

theorem read_ok {file : File} {offset count value : Nat} (read : file.read offset count = .ok value) :
    offset + count ≤ file.size ∧ value = file.field offset count :=
  (read_expected _ _ _ _).1 read

theorem expect_ok {file : File} {offset count expected : Nat} {what : String}
    (h : file.expect offset count expected what = .ok ()) : file.field offset count = expected := by
  obtain ⟨value, read, same⟩ := Result.bind_ok h
  rw [← (read_ok read).2]
  exact beq_iff_eq.1 (require_ok same)

/-- A part of a field is a field. -/
theorem field_part (file : File) (offset count start width : Nat) (inside : start + width ≤ count) :
    file.field offset count >>> (8 * start) % 2 ^ (8 * width) = file.field (offset + start) width := by
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_field]
  by_cases small : bit < 8 * width
  · simp only [small, decide_true, Bool.true_and, show 8 * start + bit < 8 * count by omega]
    congr 1; omega
  · simp [small]

theorem filter_single {α : Type} {list : List α} {condition : α → Bool} {found : α}
    (only : list.filter condition = [found]) :
    found ∈ list ∧ condition found = true ∧ ∀ other ∈ list, condition other = true → other = found := by
  have member : ∀ other, other ∈ list ∧ condition other = true ↔ other = found := by
    intro other
    have := congrArg (other ∈ ·) only
    simpa using this
  exact ⟨((member found).2 rfl).1, ((member found).2 rfl).2, fun other inside holds =>
    (member other).1 ⟨inside, holds⟩⟩

/-! ### Names -/

theorem toNat_ofNat : ∀ byte < 128, (Char.ofNat byte).toNat = byte := by decide

theorem terminated_name {file : File} {stop : Nat} : ∀ {fuel offset : Nat} {bytes : List Nat},
    file.terminated stop fuel offset = .ok bytes → NameAt file offset (bytes.map Char.ofNat) := by
  intro fuel
  induction fuel with
  | zero => intro offset bytes read; cases read
  | succ fuel ih =>
    intro offset bytes read
    unfold File.terminated at read
    obtain ⟨_, _, read⟩ := Result.bind_ok read
    split at read
    · rename_i zero
      cases read
      exact zero
    · rename_i positive
      obtain ⟨_, small, read⟩ := Result.bind_ok read
      obtain ⟨rest, later, read⟩ := Result.bind_ok read
      cases read
      have small := of_decide_eq_true (require_ok small)
      have same := toNat_ofNat _ small
      exact ⟨same.symm, by rw [same]; exact positive, ih later⟩

theorem nameAt_ok {file : File} {table size index : Nat} {name : String}
    (read : file.nameAt table size index = .ok name) : NameAt file (table + index) name.toList := by
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨bytes, found, read⟩ := Result.bind_ok read
  cases read
  rw [String.toList_ofList]
  exact terminated_name found

theorem name_unique {file : File} : ∀ {first second : List Char} {offset : Nat},
    NameAt file offset first → NameAt file offset second → first = second := by
  intro first
  induction first with
  | nil =>
    intro second offset one two
    cases second with
    | nil => rfl
    | cons char rest => exact absurd (two.1.symm.trans one) two.2.1
  | cons char rest ih =>
    intro second offset one two
    cases second with
    | nil => exact absurd (one.1.symm.trans two) one.2.1
    | cons other later =>
      rw [Char.toNat_inj.1 (one.1.symm.trans two.1), ih one.2.2 two.2.2]

/-! ### Sections -/

theorem distinct_ok {α : Type} {what : String} {name : α → String} {place : α → Nat} :
    ∀ {list : List α}, requireDistinct what name place list = .ok () →
      list.Pairwise fun a b => name a ≠ name b := by
  intro list
  induction list with
  | nil => intro _; exact .nil
  | cons first rest ih =>
    intro checked
    unfold requireDistinct at checked
    split at checked
    · cases checked
    · rename_i none
      refine .cons (fun other member same => ?_) (ih checked)
      simpa [same] using List.find?_eq_none.1 none other member

/-- A section of the list is the header at its position. -/
def Listed (file : File) (index : Nat) (s : Section) : Prop :=
  let header := sectionHeader file index
  s.header = header ∧ s.check = .ok () ∧ NameAt file (sectionName file index) s.name.toList ∧
  file.field (header + 4) 4 = s.kind ∧ file.field (header + 8) 8 = s.flags ∧
  file.field (header + 16) 8 = s.address ∧ file.field (header + 24) 8 = s.offset ∧
  file.field (header + 32) 8 = s.size

theorem sections_ok {file : File} {sections : List Section} (read : file.sections = .ok sections) :
    sections.length = file.field 60 2 ∧ (sections.Pairwise fun a b => a.name ≠ b.name) ∧
    ∀ index s, sections[index]? = some s → Listed file index s := by
  obtain ⟨table, tableAt, read⟩ := Result.bind_ok read
  obtain ⟨count, countAt, read⟩ := Result.bind_ok read
  obtain ⟨namesIndex, namesAt, read⟩ := Result.bind_ok read
  obtain ⟨nameTable, nameTableAt, read⟩ := Result.bind_ok read
  obtain ⟨nameSize, _, read⟩ := Result.bind_ok read
  obtain ⟨found, all, read⟩ := Result.bind_ok read
  obtain ⟨_, distinct, read⟩ := Result.bind_ok read
  cases read
  obtain rfl := (read_ok tableAt).2
  obtain rfl := (read_ok countAt).2
  obtain rfl := (read_ok namesAt).2
  obtain rfl := (read_ok nameTableAt).2
  obtain ⟨length, each⟩ := mapM_range all
  refine ⟨length, distinct_ok distinct, fun index s here => ?_⟩
  have made := each index s here
  unfold File.sectionHeader at made
  obtain ⟨header, headerAt, made⟩ := Result.bind_ok made
  obtain rfl := (read_ok headerAt).2
  dsimp only at made
  obtain ⟨name, named, made⟩ := Result.bind_ok made
  obtain ⟨_, _, made⟩ := Result.bind_ok made
  obtain ⟨_, checked, made⟩ := Result.bind_ok made
  cases made
  have part := fun start width inside => field_part file (file.field 40 8 + 64 * index) 64 start width inside
  have named := nameAt_ok named
  refine ⟨rfl, checked, ?_, (part 4 4 (by omega)).symm, (part 8 8 (by omega)).symm,
    (part 16 8 (by omega)).symm, (part 24 8 (by omega)).symm, (part 32 8 (by omega)).symm⟩
  have := part 0 4 (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at this
  rwa [show 8 * 0 = 0 from rfl, this] at named

def extentOf (index : Nat) (s : Section) : Extent := ⟨index, s.address, s.offset, s.size⟩

theorem listed_unique {sections : List Section} (distinct : sections.Pairwise fun a b => a.name ≠ b.name)
    {i j : Nat} {a b : Section} (one : sections[i]? = some a) (two : sections[j]? = some b)
    (same : a.name = b.name) : i = j ∧ a = b := by
  obtain ⟨inI, rfl⟩ := List.getElem?_eq_some_iff.1 one
  obtain ⟨inJ, rfl⟩ := List.getElem?_eq_some_iff.1 two
  have apart := List.pairwise_iff_getElem.1 distinct
  rcases Nat.lt_trichotomy i j with less | rfl | more
  · exact absurd same (apart i j inI inJ less)
  · exact ⟨rfl, rfl⟩
  · exact absurd same.symm (apart j i inJ inI more)

/-- A listed section with a known name is the section the statement names. -/
theorem section_is {file : File} {sections : List Section} (read : file.sections = .ok sections)
    {index : Nat} {s : Section} (here : sections[index]? = some s) :
    SectionIs file s.name s.kind s.flags (extentOf index s) := by
  obtain ⟨length, distinct, listed⟩ := sections_ok read
  obtain ⟨_, _, named, kind, flags, address, offset, size⟩ := listed index s here
  obtain ⟨small, _⟩ := List.getElem?_eq_some_iff.1 here
  refine ⟨by simpa [extentOf, length] using small, named, fun other inside also => ?_, kind, flags,
    address, offset, size⟩
  rw [← length] at inside
  have there := List.getElem?_eq_getElem inside
  exact (listed_unique distinct there here
    (String.toList_inj.1 (name_unique (listed other _ there).2.2.1 also))).1

theorem section_listed {sections : List Section} {name : String} {s : Section}
    (found : File.section_ sections name = .ok s) :
    ∃ index : Nat, sections[index]? = some s ∧ s.name = name := by
  unfold File.section_ at found
  split at found
  · rename_i only
    cases found
    obtain ⟨member, named, _⟩ := filter_single only
    obtain ⟨index, inside, here⟩ := List.getElem_of_mem member
    exact ⟨index, by rw [List.getElem?_eq_getElem inside, here], beq_iff_eq.1 named⟩
  · cases found
  · cases found

/-- Type and flags of a checked section of known form. -/
theorem check_form {s : Section} (checked : s.check = .ok ()) {kind : Nat} {flags : List Nat}
    (form : sectionForm? s.name = some (kind, flags)) : s.kind = kind ∧ s.flags ∈ flags := by
  unfold Section.check at checked
  rw [form] at checked
  obtain ⟨_, own, _⟩ := Result.bind_ok checked
  simpa using require_ok own

/-! ### Symbols -/

/-- A symbol of the list is the entry at `index` of its table. -/
def Entry (file : File) (table names : Section) (index : Nat) (s : Symbol) : Prop :=
  let entry := table.offset + 24 * index
  s.entry = entry ∧ NameAt file (names.offset + file.field entry 4) s.name.toList ∧
  file.field (entry + 4) 1 = 16 * s.binding + s.kind ∧ s.kind < 16 ∧
  file.field (entry + 6) 2 = s.sectionIndex ∧ file.field (entry + 8) 8 = s.address

theorem symbolsOf_ok {file : File} {sections : List Section} {table : Section} {strings : String}
    {symbols : List Symbol} (read : file.symbolsOf sections table strings = .ok symbols) :
    ∃ names, File.section_ sections strings = .ok names ∧ symbols.length + 1 = table.size / 24 ∧
      ∀ index s, symbols[index]? = some s → Entry file table names (index + 1) s := by
  obtain ⟨names, found, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, sizes, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨list, all, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  cases read
  have sizes := require_ok sizes
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at sizes
  obtain ⟨length, each⟩ := mapM_range all
  refine ⟨names, found, by omega, fun index s here => ?_⟩
  have made := each index s here
  unfold File.symbolAt at made
  obtain ⟨entry, entryAt, made⟩ := Result.bind_ok made
  obtain rfl := (read_ok entryAt).2
  dsimp only at made
  obtain ⟨name, named, made⟩ := Result.bind_ok made
  cases made
  have part := fun start width inside =>
    field_part file (table.offset + 24 * (index + 1)) 24 start width inside
  have named := nameAt_ok named
  have first := part 0 4 (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at first
  rw [show 8 * 0 = 0 from rfl, first] at named
  refine ⟨rfl, named, ?_, Nat.mod_lt _ (by decide), (part 6 2 (by omega)).symm,
    (part 8 8 (by omega)).symm⟩
  rw [← part 4 1 (by omega)]
  exact (Nat.div_add_mod _ 16).symm

theorem symbols_ok {file : File} {sections : List Section} {symbols : List Symbol}
    (read : file.symbols sections = .ok symbols) :
    ∃ table names, File.section_ sections ".dynsym" = .ok table ∧
      File.section_ sections ".dynstr" = .ok names ∧ symbols.length + 1 = table.size / 24 ∧
      (∀ index s, symbols[index]? = some s → Entry file table names (index + 1) s) ∧
      (symbols.Pairwise fun a b => a.name ≠ b.name) ∧
      ∀ s ∈ symbols, File.checkSymbol sections s = .ok () := by
  obtain ⟨table, tableAt, read⟩ := Result.bind_ok read
  obtain ⟨found, all, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, distinct, read⟩ := Result.bind_ok read
  obtain ⟨_, checked, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  cases read
  obtain ⟨names, namesAt, length, each⟩ := symbolsOf_ok all
  exact ⟨table, names, tableAt, namesAt, length, each, distinct_ok distinct, forM_ok checked⟩

/-- What the check of a symbol says about the section that owns it. -/
theorem checkSymbol_ok {sections : List Section} {s : Symbol}
    (checked : File.checkSymbol sections s = .ok ()) :
    ∃ owner, sections[s.sectionIndex]? = some owner ∧ File.symbolForm owner s = true ∧
      owner.address ≤ s.address ∧ s.address < owner.address + owner.size := by
  unfold File.checkSymbol at checked
  split at checked
  · rename_i owner here
    obtain ⟨_, form, checked⟩ := Result.bind_ok checked
    have bounds := require_ok checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
    exact ⟨owner, here, require_ok form, bounds.1.1.2, bounds.1.2⟩
  · cases checked

theorem symbol_is {file : File} {table names owner : Section} {tableIndex index : Nat} {s : Symbol}
    (entry : Entry file table names index s) (positive : 0 < index) (small : index < table.size / 24)
    (binding : s.binding = 1) (low : owner.address ≤ s.address)
    (high : s.address < owner.address + owner.size) :
    SymbolIs file (extentOf tableIndex table) (extentOf s.sectionIndex owner) index s.kind s.address := by
  obtain ⟨_, _, info, _, place, address⟩ := entry
  rw [binding] at info
  exact ⟨positive, small, info, place, address, low, high⟩

theorem symbol_defined {file : File} {sections : List Section} {symbols : List Symbol}
    {table names : Section} {tableIndex namesIndex : Nat} {name : String} {kind : Nat} {s : Symbol}
    {owner : Section} (length : symbols.length + 1 = table.size / 24)
    (each : ∀ index s, symbols[index]? = some s → Entry file table names (index + 1) s)
    (distinct : symbols.Pairwise fun a b => a.name ≠ b.name)
    (found : File.symbol sections symbols name kind = .ok (s, owner)) :
    s ∈ symbols ∧ s.name = name ∧ s.kind = kind ∧ sections[s.sectionIndex]? = some owner ∧
    DefinedAt file (extentOf tableIndex table) (extentOf namesIndex names)
      (extentOf s.sectionIndex owner) name kind s.address := by
  unfold File.symbol at found
  split at found
  swap
  · cases found
  swap
  · cases found
  rename_i only same
  split at found
  swap
  · cases found
  rename_i place there
  obtain ⟨_, checks, found⟩ := Result.bind_ok found
  obtain ⟨_, bounds, found⟩ := Result.bind_ok found
  cases found
  have checks := require_ok checks
  have bounds := require_ok bounds
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checks bounds
  obtain ⟨member, named, _⟩ := filter_single same
  have named := beq_iff_eq.1 named
  obtain ⟨index, inside, here⟩ := List.getElem_of_mem member
  have at_ : symbols[index]? = some s := by rw [List.getElem?_eq_getElem inside, here]
  have entry := each index s at_
  refine ⟨member, named, checks.1, there, index + 1, ?_, ?_, fun other positive small also => ?_⟩
  · rw [← checks.1]
    exact symbol_is entry (by omega) (by omega) checks.2 bounds.1.1 bounds.1.2
  · rw [← named]; exact entry.2.1
  · obtain ⟨other, rfl⟩ : ∃ smaller, other = smaller + 1 := ⟨other - 1, by omega⟩
    have small : other + 1 < table.size / 24 := small
    have inOther : other < symbols.length := by omega
    have there := each other _ (List.getElem?_eq_getElem inOther)
    have same : symbols[other].name = s.name := by
      rw [named]; exact String.toList_inj.1 (name_unique there.2.1 also)
    have apart := List.pairwise_iff_getElem.1 distinct
    subst here
    rcases Nat.lt_trichotomy other index with less | rfl | more
    · exact absurd same (apart other index inOther inside less)
    · rfl
    · exact absurd same.symm (apart index other inside inOther more)

/-! ### The end of the code -/

theorem codeEnd_ok (symbols : List Symbol) (sectionIndex address stop : Nat) :
    let result := File.codeEnd symbols sectionIndex address stop
    result ≤ stop ∧
    (result = stop ∨ ∃ s ∈ symbols, s.kind = 2 ∧ s.sectionIndex = sectionIndex ∧ address < s.address ∧
      result = s.address) ∧
    ∀ s ∈ symbols, s.kind = 2 → s.sectionIndex = sectionIndex → address < s.address →
      result ≤ s.address := by
  unfold File.codeEnd
  induction symbols generalizing stop with
  | nil => simp
  | cons first rest ih =>
    simp only [List.foldl_cons]
    split
    · rename_i next
      obtain ⟨low, made, least⟩ := ih (min stop first.address)
      refine ⟨low.trans (Nat.min_le_left ..), ?_, ?_⟩
      · rcases made with same | ⟨s, member, facts⟩
        · rcases Nat.le_total stop first.address with less | less
          · left; rw [same, Nat.min_eq_left less]
          · right
            exact ⟨first, List.mem_cons_self, next.1, next.2.1, next.2.2, by
              rw [same, Nat.min_eq_right less]⟩
        · exact .inr ⟨s, List.mem_cons_of_mem _ member, facts⟩
      · intro s member kind own after
        rcases List.mem_cons.1 member with rfl | member
        · exact low.trans (Nat.min_le_right ..)
        · exact least s member kind own after
    · rename_i other
      obtain ⟨low, made, least⟩ := ih stop
      refine ⟨low, made.imp_right fun ⟨s, member, facts⟩ => ⟨s, List.mem_cons_of_mem _ member, facts⟩,
        ?_⟩
      intro s member kind own after
      rcases List.mem_cons.1 member with rfl | member
      · exact absurd ⟨kind, own, after⟩ other
      · exact least s member kind own after

theorem code_ends {file : File} {sections : List Section} {symbols : List Symbol}
    {table names text : Section} {tableIndex textIndex address : Nat}
    (length : symbols.length + 1 = table.size / 24)
    (each : ∀ index s, symbols[index]? = some s → Entry file table names (index + 1) s)
    (checked : ∀ s ∈ symbols, File.checkSymbol sections s = .ok ())
    (textAt : sections[textIndex]? = some text) (inside : address < text.address + text.size) :
    CodeEnds file (extentOf tableIndex table) (extentOf textIndex text) address
      (File.codeEnd symbols textIndex address (text.address + text.size)) := by
  obtain ⟨low, made, least⟩ := codeEnd_ok symbols textIndex address (text.address + text.size)
  refine ⟨?_, low, ?_, ?_⟩
  · rcases made with same | ⟨s, _, _, _, after, same⟩
    · rw [same]; exact inside
    · rw [same]; exact after
  · rcases made with same | ⟨s, member, kind, own, after, same⟩
    · exact .inl same
    · right
      obtain ⟨owner, there, form, lowS, highS⟩ := checkSymbol_ok (checked s member)
      rw [own, textAt] at there
      cases there
      obtain ⟨index, small, here⟩ := List.getElem_of_mem member
      have entry := each index s (by rw [List.getElem?_eq_getElem small, here])
      have binding : s.binding = 1 := by
        unfold File.symbolForm at form
        simp only [Bool.and_eq_true, beq_iff_eq] at form
        exact form.1
      have is_ := symbol_is (tableIndex := tableIndex) entry (by omega) (by omega) binding lowS highS
      rw [kind, own] at is_
      exact ⟨index + 1, by rw [same]; exact is_⟩
  · rintro index next ⟨positive, small, info, own, place, _, _⟩ after
    obtain ⟨index, rfl⟩ : ∃ smaller, index = smaller + 1 := ⟨index - 1, by omega⟩
    have small : index + 1 < table.size / 24 := small
    have inside : index < symbols.length := by omega
    obtain ⟨_, _, info', low', own', place'⟩ := each index _ (List.getElem?_eq_getElem inside)
    have info := info'.symm.trans info
    have own := own'.symm.trans own
    have place := place'.symm.trans place
    rw [← place] at after ⊢
    exact least _ (List.getElem_mem inside) (by omega) own after

/-! ### Segments, target and descriptor -/

theorem place_ok {file : File} {segments : List Segment} (read : file.segments = .ok segments)
    {address count flags offset : Nat}
    (found : File.place segments address count flags = .ok offset) :
    Mapped file address offset count flags := by
  obtain ⟨table, tableAt, read⟩ := Result.bind_ok read
  obtain ⟨number, numberAt, read⟩ := Result.bind_ok read
  obtain ⟨list, all, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  cases read
  obtain rfl := (read_ok tableAt).2
  obtain rfl := (read_ok numberAt).2
  obtain ⟨length, each⟩ := mapM_range all
  unfold File.place at found
  split at found
  · rename_i s only
    obtain ⟨member, holds, _⟩ := filter_single only
    obtain ⟨_, flagged, found⟩ := Result.bind_ok found
    cases found
    simp only [Bool.and_eq_true, decide_eq_true_eq, File.isLoad, beq_iff_eq] at holds
    obtain ⟨index, small, here⟩ := List.getElem_of_mem member
    have made := each index s (by rw [List.getElem?_eq_getElem small, here])
    unfold File.segment at made
    obtain ⟨header, headerAt, made⟩ := Result.bind_ok made
    obtain rfl := (read_ok headerAt).2
    dsimp only at made
    obtain ⟨_, _, made⟩ := Result.bind_ok made
    obtain ⟨_, _, made⟩ := Result.bind_ok made
    cases made
    have part := fun start width inside =>
      field_part file (file.field 32 8 + 56 * index) 56 start width inside
    have flagged := beq_iff_eq.1 (require_ok flagged)
    dsimp only at holds flagged
    rw [part 0 4 (by omega), part 16 8 (by omega), part 32 8 (by omega)] at holds
    rw [part 4 4 (by omega)] at flagged
    refine ⟨index, by omega, holds.1, flagged, holds.2.1, holds.2.2, ?_⟩
    dsimp only
    rw [part 8 8 (by omega), part 16 8 (by omega)]
  · cases found
  · cases found

theorem target_ok {file : File} {id : TargetId} (read : file.target = .ok id) : TargetIs file id := by
  unfold File.target at read
  iterate 5 obtain ⟨_, _, read⟩ := Result.bind_ok read
  iterate 9 obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨flags, flagsAt, read⟩ := Result.bind_ok read
  obtain rfl := (read_ok flagsAt).2
  have mode : ∀ {name : String} {value : Nat} {found : Option Bool}, featureMode name value = .ok found →
      value = match found with | none => 1 | some false => 2 | some true => 3 := by
    intro name value found made
    unfold featureMode at made
    split at made <;> cases made <;> rfl
  unfold TargetIs
  generalize file.field 48 4 = flags at read ⊢
  unfold targetOf at read
  have rest : ∀ target : Target, (do
      require (flags < 2 ^ 12) s!"byte 48: unknown bits in e_flags {flags}"
      return { target, xnack := ← featureMode "xnack" (flags / 2 ^ 8 % 4)
               sramecc := ← featureMode "sramecc" (flags / 2 ^ 10 % 4) } : Result TargetId) = .ok id →
      id.target = target ∧ flags = flags % 256 +
        256 * (match id.xnack with | none => 1 | some false => 2 | some true => 3) +
        1024 * (match id.sramecc with | none => 1 | some false => 2 | some true => 3) := by
    intro target read
    obtain ⟨_, small, read⟩ := Result.bind_ok read
    obtain ⟨xnack, xnackAt, read⟩ := Result.bind_ok read
    obtain ⟨sramecc, srameccAt, read⟩ := Result.bind_ok read
    cases read
    have small := of_decide_eq_true (require_ok small)
    refine ⟨rfl, ?_⟩
    dsimp only
    rw [← mode xnackAt, ← mode srameccAt]
    omega
  split at read
  · rename_i low
    obtain ⟨target, whole⟩ := rest _ read
    rw [target]; rwa [low] at whole
  · rename_i low
    obtain ⟨target, whole⟩ := rest _ read
    rw [target]; rwa [low] at whole
  · cases read

theorem descriptor_ok {start bits : Nat} {d : Descriptor} (decoded : Descriptor.decode start bits = .ok d) :
    d = descriptorOf bits := by
  unfold Descriptor.decode at decoded
  repeat obtain ⟨_, _, decoded⟩ := Result.bind_ok decoded
  cases decoded
  simp only [descriptorOf, Launch.Allocation.ofBits, Launch.field, Nat.shiftRight_eq_div_pow]
  simp only [beq_eq_decide, Nat.mul_add, Nat.mul_one]

theorem descriptor_covered {start bits : Nat} {d : Descriptor}
    (decoded : Descriptor.decode start bits = .ok d) : DescriptorCovered bits d := by
  unfold Descriptor.decode at decoded
  obtain ⟨_, first, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, second, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, modes, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, trap, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, info, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, dims, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, watch, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, group, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, exceptions, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, buffer, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, scratch, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, third, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, narrow, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, fourth, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, fifth, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, users, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, pointer, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, preload, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, privates, decoded⟩ := Result.bind_ok decoded
  cases decoded
  have covered : Launch.Covered bits := by
    unfold Descriptor.requireModes at modes
    split at modes
    · cases modes
    · rename_i none; exact (Launch.unsupported_none bits).1 none
  obtain ⟨modes, scalar, vector⟩ := covered
  simp only [Launch.modes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    Launch.field, Nat.shiftRight_eq_div_pow] at modes
  have first := beq_iff_eq.1 (require_ok first)
  have second := beq_iff_eq.1 (require_ok second)
  have trap := beq_iff_eq.1 (require_ok trap)
  have info := beq_iff_eq.1 (require_ok info)
  have dims := of_decide_eq_true (require_ok dims)
  have watch := beq_iff_eq.1 (require_ok watch)
  have group := beq_iff_eq.1 (require_ok group)
  have exceptions := beq_iff_eq.1 (require_ok exceptions)
  have buffer := beq_iff_eq.1 (require_ok buffer)
  have scratch := beq_iff_eq.1 (require_ok scratch)
  have third := beq_iff_eq.1 (require_ok third)
  have narrow := beq_iff_eq.1 (require_ok narrow)
  have fourth := beq_iff_eq.1 (require_ok fourth)
  have fifth := beq_iff_eq.1 (require_ok fifth)
  simp only [Nat.shiftRight_eq_div_pow] at first second trap info watch group exceptions buffer
  simp only [Nat.shiftRight_eq_div_pow] at scratch third narrow fourth fifth
  have users := require_ok users
  have pointer := require_ok pointer
  have preload := of_decide_eq_true (require_ok preload)
  have privates := require_ok privates
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at users pointer privates
  have users' := users.1
  unfold Descriptor.requestedSgprs at users'
  refine ⟨?_, scalar, vector, dims, ?_, users.2, ?_, preload, ?_⟩
  · simp only [fixedFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    -- bits 6 to 31 of the first word and 24 to 31 of the second are several fields of the reader
    have third_word : bits / 2 ^ 358 % 2 ^ 26 = 0 := by
      have low := modes.1
      have split := modes.2.1
      have high := modes.2.2.1
      omega
    have first_word : bits / 2 ^ 408 % 2 ^ 8 = 0 := by
      have a := modes.2.2.2.2.2.2.2.2.2.2.2.2.1
      have b := modes.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have c := modes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have d := modes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      omega
    obtain ⟨_, _, _, priority, round, roundWide, denorm, denormWide, priv, clamp, debug, ieee, _⟩ := modes
    exact ⟨first, second, third_word, priority, round, roundWide, denorm, denormWide, priv, clamp, debug,
      ieee, first_word, trap, info, watch, group, exceptions, buffer, scratch, third, narrow, fourth, fifth⟩
  · dsimp only at users' ⊢
    omega
  · simpa using pointer
  · simpa using privates

/-! ### MessagePack -/

theorem slice_bytes {file part : File} {offset count : Nat} (sliced : file.slice offset count = .ok part) :
    part.bytes.length = count ∧ ∀ i < count, part.bytes[i]? = some (file.field (offset + i) 1) := by
  obtain ⟨_, size, fields⟩ := slice_expected _ _ _ _ sliced
  obtain ⟨length, _, each, _⟩ := lists_expected part
  refine ⟨length.trans size, fun i small => ?_⟩
  rw [each i (by omega), fields i 1 (by omega)]

theorem bigEndian_ok {file : File} {offset count value : Nat}
    (read : file.bigEndian offset count = .ok value) : value = Bytes.bigEndian file offset count := by
  obtain ⟨part, sliced, read⟩ := Result.bind_ok read
  cases read
  obtain ⟨length, each⟩ := slice_bytes sliced
  have fold : ∀ (list : List Nat) (count : Nat), list.length = count →
      (∀ i < count, list[i]? = some (file.field (offset + i) 1)) →
      list.foldl (fun value byte => 256 * value + byte) 0 = Bytes.bigEndian file offset count := by
    intro list count
    induction count generalizing list with
    | zero => intro length _; rw [List.length_eq_zero_iff.1 length]; rfl
    | succ count ih =>
      intro length each
      have small : count < list.length := by omega
      have whole : list = list.take count ++ [list[count]] := by
        rw [List.take_append_getElem, List.take_of_length_le (by omega)]
      have last := each count (by omega)
      rw [List.getElem?_eq_getElem small] at last
      rw [whole, List.foldl_append, List.foldl_cons, List.foldl_nil, ih _ (by simp; omega) fun i less => by
        rw [List.getElem?_take_of_lt less]; exact each i (by omega), Option.some.inj last]
      rfl
  exact fold _ _ length each

theorem text_ok {file : File} {offset count : Nat} {text : String}
    (read : file.textAt offset count = .ok text) : TextAt file offset count text := by
  obtain ⟨part, sliced, read⟩ := Result.bind_ok read
  obtain ⟨_, ascii, read⟩ := Result.bind_ok read
  cases read
  obtain ⟨length, each⟩ := slice_bytes sliced
  have ascii := List.all_eq_true.1 (require_ok ascii)
  refine ⟨by rw [String.toList_ofList, List.length_map, length], fun i char here => ?_⟩
  rw [String.toList_ofList, List.getElem?_map] at here
  obtain ⟨byte, at_, rfl⟩ := Option.map_eq_some_iff.1 here
  have small : i < count := length ▸ (List.getElem?_eq_some_iff.1 at_).1
  have small_ := of_decide_eq_true (ascii byte (List.mem_of_getElem? at_))
  rw [toNat_ofNat _ small_]
  exact (Option.some.inj (at_.symm.trans (each i small))).symm

theorem head_ok {file : File} {offset next : Nat} {head : File.Head}
    (read : file.head offset = .ok (head, next)) : headAt file offset = some (head, next) := by
  obtain ⟨tag, tagAt, read⟩ := Result.bind_ok read
  obtain rfl := (read_ok tagAt).2
  have sized : ∀ {width : Nat} {make : Nat → File.Head},
      (do return (make (← file.bigEndian (offset + 1) width), offset + 1 + width) : Result _) =
        .ok (head, next) →
      head = make (Bytes.bigEndian file (offset + 1) width) ∧ next = offset + 1 + width := by
    intro width make made
    obtain ⟨value, found, made⟩ := Result.bind_ok made
    cases made
    rw [bigEndian_ok found]
    exact ⟨rfl, rfl⟩
  unfold headAt
  generalize file.field offset 1 = tag at read ⊢
  dsimp only at read ⊢
  split at read
  · cases read; rw [ite_eq_left (by omega)]
  rw [ite_eq_right (by omega)]
  split at read
  · cases read; rw [ite_eq_left (by omega)]
  rw [ite_eq_right (by omega)]
  split at read
  · cases read; rw [ite_eq_left (by omega)]
  rw [ite_eq_right (by omega)]
  split at read
  · cases read; rw [ite_eq_left (by omega)]
  rw [ite_eq_right (by omega)]
  split at read
  · cases read; rw [ite_eq_left (by omega)]
  rw [ite_eq_right (by omega)]
  split at read
  all_goals
    first
    | (cases read <;> rfl)
    | (obtain ⟨rfl, rfl⟩ := sized read; rfl)

theorem value_ok {file : File} : ∀ (fuel : Nat),
    (∀ {start stop value}, file.value fuel start = .ok (value, stop) → Holds file start stop value) ∧
    (∀ {count start stop items}, file.items fuel count start = .ok (items, stop) →
      HoldsItems file start stop count items) ∧
    ∀ {count start stop entries}, file.entries fuel count start = .ok (entries, stop) →
      HoldsEntries file start stop count entries := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun read => ?_, fun {count} _ _ _ read => ?_, fun {count} _ _ _ read => ?_⟩
    · unfold File.value at read; cases read
    · cases count <;> unfold File.items at read <;> cases read
      exact .nil
    · cases count <;> unfold File.entries at read <;> cases read
      exact .nil
  | succ fuel ih =>
    obtain ⟨values, items_, entries_⟩ := ih
    refine ⟨fun read => ?_, fun {count} _ _ _ read => ?_, fun {count} _ _ _ read => ?_⟩
    · unfold File.value at read
      obtain ⟨⟨head, next⟩, headed, read⟩ := Result.bind_ok read
      have headed := head_ok headed
      cases head with
      | value value => cases read; exact .value headed
      | text count =>
        obtain ⟨text, found, read⟩ := Result.bind_ok read
        cases read
        exact .text headed (text_ok found)
      | array count =>
        obtain ⟨⟨items, stop⟩, found, read⟩ := Result.bind_ok read
        cases read
        exact .array headed (items_ found)
      | map count =>
        obtain ⟨⟨entries, stop⟩, found, read⟩ := Result.bind_ok read
        cases read
        exact .map headed (entries_ found)
    · cases count with
      | zero => unfold File.items at read; cases read; exact .nil
      | succ count =>
        unfold File.items at read
        obtain ⟨⟨first, next⟩, own, read⟩ := Result.bind_ok read
        obtain ⟨⟨rest, stop⟩, later, read⟩ := Result.bind_ok read
        cases read
        exact .cons (values own) (items_ later)
    · cases count with
      | zero => unfold File.entries at read; cases read; exact .nil
      | succ count =>
        unfold File.entries at read
        obtain ⟨⟨key, middle⟩, named, read⟩ := Result.bind_ok read
        dsimp only at read
        split at read
        swap
        · cases read
        obtain ⟨⟨first, next⟩, own, read⟩ := Result.bind_ok read
        obtain ⟨⟨rest, stop⟩, later, read⟩ := Result.bind_ok read
        obtain ⟨_, fresh, read⟩ := Result.bind_ok read
        cases read
        refine .cons (values named) (values own) (entries_ later) fun entry member => ?_
        simpa using List.all_eq_true.1 (require_ok fresh) entry member

/-! ### Metadata -/

namespace Metadata

theorem lookup_some {entries : Entries} {key : String} {offset : Nat} {value : Value}
    (found : lookup entries key = some (offset, value)) : Has (.map entries) key value := by
  obtain ⟨⟨name, place, found_⟩, first, same⟩ := Option.map_eq_some_iff.1 found
  cases same
  have named := beq_iff_eq.1 (List.find?_some (p := fun entry : String × Nat × Value => entry.1 == key) first)
  dsimp only at named
  subst named
  exact ⟨entries, offset, rfl, List.mem_of_find?_eq_some first⟩

theorem lookup_none {entries : Entries} {key : String} (found : lookup entries key = none) :
    ∀ value, ¬Has (.map entries) key value := by
  rintro value ⟨_, offset, same, member⟩
  cases same
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 found) _ member
  simp at this

theorem field_ok {α : Type} {entries : Entries} {at_ : Nat} {key type : String} {get : Value → Option α}
    {result : α} (read : field entries at_ key type get = .ok result) :
    ∃ value, Has (.map entries) key value ∧ get value = some result := by
  unfold field at read
  split at read
  · cases read
  · rename_i offset value found
    split at read
    · rename_i taken
      cases read
      exact ⟨value, lookup_some found, taken⟩
    · cases read

theorem optional_ok {α : Type} {entries : Entries} {key type : String} {get : Value → Option α}
    {result : Option α} (read : optional entries key type get = .ok result) :
    match result with
    | some result => ∃ value, Has (.map entries) key value ∧ get value = some result
    | none => ∀ value, ¬Has (.map entries) key value := by
  unfold optional at read
  split at read
  · rename_i missing
    cases read
    exact lookup_none missing
  · rename_i offset value found
    split at read
    · rename_i taken
      cases read
      exact ⟨value, lookup_some found, taken⟩
    · cases read

theorem nat?_some {value : Value} {number : Nat} (h : nat? value = some number) : value = .int number := by
  unfold nat? at h
  split at h
  · cases h; rfl
  · cases h

theorem text?_some {value : Value} {text : String} (h : text? value = some text) : value = .text text := by
  unfold text? at h
  split at h
  · cases h; rfl
  · cases h

theorem bool?_some {value : Value} {flag : Bool} (h : bool? value = some flag) : value = .bool flag := by
  unfold bool? at h
  split at h
  · cases h; rfl
  · cases h

theorem array?_some {value : Value} {items : List Value} (h : array? value = some items) :
    value = .array items := by
  unfold array? at h
  split at h
  · cases h; rfl
  · cases h

theorem map?_some {value : Value} {entries : Entries} (h : map? value = some entries) :
    value = .map entries := by
  unfold map? at h
  split at h
  · cases h; rfl
  · cases h

theorem triple?_some {value : Value} {x y z : Nat} (h : triple? value = some (x, y, z)) :
    value = .array [.int x, .int y, .int z] := by
  unfold triple? at h
  split at h
  · obtain ⟨_, first, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, second, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, third, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [nat?_some first, nat?_some second, nat?_some third]
  · cases h

/-- A key that must be there, read by a function that recognizes one form of value. -/
theorem has_field {α : Type} {entries : Entries} {at_ : Nat} {key type : String} {get : Value → Option α}
    {result : α} {form : α → Value} (forms : ∀ {value result}, get value = some result → value = form result)
    (read : field entries at_ key type get = .ok result) : Has (.map entries) key (form result) := by
  obtain ⟨value, has, taken⟩ := field_ok read
  rwa [forms taken] at has

theorem has_optional {α : Type} {entries : Entries} {key type : String} {get : Value → Option α}
    {result : Option α} {form : α → Value}
    (forms : ∀ {value result}, get value = some result → value = form result)
    (read : optional entries key type get = .ok result) :
    MayHave (.map entries) key (result.map form) := by
  have found := optional_ok read
  cases result with
  | none => exact found
  | some result =>
    obtain ⟨value, has, taken⟩ := found
    rw [forms taken] at has
    exact has

theorem has_number {entries : Entries} {at_ : Nat} {key type : String} {number : Nat}
    (read : field entries at_ key type nat? = .ok number) : Has (.map entries) key (.int number) :=
  has_field (form := fun n : Nat => .int n) nat?_some read

theorem lookup_mem {α : Type} {key : String} {found : α} : ∀ {list : List (String × α)},
    list.lookup key = some found → (key, found) ∈ list := by
  intro list
  induction list with
  | nil => intro none; cases none
  | cons first rest ih =>
    intro here
    rw [List.lookup_cons] at here
    split at here
    · rename_i same
      cases here
      rw [beq_iff_eq.1 same]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih here)

instance (kind : String) (size : Nat) : Decidable (KindHasSize kind size) := by
  unfold KindHasSize; infer_instance

theorem kind_size {kind : String} {fixed : Option Nat} {size : Nat}
    (found : valueKinds.lookup kind = some fixed) (same : fixed.all (· == size) = true) :
    KindHasSize kind size := by
  have table : ∀ entry ∈ valueKinds,
      (entry.2 = none → entry.1 ∈ ["by_value", "hidden_none"]) ∧
        entry.2.all (fun size => decide (KindHasSize entry.1 size)) = true := by decide +kernel
  have own := table _ (lookup_mem found)
  cases fixed with
  | none => exact .inl (own.1 rfl)
  | some fixed =>
    have same : fixed = size := by simpa using same
    exact same ▸ of_decide_eq_true own.2

theorem param_ok {at_ : Nat} {value : Value} {p : Param} (read : param at_ value = .ok p) :
    ParamIs value p := by
  unfold param at read
  split at read
  swap
  · cases read
  rename_i entries isMap
  obtain rfl := map?_some isMap
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨kind, kindAt, read⟩ := Result.bind_ok read
  obtain ⟨size, sizeAt, read⟩ := Result.bind_ok read
  split at read
  · cases read
  rename_i fixed found
  obtain ⟨_, sized, read⟩ := Result.bind_ok read
  obtain ⟨space, spaceAt, read⟩ := Result.bind_ok read
  obtain ⟨_, pointer, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨name, nameAt, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨offset, offsetAt, read⟩ := Result.bind_ok read
  cases read
  exact {
    name := has_optional text?_some nameAt
    offset := has_number offsetAt
    size := has_number sizeAt
    kind := has_field text?_some kindAt
    space := has_optional text?_some spaceAt
    sized := kind_size found (require_ok sized)
    pointer := by simpa [addressSpaceOf] using require_ok pointer }

/-- No key of the map is repeated. -/
def Distinct (value : Value) : Prop :=
  ∀ entries, value = .map entries → entries.Pairwise fun a b => a.1 ≠ b.1

theorem has_unique {value : Value} {key : String} {first second : Value} (distinct : Distinct value)
    (one : Has value key first) (two : Has value key second) : first = second := by
  obtain ⟨entries, i, rfl, inFirst⟩ := one
  obtain ⟨_, j, same, inSecond⟩ := two
  cases same
  obtain ⟨a, smallA, atA⟩ := List.getElem_of_mem inFirst
  obtain ⟨b, smallB, atB⟩ := List.getElem_of_mem inSecond
  have apart := List.pairwise_iff_getElem.1 (distinct entries rfl)
  rcases Nat.lt_trichotomy a b with less | same | more
  · exact absurd (by rw [atA, atB]) (apart a b smallA smallB less)
  · subst same
    rw [atA] at atB
    cases atB; rfl
  · exact absurd (by rw [atA, atB]) (apart b a smallB smallA more)

theorem kernel_ok {at_ : Nat} {value : Value} {m : Metadata} (kept : Distinct value)
    (read : kernel at_ value = .ok m) :
    MetadataIs value m ∧ m.symbol = m.name ++ ".kd" := by
  unfold kernel at read
  split at read
  swap
  · cases read
  rename_i entries isMap
  obtain rfl := map?_some isMap
  dsimp only at read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨args, argsAt, read⟩ := Result.bind_ok read
  obtain ⟨params, paramsAt, read⟩ := Result.bind_ok read
  obtain ⟨kernargBytes, kernargAt, read⟩ := Result.bind_ok read
  obtain ⟨_, arguments, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨kernargAlign, alignAt, read⟩ := Result.bind_ok read
  obtain ⟨_, power, read⟩ := Result.bind_ok read
  obtain ⟨maxWorkgroup, maxAt, read⟩ := Result.bind_ok read
  obtain ⟨_, nonempty, read⟩ := Result.bind_ok read
  obtain ⟨workgroup, workgroupAt, read⟩ := Result.bind_ok read
  obtain ⟨_, whole, read⟩ := Result.bind_ok read
  obtain ⟨name, nameAt, read⟩ := Result.bind_ok read
  obtain ⟨symbol, symbolAt, read⟩ := Result.bind_ok read
  obtain ⟨_, linked, read⟩ := Result.bind_ok read
  obtain ⟨groupBytes, groupAt, read⟩ := Result.bind_ok read
  obtain ⟨privateBytes, privateAt, read⟩ := Result.bind_ok read
  obtain ⟨waveSize, waveAt, read⟩ := Result.bind_ok read
  obtain ⟨sgprs, sgprsAt, read⟩ := Result.bind_ok read
  obtain ⟨vgprs, vgprsAt, read⟩ := Result.bind_ok read
  obtain ⟨agprs, agprsAt, read⟩ := Result.bind_ok read
  obtain ⟨stack, stackAt, read⟩ := Result.bind_ok read
  obtain ⟨uniform, uniformAt, read⟩ := Result.bind_ok read
  cases read
  obtain ⟨inside, apart⟩ := Launch.checkArgs_sound _ _ _ (require_ok arguments)
  have power := require_ok power
  simp only [Bool.and_eq_true, beq_iff_eq] at power
  refine ⟨{
    name := has_field text?_some nameAt
    symbol := has_field text?_some symbolAt
    params := ⟨args.getD [], ?_, (mapM_pairs paramsAt).imp fun _ _ => param_ok⟩
    kernargBytes := has_number kernargAt
    kernargAlign := has_number alignAt
    groupBytes := has_number groupAt
    privateBytes := has_number privateAt
    waveSize := has_number waveAt
    sgprs := has_number sgprsAt
    vgprs := has_number vgprsAt
    agprs := has_optional (form := fun n : Nat => .int n) nat?_some agprsAt
    maxWorkgroup := has_number maxAt
    workgroup := ?_
    inside := fun p member => (inside _ (List.mem_map_of_mem member)).2
    apart := List.pairwise_map.1 apart
    aligned := ⟨_, power.2.symm⟩
    fits := ⟨of_decide_eq_true (require_ok nonempty), fun x y z same => ?_⟩
    dynamicStack := ?_
    uniform := ?_ }, beq_iff_eq.1 (require_ok linked)⟩
  · have found := has_optional array?_some argsAt
    cases args with
    | none => exact .inr ⟨found, rfl⟩
    | some args => exact .inl found
  · have found := optional_ok workgroupAt
    have whole := require_ok whole
    rcases workgroup with _ | ⟨x, y, z⟩
    · exact .inl found
    · obtain ⟨value, has, taken⟩ := found
      rw [triple?_some taken] at has
      by_cases zero : (x, y, z) = (0, 0, 0)
      · cases zero
        exact .inr has
      · have : (some (x, y, z) == some (0, 0, 0)) = false := by simpa using zero
        simp only [this, Bool.false_eq_true, ite_false] at whole ⊢
        simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at whole
        exact ⟨has, whole.1⟩
  · have whole := require_ok whole
    dsimp only at same
    rw [same] at whole
    simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at whole
    exact whole.2
  · have found := optional_ok stackAt
    rcases stack with _ | _ | _
    · exact found _
    · obtain ⟨value, has, taken⟩ := found
      rw [bool?_some taken] at has
      exact fun other => by cases has_unique kept has other
    · obtain ⟨value, has, taken⟩ := found
      rw [bool?_some taken] at has
      exact has
  · have found := optional_ok uniformAt
    rcases uniform with _ | count
    · exact found _
    · obtain ⟨value, has, taken⟩ := found
      rw [nat?_some taken] at has
      by_cases one : count = 1
      · subst one; exact has
      · have : (some count == some 1) = false := by simpa using one
        simp only [this, Bool.false_eq_true, ite_false]
        exact fun other => one (by cases has_unique kept has other; rfl)

end Metadata

/-- Maps that a file holds repeat no key, at any depth. -/
theorem entries_distinct {file : File} {start stop count : Nat} {entries : List (String × Nat × Value)}
    (holds : HoldsEntries file start stop count entries) : entries.Pairwise fun a b => a.1 ≠ b.1 := by
  induction entries generalizing start count with
  | nil => exact .nil
  | cons first rest ih =>
    cases holds with
    | cons _ _ later fresh => exact .cons (fun other member => (fresh other member).symm) (ih later)

/-- A scalar head is no map and no array. -/
theorem head_scalar {file : File} {start stop : Nat} {value : Value}
    (head : headAt file start = some (.value value, stop)) :
    (∀ entries, value ≠ .map entries) ∧ ∀ items, value ≠ .array items := by
  unfold headAt at head
  dsimp only at head
  split_ifs at head
  all_goals first
    | (cases head; done)
    | (split at head <;> cases head <;> simp)
    | (cases head; simp)

theorem head_no_map (file : File) (start stop : Nat) {entries : List (String × Nat × Value)} :
    headAt file start ≠ some (.value (.map entries), stop) :=
  fun head => (head_scalar head).1 _ rfl

theorem head_no_array (file : File) (start stop : Nat) {items : List Value} :
    headAt file start ≠ some (.value (.array items), stop) :=
  fun head => (head_scalar head).2 _ rfl

theorem holds_distinct {file : File} {start stop : Nat} {value : Value} (holds : Holds file start stop value) :
    Metadata.Distinct value := by
  rintro entries rfl
  cases holds with
  | map _ inside => exact entries_distinct inside
  | value head => exact absurd head (head_no_map _ _ _)

theorem item_holds {file : File} {start stop count : Nat} {items : List Value}
    (holds : HoldsItems file start stop count items) :
    ∀ item ∈ items, ∃ start stop, Holds file start stop item := by
  induction items generalizing start count with
  | nil => simp
  | cons first rest ih =>
    cases holds with
    | cons own later =>
      intro item member
      rcases List.mem_cons.1 member with rfl | member
      · exact ⟨_, _, own⟩
      · exact ih later item member

theorem entry_holds {file : File} {start stop count : Nat} {entries : List (String × Nat × Value)}
    (holds : HoldsEntries file start stop count entries) :
    ∀ entry ∈ entries, ∃ start stop, Holds file start stop entry.2.2 := by
  induction entries generalizing start count with
  | nil => simp
  | cons first rest ih =>
    cases holds with
    | cons _ own later _ =>
      intro entry member
      rcases List.mem_cons.1 member with rfl | member
      · exact ⟨_, _, own⟩
      · exact ih later entry member

/-- A map or array that a file holds has only values that the file holds. -/
theorem has_holds {file : File} {start stop : Nat} {value found : Value} {key : String}
    (holds : Holds file start stop value) (has : Has value key found) :
    ∃ start stop, Holds file start stop found := by
  obtain ⟨entries, offset, rfl, member⟩ := has
  cases holds with
  | map _ inside => exact entry_holds inside _ member
  | value head => exact absurd head (head_no_map _ _ _)

theorem array_holds {file : File} {start stop : Nat} {items : List Value}
    (holds : Holds file start stop (.array items)) :
    ∀ item ∈ items, ∃ start stop, Holds file start stop item := by
  cases holds with
  | array _ inside => exact item_holds inside
  | value head => exact absurd head (head_no_array _ _ _)

theorem filter_index {α : Type} {condition : α → Bool} {found : α} : ∀ {list : List α},
    list.filter condition = [found] → ∀ {i j : Nat} {a b : α}, list[i]? = some a → condition a = true →
      list[j]? = some b → condition b = true → i = j := by
  intro list
  induction list with
  | nil => intro only; cases only
  | cons first rest ih =>
    intro only i j a b atI holdsA atJ holdsB
    by_cases own : condition first = true
    · rw [List.filter_cons_of_pos own] at only
      have none : ∀ other ∈ rest, ¬condition other = true :=
        List.filter_eq_nil_iff.1 (List.cons.inj only).2
      have zero : ∀ {i : Nat} {a : α}, (first :: rest)[i]? = some a → condition a = true → i = 0 := by
        intro i a here holds
        cases i with
        | zero => rfl
        | succ i => exact absurd holds (none a (List.mem_of_getElem? (by simpa using here)))
      rw [zero atI holdsA, zero atJ holdsB]
    · rw [List.filter_cons_of_neg own] at only
      cases i with
      | zero => cases atI; exact absurd holdsA own
      | succ i =>
        cases j with
        | zero => cases atJ; exact absurd holdsB own
        | succ j =>
          exact congrArg (· + 1) (ih only (by simpa using atI) holdsA (by simpa using atJ) holdsB)

theorem note_ok {file : File} {owner : Section} {index start size : Nat} {top : Value}
    (read : file.note owner = .ok (start, size)) (holds : Holds file start (start + size) top) :
    MetadataNote file (extentOf index owner) top := by
  obtain ⟨_, vendorSize, read⟩ := Result.bind_ok read
  obtain ⟨size_, sizeAt, read⟩ := Result.bind_ok read
  obtain ⟨_, kind, read⟩ := Result.bind_ok read
  obtain ⟨_, vendor, read⟩ := Result.bind_ok read
  obtain ⟨_, whole, read⟩ := Result.bind_ok read
  cases read
  obtain rfl := (read_ok sizeAt).2
  have vendor : file.field (owner.offset + 12) 8 = 0x555047444d41 := expect_ok vendor
  have byte : ∀ i < 8, file.field (owner.offset + 12 + i) 1 = 0x555047444d41 >>> (8 * i) % 2 ^ 8 := by
    intro i small
    rw [← vendor]
    exact (field_part file (owner.offset + 12) 8 i 1 (by omega)).symm
  refine ⟨expect_ok vendorSize, expect_ok kind, ?_, beq_iff_eq.1 (require_ok whole), holds⟩
  have letters : "AMDGPU".toList = ['A', 'M', 'D', 'G', 'P', 'U'] := by decide
  rw [letters]
  exact ⟨byte 0 (by omega), by decide, byte 1 (by omega), by decide, byte 2 (by omega), by decide,
    byte 3 (by omega), by decide, byte 4 (by omega), by decide, byte 5 (by omega), by decide,
    byte 6 (by omega)⟩

theorem kernels_ok {file : File} {at_ : Nat} {kernels : List Value} {all : List Metadata}
    (each : List.Forall₂ (fun value m => Metadata.kernel at_ value = .ok m) kernels all)
    (inside : ∀ item ∈ kernels, ∃ start stop, Holds file start stop item) :
    List.Forall₂ (fun value m => Metadata.Distinct value ∧ MetadataIs value m ∧
      m.symbol = m.name ++ ".kd") kernels all := by
  induction each with
  | nil => exact .nil
  | cons own _ ih =>
    obtain ⟨_, _, held⟩ := inside _ List.mem_cons_self
    have distinct := holds_distinct held
    exact .cons ⟨distinct, Metadata.kernel_ok distinct own⟩
      (ih fun item member => inside item (List.mem_cons_of_mem _ member))

theorem metadata_ok {file : File} {sections : List Section} {id : TargetId} {all : List Metadata}
    (read : file.metadata sections id = .ok all) :
    ∃ owner top, File.section_ sections ".note" = .ok owner ∧
      (∀ index, MetadataNote file (extentOf index owner) top) ∧ TargetNamed top id ∧
      ∃ kernels : List Value, Has top "amdhsa.kernels" (.array kernels) ∧
        List.Forall₂ (fun value m => Metadata.Distinct value ∧ MetadataIs value m ∧
          m.symbol = m.name ++ ".kd") kernels all := by
  obtain ⟨owner, ownerAt, read⟩ := Result.bind_ok read
  obtain ⟨⟨start, size⟩, noted, read⟩ := Result.bind_ok read
  dsimp only at read
  obtain ⟨⟨top, stop⟩, found, read⟩ := Result.bind_ok read
  dsimp only at read
  obtain ⟨_, whole, read⟩ := Result.bind_ok read
  obtain rfl : stop = start + size := beq_iff_eq.1 (require_ok whole)
  have holds := (value_ok _).1 found
  split at read
  swap
  · obtain ⟨_, _, read⟩ := Result.bind_ok read
    cases read
  rename_i entries isMap
  obtain rfl := Metadata.map?_some isMap
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨version, versionAt, read⟩ := Result.bind_ok read
  obtain ⟨_, known, read⟩ := Result.bind_ok read
  obtain ⟨target, targetAt, read⟩ := Result.bind_ok read
  have named := Metadata.has_optional Metadata.text?_some targetAt
  have versions : Has (.map entries) "amdhsa.version" (.array [.int version.1, .int version.2]) := by
    obtain ⟨value, has, taken⟩ := Metadata.field_ok versionAt
    split at taken
    · obtain ⟨_, first, taken⟩ := Option.bind_eq_some_iff.1 taken
      obtain ⟨_, second, taken⟩ := Option.bind_eq_some_iff.1 taken
      cases taken
      rw [Metadata.nat?_some first, Metadata.nat?_some second] at has
      exact has
    · cases taken
  have rest : ∀ {result : Result (List Metadata)}, (do
      (← Metadata.field entries start "amdhsa.kernels" "an array" Metadata.array?).mapM
        (Metadata.kernel start) : Result _) = result → result = .ok all →
      ∃ kernels : List Value, Has (.map entries) "amdhsa.kernels" (.array kernels) ∧
        List.Forall₂ (fun value m => Metadata.Distinct value ∧ MetadataIs value m ∧
          m.symbol = m.name ++ ".kd") kernels all := by
    rintro _ rfl read
    obtain ⟨kernels, kernelsAt, read⟩ := Result.bind_ok read
    have has := Metadata.has_field Metadata.array?_some kernelsAt
    refine ⟨kernels, has, ?_⟩
    obtain ⟨_, _, array⟩ := has_holds holds has
    exact kernels_ok (mapM_pairs read) (array_holds array)
  refine ⟨owner, .map entries, ownerAt, fun index => note_ok noted holds, ?_⟩
  split at read
  · rename_i old
    obtain ⟨_, missing, read⟩ := Result.bind_ok read
    refine ⟨.inr ⟨?_, ?_⟩, rest rfl read⟩
    · rw [beq_iff_eq.1 old] at versions; exact versions
    · rw [Option.isNone_iff_eq_none.1 (require_ok missing)] at named; exact named
  · rename_i new
    obtain ⟨_, same, read⟩ := Result.bind_ok read
    refine ⟨.inl ⟨?_, ?_⟩, rest rfl read⟩
    · have known := require_ok known
      rw [Bool.or_eq_true, beq_iff_eq] at known
      rw [known.resolve_right new] at versions; exact versions
    · rw [beq_iff_eq.1 (require_ok same)] at named; exact named

/-! ### The kernel -/

theorem requireEqual_ok {what : String} {offset descriptor metadata : Nat}
    (h : File.requireEqual what offset descriptor metadata = .ok ()) : descriptor = metadata :=
  beq_iff_eq.1 (require_ok h)

theorem container_ok {file : File} {c : Container} (read : file.container = .ok c) :
    file.sections = .ok c.sections ∧ file.segments = .ok c.segments ∧
    file.symbols c.sections = .ok c.symbols ∧
    ∀ s ∈ c.sections, File.checkPlace c.segments s = .ok () := by
  obtain ⟨sections, sectionsAt, read⟩ := Result.bind_ok read
  obtain ⟨segments, segmentsAt, read⟩ := Result.bind_ok read
  obtain ⟨_, places, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨symbols, symbolsAt, read⟩ := Result.bind_ok read
  cases read
  exact ⟨sectionsAt, segmentsAt, symbolsAt, forM_ok places⟩

theorem descriptorName (name : String) : File.isDescriptorName (name ++ ".kd") = true := by
  unfold File.isDescriptorName
  rw [String.toList_append]
  exact List.isSuffixOf_iff_suffix.2 (List.suffix_append _ _)

/-- The entry of a loaded section, by its name. -/
theorem named_section {file : File} {c : Container} (read : file.sections = .ok c.sections) {name : String}
    {s : Section} {kind : Nat} {flags : List Nat} (found : File.section_ c.sections name = .ok s)
    (form : sectionForm? name = some (kind, flags)) :
    ∃ (index : Nat) (own : Nat), c.sections[index]? = some s ∧ own ∈ flags ∧
      SectionIs file name kind own (extentOf index s) := by
  obtain ⟨index, here, named⟩ := section_listed found
  subst named
  obtain ⟨_, _, listed⟩ := sections_ok read
  obtain ⟨kinds, flagged⟩ := check_form (listed index s here).2.1 form
  exact ⟨index, s.flags, here, flagged, kinds ▸ section_is read here⟩

/-- The offset of an address by its section is the one by its segment. -/
theorem same_place {file : File} {c : Container} (read : file.container = .ok c) {s : Section}
    (member : s ∈ c.sections) (loaded : s.isLoaded = true) (stored : s.isZero = false) :
    ∃ found ∈ c.segments, File.isLoad found = true ∧ found.address ≤ s.address ∧
      s.address + s.size ≤ found.address + found.size ∧
      s.offset = found.offset + (s.address - found.address) := by
  have checked := (container_ok read).2.2.2 s member
  unfold File.checkPlace at checked
  simp only [loaded, stored, Bool.not_true, Bool.false_eq_true, ite_false] at checked
  split at checked
  · cases checked
  · rename_i offset placed
    unfold File.place at placed
    split at placed
    · rename_i found only
      obtain ⟨inside, holds, _⟩ := filter_single only
      obtain ⟨_, _, placed⟩ := Result.bind_ok placed
      cases placed
      simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
      exact ⟨found, inside, holds.1, holds.2.1, holds.2.2, (beq_iff_eq.1 (require_ok checked)).symm⟩
    · cases placed
    · cases placed

theorem place_offset {file : File} {c : Container} (read : file.container = .ok c) {s : Section}
    (member : s ∈ c.sections) (loaded : s.isLoaded = true) (stored : s.isZero = false)
    {address count flags offset : Nat} (low : s.address ≤ address)
    (high : address + count ≤ s.address + s.size)
    (placed : File.place c.segments address count flags = .ok offset) :
    offset = s.offset + (address - s.address) := by
  obtain ⟨found, inside, isLoad, below, above, same⟩ := same_place read member loaded stored
  unfold File.place at placed
  split at placed
  · rename_i own only
    obtain ⟨_, _, others⟩ := filter_single only
    obtain rfl := others found inside (by
      simp only [isLoad, Bool.true_and, decide_eq_true_eq]; omega)
    obtain ⟨_, _, placed⟩ := Result.bind_ok placed
    cases placed
    omega
  · cases placed
  · cases placed

theorem kernel_expected : KernelExpected := by
  intro file name k read
  unfold File.kernel at read
  obtain ⟨id, target, read⟩ := Result.bind_ok read
  obtain ⟨c, contained, read⟩ := Result.bind_ok read
  obtain ⟨sectionsAt, segmentsAt, symbolsAt, _⟩ := container_ok contained
  dsimp only at read
  obtain ⟨⟨function, text⟩, functionAt, read⟩ := Result.bind_ok read
  obtain ⟨⟨object, rodata⟩, objectAt, read⟩ := Result.bind_ok read
  dsimp only at read
  obtain ⟨_, aligned, read⟩ := Result.bind_ok read
  obtain ⟨_, whole, read⟩ := Result.bind_ok read
  obtain ⟨offset, placed, read⟩ := Result.bind_ok read
  obtain ⟨_, objectAligned, read⟩ := Result.bind_ok read
  obtain ⟨start, startAt, read⟩ := Result.bind_ok read
  obtain ⟨descriptorFile, sliced, read⟩ := Result.bind_ok read
  obtain ⟨descriptor, decoded, read⟩ := Result.bind_ok read
  obtain ⟨_, enters, read⟩ := Result.bind_ok read
  obtain ⟨_, preloads, read⟩ := Result.bind_ok read
  obtain ⟨all, allAt, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  split at read
  swap
  · cases read
  rename_i metadata only
  obtain ⟨_, chosen, read⟩ := Result.bind_ok read
  cases chosen
  obtain ⟨_, group, read⟩ := Result.bind_ok read
  obtain ⟨_, privates, read⟩ := Result.bind_ok read
  obtain ⟨_, kernarg, read⟩ := Result.bind_ok read
  obtain ⟨_, wave, read⟩ := Result.bind_ok read
  obtain ⟨_, stack, read⟩ := Result.bind_ok read
  obtain ⟨_, counts, read⟩ := Result.bind_ok read
  obtain ⟨code, codeSliced, read⟩ := Result.bind_ok read
  cases read
  obtain ⟨table, names, tableAt, namesAt, length, each, distinct, checked⟩ := symbols_ok symbolsAt
  obtain ⟨note, top, noteAt, noted, targeted, kernels, kernelsAt, described⟩ := metadata_ok allAt
  obtain ⟨tableIndex, _, _, tableFlags, tableIs⟩ :=
    named_section (kind := 11) (flags := [2]) sectionsAt tableAt (by decide)
  obtain ⟨namesIndex, _, _, namesFlags, namesIs⟩ :=
    named_section (kind := 3) (flags := [2]) sectionsAt namesAt (by decide)
  obtain ⟨noteIndex, _, _, noteFlags, noteIs⟩ :=
    named_section (kind := 7) (flags := [2]) sectionsAt noteAt (by decide)
  obtain rfl := List.mem_singleton.1 tableFlags
  obtain rfl := List.mem_singleton.1 namesFlags
  obtain rfl := List.mem_singleton.1 noteFlags
  obtain ⟨functionIn, _, functionKind, textAt, functionDefined⟩ :=
    symbol_defined (tableIndex := tableIndex) (namesIndex := namesIndex) length each distinct functionAt
  obtain ⟨objectIn, objectName, objectKind, rodataAt, objectDefined⟩ :=
    symbol_defined (tableIndex := tableIndex) (namesIndex := namesIndex) length each distinct objectAt
  obtain ⟨_, listed⟩ := (sections_ok sectionsAt).2
  -- the sections that own the two symbols
  obtain ⟨_, there, functionForm, textLow, textHigh⟩ := checkSymbol_ok (checked function functionIn)
  rw [textAt] at there
  cases there
  obtain ⟨_, there, objectForm, rodataLow, _⟩ := checkSymbol_ok (checked object objectIn)
  rw [rodataAt] at there
  cases there
  have textName : text.name = ".text" := by
    simp only [File.symbolForm, functionKind, Bool.and_eq_true, beq_iff_eq] at functionForm
    exact functionForm.2.1.1
  have rodataForm : rodata.name = ".rodata" ∧ object.size = 64 := by
    simp only [File.symbolForm, objectKind, objectName, descriptorName, ite_true, Bool.and_eq_true,
      beq_iff_eq] at objectForm
    exact objectForm.2.1
  obtain ⟨textKind, textFlags⟩ := check_form (kind := 1) (flags := [6]) (listed _ _ textAt).2.1
    (by rw [textName]; decide)
  obtain ⟨rodataKind, rodataFlags⟩ := check_form (kind := 1) (flags := [2, 0x32]) (listed _ _ rodataAt).2.1
    (by rw [rodataForm.1]; decide)
  have textIs := section_is sectionsAt textAt
  have rodataIs := section_is sectionsAt rodataAt
  rw [textName, textKind, List.mem_singleton.1 textFlags] at textIs
  rw [rodataForm.1, rodataKind] at rodataIs
  -- the code
  have ends := code_ends (tableIndex := tableIndex) length each checked textAt textHigh
  have codeSize := beq_iff_eq.1 (require_ok whole)
  obtain ⟨codeFits, codeLength, codeBytes⟩ := slice_expected _ _ _ _ codeSliced
  obtain ⟨_, wordCount, _, wordBytes⟩ := lists_expected code
  generalize File.codeEnd c.symbols function.sectionIndex function.address
    (text.address + text.size) = stop at ends codeSize codeLength codeFits codeBytes placed codeSliced preloads
  have after := ends.1
  have below := ends.2.1
  have below : stop ≤ text.address + text.size := below
  have words : 4 * code.words.length = stop - function.address := by rw [wordCount, codeLength]; omega
  have textMember := List.mem_of_getElem? textAt
  have rodataMember := List.mem_of_getElem? rodataAt
  have codeOffset := place_offset contained textMember
    (by simp [Section.isLoaded, List.mem_singleton.1 textFlags]) (by simp [Section.isZero, textKind])
    textLow (by omega) placed
  have objectBounds : object.address + 64 ≤ rodata.address + rodata.size := by
    have := (checked object objectIn)
    unfold File.checkSymbol at this
    rw [rodataAt] at this
    obtain ⟨_, _, bounds⟩ := Result.bind_ok this
    have bounds := require_ok bounds
    simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
    rw [← rodataForm.2]; exact bounds.2
  have startOffset := place_offset contained rodataMember
    (by rcases List.mem_cons.1 rodataFlags with same | same
        · simp [Section.isLoaded, same]
        · simp [Section.isLoaded, List.mem_singleton.1 same])
    (by simp [Section.isZero, rodataKind]) rodataLow objectBounds startAt
  -- the descriptor
  obtain ⟨descriptorFits, descriptorSize, descriptorBytes⟩ := slice_expected _ _ _ _ sliced
  obtain ⟨_, descriptorCount, _, descriptorWords⟩ := lists_expected descriptorFile
  have descriptorBits : descriptorFile.bits = file.field start 64 := by
    obtain ⟨bits, taken, made⟩ := Result.bind_ok sliced
    cases made
    exact (read_ok taken).2
  have descriptorIs := descriptor_ok decoded
  rw [descriptorBits] at descriptorIs
  -- the metadata
  obtain ⟨metadataIn, metadataNamed, _⟩ := filter_single only
  have metadataNamed := beq_iff_eq.1 metadataNamed
  obtain ⟨index, small, here⟩ := List.getElem_of_mem metadataIn
  have sameLength := described.length_eq
  have relate := (List.forall₂_iff_get.1 described).2
  have own := relate index (by omega) small
  simp only [List.get_eq_getElem, here] at own
  have linked : metadata.name = name := by
    have := own.2.2.symm.trans metadataNamed
    rw [← String.toList_inj, String.toList_append, String.toList_append] at this
    exact String.toList_inj.1 (List.append_cancel_right this)
  have counts := require_ok counts
  simp only [Bool.and_eq_true, decide_eq_true_eq] at counts
  refine ⟨extentOf function.sectionIndex text, extentOf object.sectionIndex rodata,
    extentOf tableIndex table, extentOf namesIndex names, extentOf noteIndex note, rodata.flags,
    object.address, start, top, textIs, rodataIs, tableIs, namesIs, noteIs, rfl, target_ok target,
    functionDefined, beq_iff_eq.1 (require_ok aligned), ?_, codeOffset, ?_, ?_, fun i less => ?_,
    objectDefined, beq_iff_eq.1 (require_ok objectAligned), startOffset, place_ok segmentsAt startAt,
    descriptorFits, descriptorIs, ?_, beq_iff_eq.1 (require_ok enters), noted _, targeted,
    ⟨kernels, index, kernels[index]'(by omega), kernelsAt, List.getElem?_eq_getElem _, own.2.1,
      metadataNamed, fun other value there symbol => ?_⟩,
    linked, requireEqual_ok group, requireEqual_ok privates, requireEqual_ok kernarg, ?_,
    beq_iff_eq.1 (require_ok stack), counts.1, counts.2,
    descriptorBits ▸ descriptor_covered decoded, ?_⟩
  · dsimp only
    rw [words, show function.address + (stop - function.address) = stop by omega]
    exact ends
  · dsimp only
    rw [words]
    exact place_ok segmentsAt placed
  · dsimp only; omega
  · dsimp only at less ⊢
    rw [wordBytes i (by omega), codeBytes _ _ (by omega)]
  · change descriptorFile.words = _
    apply List.ext_getElem?
    intro i
    by_cases less : i < 16
    · rw [descriptorWords i (by omega), descriptorBytes _ _ (by omega)]
      simp [less]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.1 there
    have there := relate other inside (by omega)
    simp only [List.get_eq_getElem] at there
    have same := Metadata.has_unique there.1 there.2.1.symbol symbol
    exact filter_index only (List.getElem?_eq_getElem (by omega)) (by simpa using same)
      (List.getElem?_eq_getElem small) (by rw [here]; simpa using metadataNamed)
  · rw [← requireEqual_ok wave]
    cases id.target <;> rfl
  · have preloads := require_ok preloads
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at preloads
    dsimp only
    rcases preloads with none | long
    · exact .inl none
    · right; omega

end AMDGPU.Frontend
