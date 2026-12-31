import AMDGPU.Frontend.KernelBytesCases
import AMDGPU.Frontend.LineProgramSpec

/-! Only line tables, attributes and compilation units of the listed forms are read. -/

namespace AMDGPU.Frontend

open Bytes

/-! ### Numbers and strings -/

theorem uleb_ok {file : File} : ∀ {fuel offset value next : Nat}, file.uleb fuel offset = .ok (value, next) →
    UnsignedAt file offset value next := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ read; cases read
  | succ fuel ih =>
    intro offset value next read
    unfold File.uleb at read
    obtain ⟨byte, byteAt, read⟩ := Result.bind_ok read
    obtain rfl := (read_ok byteAt).2
    split at read
    · rename_i small; cases read; exact .last small
    · rename_i large
      obtain ⟨⟨rest, stop⟩, later, read⟩ := Result.bind_ok read
      cases read
      exact .more (Nat.not_lt.1 large) (ih later)

theorem unsigned_ok {file : File} {offset : Nat} {found : Nat × Nat} (read : file.unsigned offset = .ok found) :
    UnsignedAt file offset found.1 found.2 := uleb_ok read

theorem signed_ok {file : File} {offset : Nat} {found : ℤ × Nat} (read : file.signed offset = .ok found) :
    SignedAt file offset found.1 found.2 := by
  obtain ⟨⟨bits, next⟩, here, read⟩ := Result.bind_ok read
  cases read
  exact ⟨bits, uleb_ok here, by push_cast; rfl⟩

theorem cstring_ok {file : File} {offset : Nat} {found : String × Nat} (read : file.cstring offset = .ok found) :
    NameAt file offset found.1.toList ∧ found.2 = offset + found.1.toList.length + 1 := by
  obtain ⟨bytes, here, read⟩ := Result.bind_ok read
  cases read
  simp only [String.toList_ofList, List.length_map, and_true]
  exact terminated_name here

theorem cstrings_ok {file : File} : ∀ {fuel offset : Nat} {found : List String × Nat},
    file.cstrings fuel offset = .ok found → StringsAt file offset found.2 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ read; cases read
  | succ fuel ih =>
    intro offset found read
    obtain ⟨⟨first, next⟩, here, read⟩ := Result.bind_ok read
    obtain ⟨named, place⟩ := cstring_ok here
    dsimp only at named place read
    split at read
    · rename_i empty
      cases read
      obtain rfl := String.isEmpty_iff.1 empty
      subst place
      exact .done named
    · rename_i some_
      obtain ⟨⟨rest, stop⟩, later, read⟩ := Result.bind_ok read
      cases read
      subst place
      exact .more named (fun none => some_ (String.isEmpty_iff.2 (String.toList_inj.1 (by simpa using none))))
        (ih (found := (rest, stop)) later)

/-- A path is a folder, empty or with a slash at its end, and the last part. -/
theorem lastPart_split (path : String) : ∃ folder : List Char,
    folder ++ (File.lastPart path).toList = path.toList ∧ '/' ∉ (File.lastPart path).toList ∧
      (folder = [] ∨ folder.getLast? = some '/') := by
  unfold File.lastPart
  rw [String.toList_ofList]
  generalize same : path.toList.reverse = back
  rw [show path.toList = back.reverse by rw [← same, List.reverse_reverse]]
  refine ⟨(back.dropWhile (· != '/')).reverse, ?_, ?_, ?_⟩
  · rw [← List.reverse_append, List.takeWhile_append_dropWhile]
  · intro member
    have := List.all_eq_true.1 List.all_takeWhile _ (List.mem_reverse.1 member)
    simp at this
  · cases rest : back.dropWhile (· != '/') with
    | nil => exact .inl rfl
    | cons head tail =>
      right
      have := List.head_dropWhile_not (· != '/') (l := back) (by rw [rest]; simp)
      simp only [rest, List.head_cons] at this
      simpa using this

theorem fileNames_ok {file : File} : ∀ {fuel offset : Nat} {found : List String × Nat},
    file.fileNames fuel offset = .ok found → FilesAt file offset found.1 found.2 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ read; cases read
  | succ fuel ih =>
    intro offset found read
    obtain ⟨⟨name, next⟩, here, read⟩ := Result.bind_ok read
    obtain ⟨named, place⟩ := cstring_ok here
    dsimp only at named place read
    split at read
    · rename_i empty
      cases read
      obtain rfl := String.isEmpty_iff.1 empty
      subst place
      exact .done named
    · rename_i some_
      obtain ⟨⟨directory, a⟩, first, read⟩ := Result.bind_ok read
      obtain ⟨⟨time, b⟩, second, read⟩ := Result.bind_ok read
      obtain ⟨⟨size, c⟩, third, read⟩ := Result.bind_ok read
      obtain ⟨⟨rest, stop⟩, later, read⟩ := Result.bind_ok read
      cases read
      subst place
      obtain ⟨folder, whole, last, slash⟩ := lastPart_split name
      refine .more (folder := folder) (by rwa [whole]) ?_ last slash (by rw [whole]; exact uleb_ok first)
        (uleb_ok second) (uleb_ok third) (ih (found := (rest, stop)) later)
      rw [whole]
      exact fun none => some_ (String.isEmpty_iff.2 (String.toList_inj.1 (by simpa using none)))

/-! ### The line number program -/

theorem row_ok {header : File.LineHeader} {offset : Nat} {state : File.LineState} {row : File.LineRow}
    (made : header.row offset state = .ok row) : RowIs header state row := by
  unfold File.LineHeader.row at made
  split at made
  · rename_i name named
    obtain ⟨_, positive, made⟩ := Result.bind_ok made
    have positive := of_decide_eq_true (require_ok positive)
    split at made
    · rename_i line own
      simp only [File.computed_eq] at made
      cases made
      exact ⟨state.fileIndex - 1, name, line, by omega, named, own, rfl⟩
    · cases made
  · cases made

theorem line_program_expected : LineProgramExpected := by
  intro file header stop fuel
  induction fuel with
  | zero => intro _ _ _ read; cases read
  | succ fuel ih =>
    intro offset state rows read
    unfold File.lineRows at read
    split at read
    · rename_i same
      obtain ⟨_, ended, read⟩ := Result.bind_ok read
      cases read
      subst same
      exact .done (beq_iff_eq.1 (require_ok ended))
    obtain ⟨_, inside, read⟩ := Result.bind_ok read
    have inside := of_decide_eq_true (require_ok inside)
    obtain ⟨opcode, opcodeAt, read⟩ := Result.bind_ok read
    obtain rfl := (read_ok opcodeAt).2
    dsimp only at read
    split at read
    · rename_i large
      obtain ⟨row, own, read⟩ := Result.bind_ok read
      obtain ⟨later, tail, read⟩ := Result.bind_ok read
      cases read
      exact .special inside large (row_ok own) (ih _ _ _ tail)
    rename_i small
    have small := Nat.not_le.1 small
    generalize code : file.field offset 1 = opcode at read small
    split at read
    · obtain ⟨⟨size, next⟩, sizeAt, read⟩ := Result.bind_ok read
      obtain ⟨extended, extendedAt, read⟩ := Result.bind_ok read
      obtain rfl := (read_ok extendedAt).2
      have sizeAt := uleb_ok sizeAt
      dsimp only at read sizeAt
      generalize kind : file.field next 1 = operation at read
      split at read
      · simp only [File.computed_eq] at read
        obtain ⟨later, tail, read⟩ := Result.bind_ok read
        cases read
        exact .endSequence inside small code sizeAt kind (ih _ _ _ tail)
      · obtain ⟨address, addressAt, read⟩ := Result.bind_ok read
        obtain rfl := (read_ok addressAt).2
        exact .setAddress inside small code sizeAt kind (ih _ _ _ read)
      · exact .discriminator inside small code sizeAt kind (ih _ _ _ read)
      · cases read
    · obtain ⟨row, own, read⟩ := Result.bind_ok read
      obtain ⟨later, tail, read⟩ := Result.bind_ok read
      cases read
      exact .copy inside small code (row_ok own) (ih _ _ _ tail)
    · obtain ⟨⟨count, next⟩, operand, read⟩ := Result.bind_ok read
      exact .advanceAddress inside small code (uleb_ok operand) (ih _ _ _ read)
    · obtain ⟨⟨lines, next⟩, operand, read⟩ := Result.bind_ok read
      exact .advanceLine inside small code (signed_ok operand) (ih _ _ _ read)
    · obtain ⟨⟨index, next⟩, operand, read⟩ := Result.bind_ok read
      exact .setFile inside small code (uleb_ok operand) (ih _ _ _ read)
    · obtain ⟨⟨operand, next⟩, skipped, read⟩ := Result.bind_ok read
      exact .skipOperand inside (code ▸ small) (.inl code) (uleb_ok skipped) (ih _ _ _ read)
    · obtain ⟨⟨operand, next⟩, skipped, read⟩ := Result.bind_ok read
      exact .skipOperand inside (code ▸ small) (.inr code) (uleb_ok skipped) (ih _ _ _ read)
    iterate 4
      · exact .flag inside (code ▸ small) (by rw [code]; decide) (ih _ _ _ read)
    · exact .constantAddress inside small code (ih _ _ _ read)
    · obtain ⟨count, countAt, read⟩ := Result.bind_ok read
      obtain rfl := (read_ok countAt).2
      exact .fixedAddress inside small code (ih _ _ _ read)
    · cases read

theorem line_table_expected : LineTableExpected := by
  intro file table ranges files read
  unfold File.lineTable at read
  obtain ⟨length, lengthAt, read⟩ := Result.bind_ok read
  obtain rfl := (read_ok lengthAt).2
  obtain ⟨_, whole, read⟩ := Result.bind_ok read
  have whole := beq_iff_eq.1 (require_ok whole)
  obtain ⟨_, version, read⟩ := Result.bind_ok read
  obtain ⟨size, sizeAt, read⟩ := Result.bind_ok read
  obtain rfl := (read_ok sizeAt).2
  obtain ⟨base, baseAt, read⟩ := Result.bind_ok read
  obtain rfl := (read_ok baseAt).2
  obtain ⟨range, rangeAt, read⟩ := Result.bind_ok read
  obtain rfl := (read_ok rangeAt).2
  obtain ⟨opcodes, opcodesAt, read⟩ := Result.bind_ok read
  obtain rfl := (read_ok opcodesAt).2
  obtain ⟨_, operations, read⟩ := Result.bind_ok read
  obtain ⟨_, standard, read⟩ := Result.bind_ok read
  obtain ⟨_, positive, read⟩ := Result.bind_ok read
  have positive := of_decide_eq_true (require_ok positive)
  obtain ⟨⟨_, names⟩, directories, read⟩ := Result.bind_ok read
  obtain ⟨⟨list, next⟩, listAt, read⟩ := Result.bind_ok read
  obtain ⟨_, program, read⟩ := Result.bind_ok read
  have program := beq_iff_eq.1 (require_ok program)
  obtain ⟨step, stepAt, read⟩ := Result.bind_ok read
  obtain rfl := (read_ok stepAt).2
  dsimp only at read listAt
  obtain ⟨rows, run, read⟩ := Result.bind_ok read
  obtain ⟨found, places, read⟩ := Result.bind_ok read
  cases read
  have standard := expect_ok standard
  have byte (index : Nat) (small : index < 13) : file.field (table.offset + 15 + index) 1 =
      0x0100000100000001010101000d >>> (8 * index) % 2 ^ (8 * 1) := by
    rw [← standard, field_part file (table.offset + 15) 13 index 1 (by omega)]
  have opcodes : file.field (table.offset + 15) 1 = 13 := byte 0 (by decide)
  have run := line_program_expected _ _ _ _ _ _ _ run
  have listed := fileNames_ok listAt
  rw [opcodes] at run
  dsimp only at listed program
  subst program
  rw [show table.offset + 4 + file.field table.offset 4 = table.offset + table.size by omega] at run
  refine ⟨by omega, expect_ok version, expect_ok operations, positive, opcodes, fun index operands same => ?_,
    ⟨_, cstrings_ok directories, listed⟩, rows, run, places⟩
  have small : index < 12 := (List.getElem?_eq_some_iff.1 same).1
  rw [show table.offset + 16 + index = table.offset + 15 + (index + 1) by omega, byte _ (by omega)]
  have listed : ∀ index < 12, standardOperands[index]? =
      some (0x0100000100000001010101000d >>> (8 * (index + 1)) % 2 ^ (8 * 1)) := by decide
  rw [listed index small] at same
  exact Option.some.inj same

/-! ### Debugging entries -/

theorem attribute_forms_expected : AttributeFormsExpected := by
  intro file offset form value next read
  have fixed {width : Nat} (known : (form, width) ∈ fixedForms)
      (read : (do return (← file.read offset width, offset + width) : Result (Nat × Nat)) = .ok (value, next)) :
      FormIs file offset form value next := by
    obtain ⟨_, here, read⟩ := Result.bind_ok read
    obtain rfl := (read_ok here).2
    cases read
    exact .inl ⟨width, known, rfl, rfl⟩
  unfold File.formValue at read
  split at read
  any_goals exact fixed (by decide) read
  · exact .inr (.inl ⟨rfl, uleb_ok read⟩)
  · obtain ⟨⟨text, after⟩, here, read⟩ := Result.bind_ok read
    cases read
    obtain ⟨named, place⟩ := cstring_ok here
    exact .inr (.inr (.inr (.inl ⟨rfl, rfl, text.toList, named, place⟩)))
  · obtain ⟨⟨size, after⟩, here, read⟩ := Result.bind_ok read
    cases read
    exact .inr (.inr (.inr (.inr ⟨rfl, rfl, size, after, uleb_ok here, rfl⟩)))
  · cases read
    exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
  · cases read

theorem unit_expected : UnitExpected := by
  intro file sections files calls read
  unfold File.callsOf at read
  obtain ⟨info, found, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨length, lengthAt, read⟩ := Result.bind_ok read
  obtain rfl := (read_ok lengthAt).2
  obtain ⟨_, whole, read⟩ := Result.bind_ok read
  have whole := beq_iff_eq.1 (require_ok whole)
  obtain ⟨_, version, read⟩ := Result.bind_ok read
  obtain ⟨_, abbreviations, read⟩ := Result.bind_ok read
  obtain ⟨_, addresses, read⟩ := Result.bind_ok read
  refine ⟨info, ?_, by omega, expect_ok version, expect_ok abbreviations, expect_ok addresses⟩
  unfold File.section_ at found
  simp only [beq_eq_decide] at found
  split at found
  · rename_i only; cases found; exact only
  · cases found
  · cases found

end AMDGPU.Frontend
