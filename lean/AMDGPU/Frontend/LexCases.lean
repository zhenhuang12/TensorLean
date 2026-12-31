import AMDGPU.Frontend.LexSpec

/-! Fields, lists, slices and edits of a file, and the captured containers. -/

namespace AMDGPU.Frontend

theorem testBit_field (file : File) (offset count bit : Nat) :
    (file.field offset count).testBit bit =
      (decide (bit < 8 * count) && file.bits.testBit (8 * offset + bit)) := by
  simp [File.field, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem read_expected : ReadExpected := by
  intro file offset count value
  unfold File.read
  by_cases inside : offset + count ≤ file.size
  · simp [inside, eq_comm]
  · simp [inside]

theorem field_expected : FieldExpected := by
  intro file offset count
  refine ⟨by simp [File.field, Nat.mod_one], ?_⟩
  have small : file.field offset 1 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  rw [show 256 = 2 ^ 8 from rfl, Nat.add_comm (file.field offset 1),
    Nat.two_pow_add_eq_or_of_lt small]
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_or, Nat.testBit_two_pow_mul, testBit_field]
  by_cases low : bit < 8
  · simp [low, show ¬8 ≤ bit by omega, show bit < 8 * (count + 1) by omega]
  · simp only [ge_iff_le, show 8 ≤ bit by omega, decide_true, Bool.true_and, Nat.mul_one, low,
      decide_false, Bool.false_and, Bool.or_false]
    rw [show 8 * (offset + 1) + (bit - 8) = 8 * offset + bit by omega]
    congr 1
    exact decide_eq_decide.2 (by omega)

theorem pieces_length (width levels bits : Nat) (rest : List Nat) :
    (File.pieces width levels bits rest).length = 2 ^ levels + rest.length := by
  induction levels generalizing bits rest with
  | zero => simp [File.pieces, Nat.add_comm]
  | succ levels ih => simp only [File.pieces, ih, Nat.pow_succ]; omega

theorem pieces_append (width levels bits : Nat) (rest : List Nat) :
    File.pieces width levels bits rest = File.pieces width levels bits [] ++ rest := by
  induction levels generalizing bits rest with
  | zero => simp [File.pieces]
  | succ levels ih =>
    simp only [File.pieces]
    rw [ih _ (File.pieces _ _ _ rest), ih _ rest, ih _ (File.pieces _ _ _ [])]
    simp

theorem pieces_get (width : Nat) : ∀ (levels bits : Nat) (rest : List Nat) (i : Nat),
    i < 2 ^ levels →
      (File.pieces width levels bits rest)[i]? = some (bits >>> (width * i) % 2 ^ width) := by
  intro levels
  induction levels with
  | zero =>
    intro bits rest i small
    obtain rfl : i = 0 := by simpa using small
    simp [File.pieces]
  | succ levels ih =>
    intro bits rest i small
    simp only [File.pieces]
    by_cases low : i < 2 ^ levels
    · rw [ih _ _ _ low]
      congr 1
      apply Nat.eq_of_testBit_eq
      intro bit
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases inside : bit < width
      · have : width * i + bit < width * 2 ^ levels := by
          have := Nat.mul_le_mul_left width (Nat.succ_le_of_lt low)
          rw [Nat.mul_succ] at this
          omega
        simp [this]
      · simp [inside]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
      have small : j < 2 ^ levels := by rw [Nat.pow_succ] at small; omega
      rw [pieces_append, List.getElem?_append_right (by simp [pieces_length])]
      rw [show 2 ^ levels + j - (File.pieces width levels (bits % 2 ^ (width * 2 ^ levels)) []).length = j
        by simp [pieces_length], ih _ _ _ small, ← Nat.shiftRight_add, Nat.mul_add]

theorem lists_expected : ListsExpected := by
  intro file
  have bytes_fit : file.size < 2 ^ (Nat.log2 file.size + 1) := Nat.lt_log2_self
  have words_fit : file.size / 4 ≤ 2 ^ Nat.log2 file.size := by
    rw [Nat.pow_succ] at bytes_fit; omega
  refine ⟨?_, ?_, fun i small => ?_, fun i small => ?_⟩
  · simp only [File.bytes, List.length_take, pieces_length, List.length_nil]; omega
  · simp only [File.words, List.length_take, pieces_length, List.length_nil]; omega
  · rw [File.bytes, List.getElem?_take_of_lt small, pieces_get _ _ _ _ _ (by omega)]
    rfl
  · rw [File.words, List.getElem?_take_of_lt small, pieces_get _ _ _ _ _ (by omega)]
    simp only [File.field, ← Nat.mul_assoc]

theorem slice_expected : SliceExpected := by
  intro file part offset count
  have fields : ∀ start width, start + width ≤ count →
      (⟨count, file.field offset count⟩ : File).field start width = file.field (offset + start) width := by
    intro start width fits
    apply Nat.eq_of_testBit_eq
    intro bit
    simp only [testBit_field]
    by_cases small : bit < 8 * width
    · simp only [small, decide_true, Bool.true_and, show 8 * start + bit < 8 * count by omega]
      congr 1; omega
    · simp [small]
  constructor
  · intro sliced
    obtain ⟨_, read, sliced⟩ := Result.bind_ok sliced
    obtain ⟨inside, rfl⟩ := (read_expected _ _ _ _).1 read
    cases sliced
    exact ⟨inside, rfl, Nat.mod_lt _ (Nat.two_pow_pos _), fields⟩
  · rintro ⟨inside, size, small, same⟩
    have whole := same 0 count (by omega)
    have bits : part.bits = file.field offset count := by
      simpa [File.field, Nat.mod_eq_of_lt small] using whole
    unfold File.slice
    rw [(read_expected _ _ _ _).2 ⟨inside, rfl⟩, ← bits, ← size]
    rfl

theorem testBit_patch (file : File) (offset count value bit : Nat) :
    (file.patch offset count value).bits.testBit bit =
      if bit < 8 * offset then file.bits.testBit bit
      else if bit < 8 * (offset + count) then value.testBit (bit - 8 * offset)
      else file.bits.testBit bit := by
  have low : file.field 0 offset < 2 ^ (8 * offset) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have middle : value % 2 ^ (8 * count) < 2 ^ (8 * count) := Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [File.patch]
  rw [Nat.add_comm (file.field 0 offset), Nat.two_pow_add_eq_or_of_lt low,
    Nat.add_comm (value % _), Nat.two_pow_add_eq_or_of_lt middle]
  simp only [Nat.testBit_or, Nat.testBit_two_pow_mul, testBit_field, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, ge_iff_le]
  split
  · rename_i before
    simp [before, show ¬8 * offset ≤ bit by omega]
  · rename_i after
    split
    · simp [show 8 * offset ≤ bit by omega, after, show ¬8 * count ≤ bit - 8 * offset by omega,
        show bit - 8 * offset < 8 * count by omega]
    · simp only [show 8 * offset ≤ bit by omega, after, show 8 * count ≤ bit - 8 * offset by omega,
        show ¬bit - 8 * offset < 8 * count by omega, decide_true, decide_false, Bool.true_and,
        Bool.false_and, Bool.or_false]
      congr 1; omega

theorem patch_expected : PatchExpected := by
  intro file offset count value
  refine ⟨rfl, ?_, fun start width apart => ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro bit
    simp only [testBit_field, testBit_patch, Nat.testBit_mod_two_pow]
    by_cases small : bit < 8 * count
    · simp [small, show 8 * offset + bit < 8 * (offset + count) by omega,
        show ¬8 * offset + bit < 8 * offset by omega]
    · simp [small]
  · apply Nat.eq_of_testBit_eq
    intro bit
    simp only [testBit_field, testBit_patch]
    by_cases small : bit < 8 * width
    · rcases apart with before | after
      · simp [show 8 * start + bit < 8 * offset by omega]
      · simp [show ¬8 * start + bit < 8 * offset by omega,
          show ¬8 * start + bit < 8 * (offset + count) by omega]
    · simp [small]

theorem captured_files_expected : CapturedFilesExpected := by
  unfold CapturedFilesExpected; decide +kernel

theorem wrong_files_expected : WrongFilesExpected := by
  unfold WrongFilesExpected; decide +kernel

end AMDGPU.Frontend
