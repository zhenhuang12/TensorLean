import AMDGPU.Lowering.Instr.ProductSpec
import AMDGPU.Lowering.Instr.Layout

/-! Proofs for products of matrices in tiles. -/

namespace AMDGPU.Lowering.Rows

theorem side_cases (form : MatrixForm) : form.side = 16 ∨ form.side = 32 := by
  unfold MatrixForm.side
  split <;> simp

theorem tile_place (form : MatrixForm) (r c : Nat) (row : r < form.side) (column : c < form.side) :
    tileReg form r < form.outputRegs ∧ form.row (tileReg form r) (tileLane form r c) = r ∧
      (tileLane form r c).val % form.side = c := by
  simp only [MatrixForm.row, MatrixForm.outputRegs, tileReg, tileLane, Fin.val_ofNat]
  rcases side_cases form with side | side <;> rw [side] at row column ⊢ <;> norm_num <;> omega

theorem tile_layout_expected : TileLayoutExpected := by
  intro form reg lane inside
  have small := lane.isLt
  simp only [MatrixForm.outputRegs] at inside
  have positive : 0 < form.side := by rcases side_cases form with side | side <;> omega
  refine ⟨(⟨form.row reg lane, ?_⟩, ⟨lane.val % form.side, Nat.mod_lt _ positive⟩), ⟨?_, Fin.ext ?_⟩, ?_⟩
  · simp only [MatrixForm.row]
    rcases side_cases form with side | side <;> rw [side] at inside ⊢ <;> norm_num at inside ⊢ <;> omega
  · simp only [MatrixForm.row, tileReg]
    rcases side_cases form with side | side <;> rw [side] at inside ⊢ <;> norm_num at inside ⊢ <;> omega
  · simp only [MatrixForm.row, tileLane, Fin.val_ofNat]
    rcases side_cases form with side | side <;> rw [side] at inside ⊢ <;> norm_num at inside ⊢ <;> omega
  · rintro ⟨r, c⟩ ⟨rfl, rfl⟩
    obtain ⟨-, row, column⟩ := tile_place form r c r.isLt c.isLt
    exact Prod.ext (Fin.ext row.symm) (Fin.ext column.symm)

theorem tiled_product_expected : TiledProductExpected := by
  intro form dot steps A B C a b acc factors start turns i j
  have positive : 0 < form.side := by rcases side_cases form with side | side <;> omega
  have row := Nat.mod_lt i positive
  have column := Nat.mod_lt j positive
  have wholeRow : form.side * (i / form.side) + i % form.side = i := Nat.div_add_mod _ _
  have wholeColumn : form.side * (j / form.side) + j % form.side = j := Nat.div_add_mod _ _
  obtain ⟨reg, place, side⟩ := tile_place form _ _ row column
  have steps_ : ∀ n ≤ steps, (acc n (i / form.side) (j / form.side) (tileReg form (i % form.side)))[
      tileLane form (i % form.side) (j % form.side)] = deepDot dot form.depth n (A i) (B · j) (C i j) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [start _ _ _ row _ column, wholeRow, wholeColumn]
      rfl
    | succ n previous =>
      intro inside
      rw [turns n inside _ _ _ reg, matrix_result_at, place, side, previous (by omega)]
      unfold deepDot
      rw [List.range_succ, List.foldl_append]
      refine congrArg (dot · _) (List.map_congr_left fun k member => ?_)
      have small := List.mem_range.mp member
      have left := (factors n inside (i / form.side) (j / form.side) _ row k small).1
      have right := (factors n inside (i / form.side) (j / form.side) _ column k small).2
      rw [left, right, wholeRow, wholeColumn]
  exact steps_ steps le_rfl

/-- The bytes of an item that lies inside a word. -/
theorem item_byte (word : Word) (bits shift byte : Nat) (inside : 8 * byte + 8 ≤ bits) (short : bits ≤ 32) :
    wordByte (word >>> (8 * shift) &&& BitVec.ofNat 32 (2 ^ bits - 1)) byte = wordByte word (shift + byte) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i small
  simp only [wordByte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  have low : 8 * byte + i < bits := by omega
  have whole : 8 * byte + i < 32 := by omega
  simp only [small, low, whole, decide_true, Bool.true_and, Bool.and_true]
  congr 1
  omega

/-- The deep products of 8-bit floating-point formats. -/
theorem factor_load_deep (form : MatrixForm) (regs : Nat → Lanes Word) (rows : Nat → Nat) (memory : Memory)
    (special : form.deep = true ∧ form.itemBits = 8) (real : form.format ≠ .i8)
    (loaded : ∀ lane : Fin 64, ∀ word < form.inputRegs, ∀ byte < 4,
      wordByte (regs word)[lane] byte = memory (rows (lane.val % form.side) +
        factorOffset form (lane.val / form.side) word + byte))
    (line : Nat) (row : line < form.side) (k : Nat) (inside : k < form.depth) :
    wordByte (form.factor regs line k) 0 = memory (rows line + k) := by
  have byte_of_word : ∀ (position : Nat) (lane : Fin 64),
      wordByte ((regs (position * 8 / 32))[lane] >>> (position * 8 % 32) &&& BitVec.ofNat 32 (2 ^ 8 - 1)) 0 =
        wordByte (regs (position / 4))[lane] (position % 4) := by
    intro position lane
    have index : position * 8 / 32 = position / 4 := by omega
    have shift : position * 8 % 32 = 8 * (position % 4) := by omega
    rw [index, shift, item_byte _ _ _ _ (by omega) (by omega), Nat.add_zero]
  obtain ⟨format, large, _, clamp⟩ := form
  obtain ⟨rfl, bits⟩ := special
  cases format with
  | f32 | f32Flush | f16 | bf16 => simp [MatrixForm.itemBits] at bits
  | i8 => exact absurd rfl real
  | fp8 first second =>
    simp only [MatrixForm.depth, MatrixForm.perLane, MatrixForm.side, MatrixForm.inputRegs, MatrixForm.factor,
      MatrixForm.place, MatrixForm.itemBits, factorOffset, ite_true] at *
    cases large <;> simp only [Bool.false_eq_true, ite_true, ite_false] at *
    · refine (byte_of_word _ _).trans ((loaded _ _ (by omega) _ (by omega)).trans (congrArg memory ?_))
      simp only [Fin.val_ofNat]
      rw [show (line + 16 * (k / 16 % (64 / 16))) % 64 % 16 = line by omega]
      omega
    · refine (byte_of_word _ _).trans ((loaded _ _ (by omega) _ (by omega)).trans (congrArg memory ?_))
      simp only [Fin.val_ofNat]
      rw [show (line + 32 * (k / 16 % (64 / 32))) % 64 % 32 = line by omega]
      omega

theorem factor_load_expected : FactorLoadExpected := by
  intro form regs rows memory loaded line row k deep byte small
  by_cases special : (form.deep = true ∧ form.itemBits = 8) ∧ form.format ≠ .i8
  · rw [special.1.2] at small ⊢
    obtain rfl : byte = 0 := by omega
    simpa using factor_load_deep form regs rows memory special.1 special.2 loaded line row k deep
  have plain : form.deep = true → ∀ first second, form.format ≠ .fp8 first second := fun isDeep first second isByte =>
    special ⟨⟨isDeep, by simp [MatrixForm.itemBits, isByte]⟩, by simp [isByte]⟩
  have offsets : ∀ part word, factorOffset form part word = part * (4 * form.inputRegs) + 4 * word := by
    intro part word
    unfold factorOffset
    split
    · rename_i format shape
      exact absurd format (plain shape _ _)
    · rfl
  simp only [offsets, ← Nat.add_assoc] at loaded
  obtain ⟨size, bits, sizes⟩ : ∃ size, form.itemBits = 8 * size ∧ (size = 1 ∨ size = 2 ∨ size = 4) := by
    unfold MatrixForm.itemBits
    split
    · exact ⟨4, rfl, by omega⟩
    · exact ⟨4, rfl, by omega⟩
    · exact ⟨2, rfl, by omega⟩
    · exact ⟨2, rfl, by omega⟩
    · exact ⟨1, rfl, by omega⟩
    · exact ⟨1, rfl, by omega⟩
  obtain ⟨words, count, full⟩ : ∃ words, form.perLane * size = 4 * words ∧ 0 < words := by
    unfold MatrixForm.perLane
    unfold MatrixForm.itemBits at bits
    split at bits <;> rename_i format <;> simp only [format] at *
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · obtain rfl : size = 2 := by omega
      cases form.deep
      · exact ⟨2, rfl, by omega⟩
      · exact ⟨4, rfl, by omega⟩
    · obtain rfl : size = 2 := by omega
      cases form.deep
      · exact ⟨2, rfl, by omega⟩
      · exact ⟨4, rfl, by omega⟩
    · obtain rfl : size = 1 := by omega
      cases form.deep
      · exact ⟨2, rfl, by omega⟩
      · exact ⟨8, rfl, by omega⟩
    · obtain rfl : size = 1 := by omega
      cases form.deep
      · exact ⟨2, rfl, by omega⟩
      · exact ⟨4, rfl, by omega⟩
  have input : form.inputRegs = words := by
    unfold MatrixForm.inputRegs
    rw [bits, show form.perLane * (8 * size) = 32 * words by rw [Nat.mul_left_comm, count]; omega]
    omega
  have positive : 0 < form.perLane := by
    rcases Nat.eq_zero_or_pos form.perLane with zero | positive
    · rw [zero] at count
      omega
    · exact positive
  have part : k / form.perLane < 64 / form.side := by
    unfold MatrixForm.depth at deep
    rw [Nat.div_lt_iff_lt_mul positive]
    rcases side_cases form with side | side <;> rw [side] at deep ⊢ <;> omega
  have place : form.place k = (k % form.perLane, k / form.perLane) := by
    unfold MatrixForm.place
    split
    · rename_i format shape
      exact absurd format (plain shape _ _)
    · rfl
  have item := Nat.mod_lt k positive
  have split := Nat.div_add_mod k form.perLane
  rw [bits, Nat.mul_div_cancel_left _ (by omega : 0 < 8)] at small
  suffices item_ : ∀ section_ position, section_ < 64 / form.side → position < form.perLane →
      form.perLane * section_ + position = k →
      wordByte ((regs (position * form.itemBits / 32))[Fin.ofNat 64 (line + form.side * section_)] >>>
        (position * form.itemBits % 32) &&& BitVec.ofNat 32 (2 ^ form.itemBits - 1)) byte =
        memory (rows line + k * (form.itemBits / 8) + byte) from by
    simpa only [MatrixForm.factor, place] using item_ _ _ part item split
  clear part item split
  intro section_ position part item split
  have at_ : (Fin.ofNat 64 (line + form.side * section_)).val % form.side = line ∧
      (Fin.ofNat 64 (line + form.side * section_)).val / form.side = section_ := by
    simp only [Fin.val_ofNat]
    rcases side_cases form with side | side <;> rw [side] at row part ⊢ <;> omega
  -- the byte offset of the item in the words of the lane
  have offset : position * form.itemBits = 8 * (position * size) := by rw [bits, Nat.mul_left_comm]
  have bound : position * size + size ≤ 4 * words := by
    rw [← count, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right size item
  rw [offset]
  have wordIndex : 8 * (position * size) / 32 = position * size / 4 := by omega
  have shift : 8 * (position * size) % 32 = 8 * (position * size % 4) := by omega
  have aligned : position * size % 4 + size ≤ 4 := by rcases sizes with rfl | rfl | rfl <;> omega
  rw [wordIndex, shift, item_byte _ _ _ _ (by omega) (by omega),
    loaded _ _ (by rw [input]; omega) _ (by omega), at_.1, at_.2, input, bits,
    Nat.mul_div_cancel_left _ (by omega : 0 < 8)]
  congr 1
  have whole : k * size = section_ * (4 * words) + position * size := by
    rw [← split, ← count, Nat.add_mul]
    ring
  rw [whole]
  omega

end AMDGPU.Lowering.Rows
