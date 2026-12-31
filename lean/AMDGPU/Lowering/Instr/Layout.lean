import AMDGPU.Lowering.Instr.LayoutSpec
import AMDGPU.Lowering.Instr.MemoryRows
import Mathlib.Data.Fintype.Prod

/-! Proofs for the layouts of the matrix instructions. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem matrix_layout_expected : MatrixLayoutExpected := by
  refine ⟨fun rows k lane half => ⟨?_, ?_⟩, fun k lane => ⟨rfl, ?_, ?_⟩, fun trans count k r c _ _ row column => ?_⟩
  · simp only [matrixRowLane, matrixDistance, matrixItem, Bool.false_eq_true, ite_false]
  · simp only [matrixRowLane, matrixDistance, matrixItem, ite_true]
  · simp only [matrixDistance, Bool.false_eq_true, ite_false, Fin.val_zero, Fin.val_one]
    omega
  · simp only [matrixDistance, Bool.false_eq_true, ite_false, Fin.val_zero]
    omega
  · cases trans
    · refine ⟨(⟨4 * r + c / 2, by omega⟩, ⟨c % 2, by omega⟩), ⟨?_, ?_⟩, ?_⟩
      · simp only [matrixRowLane, Bool.false_eq_true, ite_false, Fin.val_castLE]
        omega
      · simp only [matrixDistance, Bool.false_eq_true, ite_false, Fin.val_castLE]
        omega
      · rintro ⟨lane, half⟩ ⟨first, second⟩
        simp only [matrixRowLane, matrixDistance, Bool.false_eq_true, ite_false, Fin.val_castLE] at first second
        have := lane.isLt
        have := half.isLt
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only <;> omega
    · refine ⟨(⟨4 * c + r / 2, by omega⟩, ⟨r % 2, by omega⟩), ⟨?_, ?_⟩, ?_⟩
      · simp only [matrixRowLane, ite_true, Fin.val_castLE]
        omega
      · simp only [matrixDistance, ite_true, Fin.val_castLE]
        omega
      · rintro ⟨lane, half⟩ ⟨first, second⟩
        simp only [matrixRowLane, matrixDistance, ite_true, Fin.val_castLE] at first second
        have := lane.isLt
        have := half.isLt
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only <;> omega

/-- The address of a lane in the terms of `matrixItem`. -/
theorem matrix_place (rows : Nat → Nat) (k address half byte : Nat) (lane : Fin 64)
    (place : address = rows (matrixRowLane false k lane 0) + matrixDistance false lane 0) :
    address + (2 * half + byte) =
      matrixItem rows k (lane.val % 32 / 4) (2 * (lane.val % 4) + half) + byte := by
  rw [place]
  simp only [matrixRowLane, matrixDistance, matrixItem, Bool.false_eq_true, ite_false, Fin.val_zero]
  omega

/-- A one-word load whose addresses are in the registers `addr`. -/
theorem lds_word_load (r : Regs) (addr dst next : Nat) :
    ∃ op, (Instr.load 1 dst (.lds addr 0)).effect r next = .memory .lgkm op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave),
        LoadLands m g i op rest .lds dst 1 (fun lane => r.exec[lane]) fun word lane =>
          some ((r.vgpr addr)[lane].toNat + 4 * word) := by
  obtain ⟨location, found, space, queue, -⟩ := (locate_expected r addr 0 0 0 0 0).1
  have address : ∀ (word : Nat) (lane : Fin 64),
      (location.address (4 * word))[lane] = some ((r.vgpr addr)[lane].toNat + 4 * word) := fun word lane => by
    obtain ⟨other, found', -, -, value⟩ := (locate_expected r addr 0 0 0 (4 * word) lane).1
    rw [Option.some.inj (found.symm.trans found'), value]
    rfl
  obtain ⟨op, effect, lands⟩ := load_words_expected (Group := Group) (waves := waves) r (.lds addr 0) location .lgkm 1
    dst next found queue
  refine ⟨op, effect, fun m g i rest => ?_⟩
  have named : (fun word (lane : Fin 64) => (location.address (4 * word))[lane]) =
      fun word lane => some ((r.vgpr addr)[lane].toNat + 4 * word) :=
    funext fun word => funext fun lane => address word lane
  have landed := lands m g i rest
  rw [named, space] at landed
  exact landed

/-- The bytes of a loaded word are the two items of the lane. -/
theorem matrix_word (m : Machine Group waves) (g : Group) (rows : Nat → Nat) (k address : Nat) (lane : Fin 64)
    (value : Word) (place : address = rows (matrixRowLane false k lane 0) + matrixDistance false lane 0)
    (word : LoadedWord m g .vector .lds address value) (half byte : Fin 2) :
    m.Visible g .vector .lds
      (matrixItem rows k (lane.val % 32 / 4) (2 * (lane.val % 4) + half.val) + byte.val)
      (wordByte value (2 * half.val + byte.val)) := by
  have visible := word.1 (2 * half.val + byte.val) (by omega)
  rw [matrix_place rows k address half.val byte.val lane place] at visible
  exact visible

/-- One word of a load, for the active lanes only. -/
theorem active_word {m : Machine Group waves} {g : Group} {i : Fin waves} {op : Pending} {rest : Wave}
    {dst : Nat} {active : Fin 64 → Bool} {address : Fin 64 → Nat} {result : Completion}
    (lands : LoadLands m g i op rest .lds dst 1 active fun word lane => some (address lane + 4 * word))
    (allowed : m.Allows g op result) :
    (∀ lane, active lane = true → LoadedWord m g .vector .lds (address lane)
      (((m.complete g i op rest result).wave g i).regs.vgpr dst)[lane]) ∧
    Keeps rest.regs ((m.complete g i op rest result).wave g i).regs [dst] [] ∧
    (m.complete g i op rest result).global = m.global ∧ (m.complete g i op rest result).lds = m.lds := by
  obtain ⟨words, keeps, same⟩ := lands result allowed
  refine ⟨fun lane on => ?_, keeps, same⟩
  have word := words 0 Nat.zero_lt_one lane
  simp only [on, ite_true] at word
  exact word

theorem matrix_load_expected : MatrixLoadExpected Group waves := by
  intro r addr dst next k rows places
  obtain ⟨op, effect, lands⟩ := lds_word_load (Group := Group) (waves := waves) r addr dst next
  refine ⟨op, effect, fun m g i rest result allowed => ?_⟩
  obtain ⟨words, unchanged⟩ := active_word (lands m g i rest) allowed
  exact ⟨fun lane on half byte => matrix_word m g (rows lane) k _ lane _ (places lane on) (words lane on) half byte,
    unchanged⟩

/-- A layout with a two-sided inverse has each element once. -/
theorem layout_unique {items rows columns : Nat} (at_ inverse : Nat → Nat → Nat × Nat)
    (right : ∀ (r : Fin rows) (c : Fin columns), (inverse r c).1 < 32 ∧ (inverse r c).2 < items ∧
      at_ (inverse r c).1 (inverse r c).2 = (r.val, c.val))
    (left : ∀ (lane : Fin 32) (item : Fin items),
      inverse (at_ lane item).1 (at_ lane item).2 = (lane.val, item.val))
    (r : Fin rows) (c : Fin columns) :
    ∃! place : Fin 32 × Fin items, at_ place.1 place.2 = (r.val, c.val) := by
  obtain ⟨laneBound, itemBound, value⟩ := right r c
  refine ⟨(⟨_, laneBound⟩, ⟨_, itemBound⟩), value, ?_⟩
  rintro ⟨lane, item⟩ same
  have back := left lane item
  simp only at same
  rw [same] at back
  exact Prod.ext (Fin.ext (congrArg Prod.fst back).symm) (Fin.ext (congrArg Prod.snd back).symm)

/-- The lane and the item that hold an element. -/
def WarpMma.placeA : WarpMma → Nat → Nat → Nat × Nat
  | .k16, r, k => (4 * (r % 8) + k % 8 / 2, k % 2 + 2 * (r / 8) + 4 * (k / 8))
  | .k8, r, k => (4 * (r % 8) + k / 2, k % 2 + 2 * (r / 8))
  | .k8Wide, r, k => (4 * (r % 8) + k % 4, r / 8 + 2 * (k / 4))

def WarpMma.placeB : WarpMma → Nat → Nat → Nat × Nat
  | .k16, k, c => (4 * c + k % 8 / 2, k % 2 + 2 * (k / 8))
  | .k8, k, c => (4 * c + k / 2, k % 2)
  | .k8Wide, k, c => (4 * c + k % 4, k / 4)

def WarpMma.placeC (r c : Nat) : Nat × Nat := (4 * (r % 8) + c / 2, c % 2 + 2 * (r / 8))

theorem warp_mma_layout_expected : WarpMmaLayoutExpected := by
  intro shape
  refine ⟨layout_unique shape.atA shape.placeA ?_ ?_, layout_unique shape.atB shape.placeB ?_ ?_,
    layout_unique WarpMma.atC WarpMma.placeC ?_ ?_⟩
  all_goals cases shape <;> decide +kernel

theorem matrix_result_at (form : MatrixForm) (dot : List (Word × Word) → Word → Word)
    (a b c : Nat → Lanes Word) (reg : Nat) (lane : Fin 64) :
    (form.result dot a b c reg)[lane] =
      dot ((List.range form.depth).map fun k =>
        (form.factor a (form.row reg lane) k, form.factor b (lane.val % form.side) k)) (c reg)[lane] := by
  simp only [MatrixForm.result, Fin.getElem_fin, Vector.getElem_ofFn]

theorem output_place (form : MatrixForm) (small : form.large = false) (r col : Fin 16) :
    form.row (outputReg r) (outputLane r col) = r.val ∧ (outputLane r col).val % form.side = col.val := by
  have side : form.side = 16 := by rw [MatrixForm.side, small]; rfl
  have := r.isLt
  have := col.isLt
  simp only [MatrixForm.row, side, outputReg, outputLane]
  omega

/-- An element of the result, for a register and a lane that hold row `r` and column `col`. -/
theorem matrix_element (form : MatrixForm) (deep : form.depth = 16) (dot : List (Word × Word) → Word → Word)
    (a b c : Nat → Lanes Word) (reg : Nat) (lane : Fin 64) (r col : Nat) (row : form.row reg lane = r)
    (column : lane.val % form.side = col) (left right : Nat → Word) (start : Word)
    (factors : ∀ k < 16, form.factor a r k = left k ∧ form.factor b col k = right k)
    (accumulator : (c reg)[lane] = start) :
    (form.result dot a b c reg)[lane] = dot ((List.range 16).map fun k => (left k, right k)) start := by
  rw [matrix_result_at, row, column, deep, accumulator]
  refine congrArg (dot · start) (List.map_congr_left fun k member => ?_)
  have inside := List.mem_range.mp member
  rw [(factors k inside).1, (factors k inside).2]

theorem warp_mma_result_expected : WarpMmaResultExpected := by
  intro form small deep dot A B C a b c factors accumulator r col
  exact matrix_element form deep dot a b c _ _ r col (output_place form small r col).1
    (output_place form small r col).2 (A r) (B · col) _
    (fun k inside => ⟨(factors r k inside).1, (factors col k inside).2⟩) (accumulator r col)

end AMDGPU.Lowering.Rows
