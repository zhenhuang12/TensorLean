import AMDGPU.Symbolic.MetaTheory.GradientOutputs

/-!
The gradients of one head of one batch in numbers, what a run loads of them, and the sums over the passes of a loop.
-/

noncomputable section

namespace AMDGPU.Symbolic

open Finset Reconstruct.Numerics Gradients Wide Separation

/-- The tensors of one head of one batch. `element` has `Q`, `K`, `V` and `DO` for the tags 0 to 3, and `number` has
`M` and `Delta` for the tags 7 and 8. They are 0 behind their ends. -/
structure Problem where
  element : ℕ → ℕ → ℕ → ℝ
  number : ℕ → ℕ → ℚ
  scale : ℚ
  queries : ℕ
  keys : ℕ

namespace Problem

variable (P : Problem)

def weight (i j : ℕ) : ℝ := Real.exp (P.scale * scoreSum (P.element 0 i) (P.element 1 j) - P.number 7 i)
def gradient (i j : ℕ) : ℝ := P.weight i j * (scoreSum (P.element 3 i) (P.element 2 j) - P.number 8 i)
def size (i j : ℕ) : ℝ := P.weight i j * (scoreSize (P.element 3 i) (P.element 2 j) + |(P.number 8 i : ℝ)|)

/-- The ranges of the contract. -/
structure InRange : Prop where
  small : ∀ tag i d, |P.element tag i d| ≤ 6
  sums : ∀ i, |(P.number 7 i : ℝ)| ≤ 1200
  deltas : ∀ i, |(P.number 8 i : ℝ)| ≤ 9216
  scale : 0 ≤ (P.scale : ℝ) ∧ (P.scale : ℝ) ≤ 1
  weight : ∀ i j, j < P.keys → P.weight i j ≤ 1025 / 1024
  few : P.queries ≤ 2 ^ 17 ∧ P.keys ≤ 2 ^ 17

/-- Memory has the tensors where the setting says. -/
structure InMemory (setting : Setting) (atoms : ℕ → Word) (global : Memory) : Prop where
  matrices : ∀ tag < 4, ∀ tensor, setting.tensors[tag]? = some tensor → tensor.row.isSome = true ∧ tensor.unit = 2 ∧
    tensor.width = 256 ∧ ∀ i d, d < 128 →
      (i < (atoms tensor.rows).toNat → IsCode (halfAt global (tensor.pointer atoms +
        tensor.offset setting.coordinates atoms i (2 * d))) (P.element tag i d)) ∧
      ((atoms tensor.rows).toNat ≤ i → P.element tag i d = 0)
  series : ∀ tag, tag = 7 ∨ tag = 8 → ∀ tensor, setting.tensors[tag]? = some tensor → tensor.row = none ∧
    (atoms tensor.rows).toNat % 16 = 0 ∧ ∀ i,
      (i < (atoms tensor.rows).toNat → F32.number? (global.read (tensor.pointer atoms +
        tensor.offset setting.coordinates atoms i 0)) = some (P.number tag i)) ∧
      ((atoms tensor.rows).toNat ≤ i → P.number tag i = 0)

variable {P}

theorem weight_pos (i j : ℕ) : 0 ≤ P.weight i j := (Real.exp_pos _).le

theorem abs_gradient (i j : ℕ) : |P.gradient i j| ≤ P.size i j := by
  unfold gradient size
  rw [abs_mul, abs_of_nonneg (weight_pos i j)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (weight_pos i j)
  exact add_le_add_left (scoreSum_le _ _) _

theorem InRange.size_small (range : P.InRange) {i j : ℕ} (inside : j < P.keys) : P.size i j ≤ 13838 := by
  have w := range.weight i j inside
  have s := scoreSize_small (range.small 3 i) (range.small 2 j)
  have d := range.deltas i
  have pos := weight_pos (P := P) i j
  have sizePos : 0 ≤ scoreSize (P.element 3 i) (P.element 2 j) := (abs_nonneg _).trans (scoreSum_le _ _)
  unfold size
  refine (mul_le_mul w (add_le_add s d) (by positivity) (by norm_num)).trans ?_
  norm_num

end Problem

theorem scoreSum_comm (x y : ℕ → ℝ) : scoreSum x y = scoreSum y x := sum_congr rfl fun _ _ => mul_comm _ _
theorem scoreSize_comm (x y : ℕ → ℝ) : scoreSize x y = scoreSize y x := sum_congr rfl fun _ _ => mul_comm _ _

/-! ### Values of weights and gradients -/

/-- The error of a score. -/
abbrev scoreError (size : ℝ) : ℝ := 2 / 1000000 * size + 2 ^ (-110 : ℤ)

namespace Problem

variable {P : Problem} {word dot scaleWord delta : Word} {i j : ℕ}

theorem InRange.weight_near (range : P.InRange) (accurate : Approximate (device .gfx950)) (inside : j < P.keys)
    (scale : F32.number? scaleWord = some P.scale)
    (near : Near dot (scoreSum (P.element 0 i) (P.element 1 j))
        (scoreError (scoreSize (P.element 0 i) (P.element 1 j))))
    (weight : WeightOf scaleWord dot (P.number 7 i) word) :
    Near word (P.weight i j) (12 / 1000 * P.weight i j + 2 ^ (-126 : ℤ)) := by
  obtain ⟨bits, number, rfl⟩ := weight
  have small := scoreSize_small (range.small 0 i) (range.small 1 j)
  refine Gradients.weight_near accurate scale range.scale.1 range.scale.2 (near.mono ?_)
    ((scoreSum_le _ _).trans small) number (range.sums i) (range.weight i j inside)
  have t : (2 : ℝ) ^ (-110 : ℤ) ≤ 1 / 10 ^ 6 := by norm_num
  unfold scoreError
  linarith

theorem InRange.gradient_near (range : P.InRange) (inside : j < P.keys)
    (weight : Near word (P.weight i j) (12 / 1000 * P.weight i j + 2 ^ (-126 : ℤ)))
    (near : Near dot (scoreSum (P.element 3 i) (P.element 2 j))
        (scoreError (scoreSize (P.element 3 i) (P.element 2 j))))
    (number : F32.number? delta = some (P.number 8 i)) :
    Near (F32.mul .gfx950 word (F32.add .gfx950 dot (F32.negate .gfx950 delta))) (P.gradient i j)
      (122 / 10000 * P.size i j + 2 ^ (-100 : ℤ)) :=
  Gradients.gradient_near weight (weight_pos i j) (range.weight i j inside) near (scoreSum_le _ _)
    (scoreSize_small (range.small 3 i) (range.small 2 j)) number (range.deltas i)

theorem InRange.weight_rounded (range : P.InRange) (inside : j < P.keys)
    (weight : Near word (P.weight i j) (12 / 1000 * P.weight i j + 2 ^ (-126 : ℤ))) :
    Rounded (F32.toBf16 .gfx950 word) (P.weight i j) (P.weight i j) := by
  have pos := weight_pos (P := P) i j
  refine rounded_near (weight.mono ?_) (abs_of_nonneg pos).le ((range.weight i j inside).trans (by norm_num))
  have t : (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ (-100 : ℤ) := by norm_num
  linarith

theorem InRange.gradient_rounded (range : P.InRange) (inside : j < P.keys)
    (near : Near word (P.gradient i j) (122 / 10000 * P.size i j + 2 ^ (-100 : ℤ))) :
    Rounded (F32.toBf16 .gfx950 word) (P.gradient i j) (P.size i j) :=
  rounded_near near (abs_gradient i j) ((range.size_small inside).trans (by norm_num))

/-- The gradient of a hidden key. -/
theorem InRange.hidden_rounded (range : P.InRange)
    (near : Near dot (scoreSum (P.element 3 i) (P.element 2 j))
        (scoreError (scoreSize (P.element 3 i) (P.element 2 j))))
    (number : F32.number? delta = some (P.number 8 i)) :
    Rounded (F32.toBf16 .gfx950 (F32.mul .gfx950 0 (F32.add .gfx950 dot (F32.negate .gfx950 delta)))) 0 0 := by
  have none : Near 0 0 (12 / 1000 * 0 + 2 ^ (-126 : ℤ)) := ⟨0, by decide +kernel, by norm_num⟩
  have product := Gradients.gradient_near (target := .gfx950) none le_rfl (by norm_num) near (scoreSum_le _ _)
    (scoreSize_small (range.small 3 i) (range.small 2 j)) number (range.deltas i)
  simp only [zero_mul] at product
  exact rounded_near product (by simp) (by positivity)

end Problem

/-! ### Loads -/

variable {P : Problem} {G : Graph} {env : Env} {table : NodeTable} {forms : Log (Option Wide)} {atoms : ℕ → Word}
  {setting : Setting} {blocks : ℕ → ℕ}

theorem number_zero : F32.number? 0 = some 0 := by decide +kernel

theorem code_zero : IsCode 0 0 := ⟨0, by decide +kernel, by norm_num⟩

section

variable {scalars : SReg → Word} {global : Memory} {named : ℕ → Word}

/-- The halves of a loaded word are elements of a tensor. -/
theorem NodeTable.shown_element (wf : G.Wf) (known : Known? atoms env G forms)
    (eq : launchAtoms scalars global named = atoms)
    (tensors : TensorsHold setting atoms) (shown : table.shown G forms setting blocks = true)
    (memory : P.InMemory setting atoms env.global) {entry : Id × LoadedWord} (listed : entry ∈ table.loads)
    (small : entry.2.tensor < 4) (few : 64 * (atoms (blocks entry.2.tensor)).toNat + 64 ≤ 2 ^ 31) (lane : Fin 64)
    {half : ℕ} (two : half < 2) :
    IsCode (G.halfOf env entry.1 lane half) (P.element entry.2.tensor
      (64 * (atoms (blocks entry.2.tensor)).toNat + Lanes.lane entry.2.digit lane)
      ((Lanes.lane entry.2.column lane + entry.2.delta) / 2 + half)) := by
  obtain ⟨place, found, inside, block, digit, column, value⟩ := table.shown_load wf known eq tensors shown listed few
  obtain ⟨some, unit, width, each⟩ := memory.matrices _ small _ found
  obtain ⟨-, here⟩ := place.inside_lane inside lane
  obtain ⟨aligned, wide, -⟩ := here _ (List.mem_singleton_self _)
  have wide := wide some
  rw [width] at wide
  have columnEq : place.columnAt lane = Lanes.lane entry.2.column lane := by rw [Elements.columnAt, column]
  have rowEq : place.rowAt atoms lane = 64 * (atoms (blocks entry.2.tensor)).toNat + Lanes.lane entry.2.digit lane := by
    rw [Elements.rowAt, Elements.digitAt, block, digit]
  rw [columnEq] at aligned wide
  rw [← rowEq]
  obtain ⟨inMemory, outside⟩ := each (place.rowAt atoms lane)
      ((Lanes.lane entry.2.column lane + entry.2.delta) / 2 + half) (by omega)
  unfold Graph.halfOf
  rw [value lane]
  split
  · rename_i below
    rw [read_half _ _ two]
    have code := inMemory below
    obtain ⟨stride, row⟩ := Option.isSome_iff_exists.mp some
    convert code using 2
    unfold Elements.total RowTensor.offset
    rw [row, columnEq]
    dsimp only
    omega
  · rename_i above
    rw [outside (Nat.not_lt.mp above)]
    have : (0 : Word).extractLsb' (16 * half) 16 = 0 := by simp
    rw [this]
    exact code_zero

/-- A loaded word is a number of a query. -/
theorem NodeTable.shown_number (wf : G.Wf) (known : Known? atoms env G forms)
    (eq : launchAtoms scalars global named = atoms)
    (tensors : TensorsHold setting atoms) (shown : table.shown G forms setting blocks = true)
    (memory : P.InMemory setting atoms env.global) {entry : Id × LoadedWord} (listed : entry ∈ table.loads)
    (kind : entry.2.tensor = 7 ∨ entry.2.tensor = 8) (few : 64 * (atoms (blocks entry.2.tensor)).toNat + 64 ≤ 2 ^ 31)
    (lane : Fin 64) :
    F32.number? (G.value env entry.1 lane) = some (P.number entry.2.tensor
      (64 * (atoms (blocks entry.2.tensor)).toNat + (Lanes.lane entry.2.column lane + entry.2.delta) / 4)) := by
  obtain ⟨place, found, inside, block, digit, column, value⟩ := table.shown_load wf known eq tensors shown listed few
  obtain ⟨none, multiple, each⟩ := memory.series _ kind _ found
  obtain ⟨-, here⟩ := place.inside_lane inside lane
  obtain ⟨aligned, -, near⟩ := here _ (List.mem_singleton_self _)
  have unit := (tensors.shaped _ (List.mem_of_getElem? found) none).2
  obtain ⟨low, high⟩ := near none
  have columnEq : place.columnAt lane = Lanes.lane entry.2.column lane := by rw [Elements.columnAt, column]
  have rowEq : place.rowAt atoms lane = 64 * (atoms (blocks entry.2.tensor)).toNat + place.digitAt lane := by
    rw [Elements.rowAt, block]
  rw [unit, columnEq] at low high
  rw [columnEq] at aligned
  obtain ⟨inMemory, outside⟩ := each (64 * (atoms (blocks entry.2.tensor)).toNat +
    (Lanes.lane entry.2.column lane + entry.2.delta) / 4)
  rw [value lane, rowEq]
  split
  · rename_i below
    have number := inMemory (by omega)
    convert number using 3
    unfold Elements.total RowTensor.offset
    rw [none, unit, columnEq, block]
    dsimp only
    omega
  · rename_i above
    rw [outside (by omega)]
    exact number_zero

end

/-! ### Sums over the passes -/

/-- The registers hold the sums of `x i column * w i row` over the first `64 * passes` rows `i`. The terms have the
magnitudes `|x i column| * z i row`. -/
def SumsAt (env : Env) (wave : ℕ) (first : List VReg) (x w z : ℕ → ℕ → ℝ) (seen : ℕ → Prop) (passes : ℕ) : Prop :=
  ∀ upper < 2, ∀ r < 16, ∀ lane : Fin 64, seen (sumRow wave lane) →
    Near ((env.regs.vgpr (first.getD upper 0 + r))[lane])
      (∑ i ∈ range (64 * passes), x i (sumColumn wave (16 * upper + r) lane) * w i (sumRow wave lane))
      (sumError passes (∑ i ∈ range (64 * passes), |x i (sumColumn wave (16 * upper + r) lane)| *
        z i (sumRow wave lane)))

theorem sumColumn_eq (wave lane : ℕ) {upper r : ℕ} (small : r < 16) :
    sumColumn wave (16 * upper + r) lane = 64 * upper + 32 * (wave % 2) + leftRow r lane := by
  unfold sumColumn leftRow
  rw [show (16 * upper + r) / 16 = upper by omega, show (16 * upper + r) % 16 = r by omega]

theorem SumsAt.zero {wave : ℕ} {first : List VReg} {x w z : ℕ → ℕ → ℝ} {seen : ℕ → Prop}
    (clear : ∀ upper < 2, ∀ r < 16, ∀ lane : Fin 64, (env.regs.vgpr (first.getD upper 0 + r))[lane] = 0) :
    SumsAt env wave first x w z seen 0 := by
  intro upper two r small lane _
  rw [clear upper two r small lane]
  exact ⟨0, number_zero, by simp [sumError]⟩

/-- One more pass. -/
theorem SumsAt.step {last : SymPoint} {supply : Supply} {wave : ℕ} {rows : PassRows} (waveSmall : wave < 4)
    (checked : Checked last.regs.graph env table supply) (transpose : BlockTranspose (device .gfx950))
    (close : ChainClose (device .gfx950)) {products : List Product} {first : List VReg} {left tag : ℕ}
    (leftSmall : left < 9) (tagSmall : tag < 16) (two : products.length = 2) (firstTwo : first.length = 2)
    (chained : products.all (·.chained last.regs.graph 4) = true)
    (adds : (products.zip first).all (fun entry => last.regs.adds entry.1 entry.2) = true)
    (fits : ∀ upper < 2, (products.getD upper ⟨0, [], []⟩).fits last.regs.graph table supply wave 4
      (sumLeft left wave upper) (sumRight tag wave) = true)
    {x w z : ℕ → ℕ → ℝ} {passes : ℕ}
    (elements : ∀ k d, rows.elements left k d = x (64 * passes + k) d)
    (factor : ∀ row column half, rows.meaning tag row column half → rows.seen column →
      Rounded half (w (64 * passes + row) column) (z (64 * passes + row) column))
    (suppliedL : Supplied last.regs.graph env table supply wave rows.meaning left)
    (suppliedW : Supplied last.regs.graph env table supply wave rows.meaning tag)
    (small : ∀ tag < 9, ∀ i d, |rows.elements tag i d| ≤ 6) (xSmall : ∀ i d, |x i d| ≤ 6)
    (wSize : ∀ i c, rows.seen c → |w i c| ≤ z i c) (zSize : ∀ i c, rows.seen c → z i c ≤ 2 ^ (20 : ℕ))
    (early : passes < 2048) (sums : SumsAt env wave first x w z rows.seen passes) :
    SumsAt (last.after env) wave first x w z rows.seen (passes + 1) := by
  intro upper upperSmall r rSmall lane seen
  obtain ⟨p₀, p₁, rfl⟩ := List.length_eq_two.mp two
  obtain ⟨f₀, f₁, rfl⟩ := List.length_eq_two.mp firstTwo
  simp only [List.all_cons, List.all_nil, Bool.and_true, List.zip_cons_cons, List.zip_nil_right,
    Bool.and_eq_true] at chained adds
  have here : ([p₀, p₁].getD upper ⟨0, [], []⟩).chained last.regs.graph 4 = true ∧
      last.regs.adds ([p₀, p₁].getD upper ⟨0, [], []⟩) ([f₀, f₁].getD upper 0) = true := by
    have : upper = 0 ∨ upper = 1 := by omega
    rcases this with rfl | rfl
    · exact ⟨chained.1, adds.1⟩
    · exact ⟨chained.2, adds.2⟩
  obtain ⟨before, after⟩ := SymRegs.adds_sound (env := env) checked.wf here.2 rSmall lane
  have start := sums upper upperSmall r rSmall lane seen
  rw [← before] at start
  rw [after, show 64 * (passes + 1) = 64 * passes + 64 by ring, sum_range_add, sum_range_add]
  have column := sumColumn_eq wave lane (upper := upper) rSmall
  have rowSmall : sumRow wave lane = 32 * (wave / 2) + lane % 32 := rfl
  have bounded : (∑ i ∈ range (64 * passes), |x i (sumColumn wave (16 * upper + r) lane)| * z i (sumRow wave lane)) ≤
      2 ^ (50 : ℕ) := by
    have pos (i : ℕ) : 0 ≤ z i (sumRow wave lane) := (abs_nonneg _).trans (wSize i _ seen)
    refine (sum_le_sum fun i _ => mul_le_mul (xSmall i _) (zSize i _ seen) (pos i) (by norm_num)).trans ?_
    simp only [sum_const, card_range, nsmul_eq_mul]
    have : ((64 * passes : ℕ) : ℝ) ≤ 64 * 2048 := by exact_mod_cast Nat.mul_le_mul_left 64 early.le
    refine (mul_le_mul_of_nonneg_right this (by norm_num)).trans ?_
    norm_num
  have below : |∑ i ∈ range (64 * passes), x i (sumColumn wave (16 * upper + r) lane) * w i (sumRow wave lane)| ≤
      ∑ i ∈ range (64 * passes), |x i (sumColumn wave (16 * upper + r) lane)| * z i (sumRow wave lane) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (wSize i _ seen) (abs_nonneg _)
  have next := Product.sum_near checked transpose close leftSmall upperSmall here.1 (fits upper upperSmall) waveSmall
    tagSmall (w := fun k c => w (64 * passes + k) c) (z := fun k c => z (64 * passes + k) c) factor suppliedL
    suppliedW small rSmall lane seen (fun k => wSize _ _ seen) (fun k => zSize _ _ seen) early below bounded start
  simp only [elements, ← column, ← rowSmall] at next
  exact next

end AMDGPU.Symbolic
