import AMDGPU.Lowering.Instr.WarpProductSpec
import AMDGPU.Lowering.Instr.Gather
import AMDGPU.Lowering.Instr.Product
import AMDGPU.Lowering.Instr.MatrixRows

/-! Proof for `mma.sync` as a whole row. -/

namespace AMDGPU.Lowering.Rows

theorem setAll_range (r : Regs) (dst : Nat) (value : Nat → Lanes Word) (n : Nat) :
    let r' := r.setAll ((List.range n).map fun reg => .v (dst + reg) Pending.allLanes (value reg))
    (∀ reg < n, r'.vgpr (dst + reg) = value reg) ∧ Keeps r r' ((List.range n).map (dst + ·)) [] := by
  induction n with
  | zero => exact ⟨fun _ impossible => absurd impossible (Nat.not_lt_zero _), Keeps.refl r⟩
  | succ n step =>
    obtain ⟨values, keeps⟩ := step
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, setAll_append, setAll_cons, setAll_nil]
    refine ⟨fun reg small => ?_, fun index outside => ?_, fun index _ => keeps.2 index List.not_mem_nil⟩
    · by_cases last : reg = n
      · subst last
        rw [vgpr_set_v, ite_eq_left rfl]
        refine Vector.ext fun lane bound => ?_
        rw [mergeLanes_get _ _ _ _ bound]
        simp [Pending.allLanes]
      · rw [vgpr_set_v, ite_eq_right fun equal => last (Nat.add_left_cancel equal)]
        exact values reg (by omega)
    · simp only [List.mem_append, List.mem_singleton, not_or] at outside
      rw [vgpr_set_v, ite_eq_right outside.2]
      exact keeps.1 index outside.1

/-- A matrix instruction whose addend is its destination. -/
theorem matrix_run (r : Regs) (full : r.full = true) (target : Target) (form : MatrixForm) (dst a b : Nat) :
    ∃ r', Run [.matrix target form dst a b (.inl dst)] r r' ∧
      (∀ reg < form.outputRegs, r'.vgpr (dst + reg) =
        form.result ((if form.clamp then (device target).clampedMatrix else (device target).matrix) form.format)
          (r.block a form.inputRegs) (r.block b form.inputRegs) (r.block dst form.outputRegs) reg) ∧
      Keeps r r' ((List.range form.outputRegs).map (dst + ·)) [] := by
  have effect : ∀ next, (Instr.matrix target form dst a b (.inl dst)).effect r next =
      .regs ((List.range form.outputRegs).map fun reg => .v (dst + reg) Pending.allLanes
        (form.result ((if form.clamp then (device target).clampedMatrix else (device target).matrix) form.format)
          (r.block a form.inputRegs) (r.block b form.inputRegs) (r.block dst form.outputRegs) reg)) next := fun next => by
    simp only [Instr.effect, full, ite_true]
  obtain ⟨values, keeps⟩ := setAll_range r dst _ form.outputRegs
  exact ⟨_, run_single effect, values, keeps⟩

namespace WarpProduct

variable (p : WarpProduct)

/-- What the layouts say about the word that holds an element. -/
theorem words_a : ∀ (shape : WarpMma) (line : Fin 16) (k : Fin 16), k.val < shape.depth →
    let place := shape.placeA line k
    place.1 < 32 ∧ place.2 < shape.itemsA ∧ shape.atA place.1 place.2 = (line.val, k.val) ∧
      (shape ≠ .k8Wide → k.val - k.val % 2 < shape.depth ∧ shape.placeA line (k.val - k.val % 2) = (place.1, place.2 - place.2 % 2) ∧
        place.2 % 2 = k.val % 2) := by
  intro shape
  cases shape <;> decide +kernel

theorem words_b : ∀ (shape : WarpMma) (column : Fin 8) (k : Fin 16), k.val < shape.depth →
    let place := shape.placeB k column
    place.1 < 32 ∧ place.2 < shape.itemsB ∧ shape.atB place.1 place.2 = (k.val, column.val) ∧
      (shape ≠ .k8Wide → k.val - k.val % 2 < shape.depth ∧ shape.placeB (k.val - k.val % 2) column = (place.1, place.2 - place.2 % 2) ∧
        place.2 % 2 = k.val % 2) := by
  intro shape
  cases shape <;> decide +kernel

theorem words_c : ∀ (row : Fin 16) (column : Fin 8), let place := WarpMma.placeC row column
    place.1 < 32 ∧ place.2 < 4 ∧ WarpMma.atC place.1 place.2 = (row.val, column.val) := by
  decide +kernel

theorem items_small (shape : WarpMma) : shape.itemsA / (match shape with | .k8Wide => 1 | _ => 2) ≤ 4 ∧
    shape.itemsB / (match shape with | .k8Wide => 1 | _ => 2) ≤ 4 := by
  cases shape <;> decide

/-- The matrices of a warp, as in `WarpProductExpected`. -/
structure Spread (r : Regs) (warp : Nat) (A B C : Nat → Nat → Word) : Prop where
  a : ∀ l < 32, ∀ item < p.shape.itemsA, A (p.shape.atA l item).1 (p.shape.atA l item).2 = p.item r p.a (laneOf warp l) item
  zeroA : ∀ row k, p.shape.depth ≤ k → A row k = 0
  b : ∀ l < 32, ∀ item < p.shape.itemsB, B (p.shape.atB l item).1 (p.shape.atB l item).2 = p.item r p.b (laneOf warp l) item
  zeroB : ∀ k column, p.shape.depth ≤ k → B k column = 0
  c : ∀ l < 32, ∀ item < 4, C (WarpMma.atC l item).1 (WarpMma.atC l item).2 = (r.vgpr (p.c item))[laneOf warp l]

theorem form_facts : p.form.side = 16 ∧ p.form.outputRegs = 4 ∧ p.form.large = false ∧ p.form.inputRegs ≤ 2 ∧ p.steps ≤ 2 ∧
    p.form.depth * p.steps = 16 - (if p.shape = .k8Wide then 8 else 0) := by
  obtain ⟨shape, brain, clamp⟩ := p
  cases shape <;> cases brain <;>
    simp [WarpProduct.form, MatrixForm.side, MatrixForm.outputRegs, MatrixForm.inputRegs, MatrixForm.perLane, MatrixForm.itemBits,
      MatrixForm.depth, WarpProduct.steps, WarpProduct.packed]

theorem factor_half (brain clamp : Bool) (regs : Nat → Lanes Word) (line k : Nat) :
    (MatrixForm.mk (if brain then .bf16 else .f16) false false clamp).factor regs line k =
      (regs (k % 4 / 2))[Fin.ofNat 64 (line + 16 * (k / 4))] >>> (16 * (k % 2)) &&& 0xffff := by
  have whole : (MatrixForm.mk (if brain then .bf16 else .f16) false false clamp).factor regs line k =
      (regs (k % 4 * 16 / 32))[Fin.ofNat 64 (line + 16 * (k / 4))] >>> (k % 4 * 16 % 32) &&& 0xffff := by
    cases brain <;> rfl
  rw [whole, show k % 4 * 16 / 32 = k % 4 / 2 by omega, show k % 4 * 16 % 32 = 16 * (k % 2) by omega]

theorem factor_word (clamp : Bool) (regs : Nat → Lanes Word) (line k : Nat) :
    (MatrixForm.mk .f32 false false clamp).factor regs line k = (regs 0)[Fin.ofNat 64 (line + 16 * k)] := by
  have whole : (MatrixForm.mk .f32 false false clamp).factor regs line k =
      (regs (k % 1 * 32 / 32))[Fin.ofNat 64 (line + 16 * (k / 1))] >>> (k % 1 * 32 % 32) &&& 0xffffffff := rfl
  rw [whole]
  simp only [Nat.mod_one, Nat.zero_mul, Nat.zero_div, Nat.zero_mod, Nat.div_one]
  rw [BitVec.ushiftRight_zero]
  exact BitVec.and_allOnes

theorem block_inside (q : Regs) (first count index : Nat) (inside : index < count) :
    q.block first count index = q.vgpr (first + index) := ite_eq_left inside

/-- An element of a factor from the word that holds it. `place` gives the lane and item of an element, by its line
and `k`. -/
theorem factor_value (q : Regs) (first : Nat) (place : Nat → Nat → Nat × Nat) (value : Nat → Nat → Word) (source : Nat → Nat → Word)
    (line step k : Nat) (lineSmall : line < 16) (stepSmall : step < p.steps) (small : k < p.form.depth)
    -- `source lane register` is a word of an operand
    (words : ∀ word < p.form.inputRegs, ∀ lane : Fin 64, lane.val % 16 = line → (q.vgpr (first + word))[lane] =
      if p.firstK step word lane < p.shape.depth then
        source (place line (p.firstK step word lane)).1 ((place line (p.firstK step word lane)).2 / p.packed) else 0)
    (layout : ∀ k < 16, k < p.shape.depth → p.shape ≠ .k8Wide → k - k % 2 < p.shape.depth ∧
      place line (k - k % 2) = ((place line k).1, (place line k).2 - (place line k).2 % 2) ∧ (place line k).2 % 2 = k % 2)
    (element : ∀ k < 16, k < p.shape.depth → value line k = match p.shape with
      | .k8Wide => source (place line k).1 (place line k).2
      | _ => source (place line k).1 ((place line k).2 / 2) >>> (16 * ((place line k).2 % 2)) &&& 0xffff)
    (zero : ∀ k, p.shape.depth ≤ k → value line k = 0) :
    p.form.factor (q.block first p.form.inputRegs) line k = value line (p.form.depth * step + k) := by
  have lanes : ∀ part, part < 4 → (Fin.ofNat 64 (line + 16 * part)).val = line + 16 * part := fun part inside => by
    rw [Fin.val_ofNat]
    omega
  by_cases wide : p.shape = .k8Wide
  · obtain ⟨shape, brain, clamp, target, a, b, c, dst, v, s⟩ := p
    subst wide
    change step < 2 at stepSmall
    have depth : (WarpProduct.form ⟨.k8Wide, brain, clamp, target, a, b, c, dst, v, s⟩).depth = 4 := by
      simp [WarpProduct.form, MatrixForm.side, MatrixForm.perLane, MatrixForm.depth]
    have registers : (WarpProduct.form ⟨.k8Wide, brain, clamp, target, a, b, c, dst, v, s⟩).inputRegs = 1 := by
      simp [WarpProduct.form, MatrixForm.inputRegs, MatrixForm.perLane, MatrixForm.itemBits]
    rw [depth] at small ⊢
    rw [registers] at words ⊢
    have lane := lanes k small
    have word := words 0 (by decide : (0 : Nat) < 1) (Fin.ofNat 64 (line + 16 * k)) (by omega)
    have here : WarpProduct.firstK ⟨.k8Wide, brain, clamp, target, a, b, c, dst, v, s⟩ step 0 (Fin.ofNat 64 (line + 16 * k)) = 4 * step + k := by
      simp only [WarpProduct.firstK, depth]
      change 4 * step + 1 * ((Fin.ofNat 64 (line + 16 * k)).val / 16) + 1 * 0 = _
      omega
    rw [here] at word
    have inside : 4 * step + k < 8 := by omega
    rw [ite_eq_left (show 4 * step + k < WarpMma.depth .k8Wide from inside)] at word
    refine (factor_word clamp _ line k).trans ?_
    rw [block_inside _ _ _ _ (by decide : (0 : Nat) < 1), word]
    refine Eq.trans ?_ (element (4 * step + k) (by omega) inside).symm
    change source _ ((place line (4 * step + k)).2 / 1) = _
    rw [Nat.div_one]
  · obtain ⟨one, depth, perLane, packed, registers⟩ : p.steps = 1 ∧ p.form.depth = 16 ∧ p.form.perLane = 4 ∧ p.packed = 2 ∧
        p.form.inputRegs = 2 := by
      obtain ⟨shape, brain, clamp, target, a, b, c, dst, v, s⟩ := p
      cases shape <;> cases brain <;> first | exact absurd rfl wide |
        simp [WarpProduct.form, MatrixForm.side, MatrixForm.outputRegs, MatrixForm.inputRegs, MatrixForm.perLane, MatrixForm.itemBits,
      MatrixForm.depth, WarpProduct.steps, WarpProduct.packed]
    have form : p.form = MatrixForm.mk (if p.brain then .bf16 else .f16) false false p.clamp := by
      obtain ⟨shape, brain, clamp, target, a, b, c, dst, v, s⟩ := p
      cases shape <;> first | exact absurd rfl wide | rfl
    rw [depth] at small
    have lane := lanes (k / 4) (by omega)
    have word := words (k % 4 / 2) (by omega) (Fin.ofNat 64 (line + 16 * (k / 4))) (by omega)
    have here : p.firstK step (k % 4 / 2) (Fin.ofNat 64 (line + 16 * (k / 4))) = k - k % 2 := by
      simp only [firstK, depth, perLane, packed, lane]
      omega
    rw [here, packed] at word
    rw [registers, form, factor_half, block_inside _ _ _ _ (by omega), word]
    rw [← form, depth, show 16 * step + k = k by omega]
    by_cases inside : k < p.shape.depth
    · obtain ⟨before, same, parity⟩ := layout k small inside wide
      rw [ite_eq_left before, same]
      have given := element k small inside
      have narrow : value line k = source (place line k).1 ((place line k).2 / 2) >>> (16 * ((place line k).2 % 2)) &&& 0xffff := by
        cases kind : p.shape <;> first | exact absurd kind wide | (rw [kind] at given; exact given)
      rw [narrow, parity]
      simp only
      rw [show ((place line k).2 - k % 2) / 2 = (place line k).2 / 2 by omega]
    · have even : p.shape.depth % 2 = 0 := by cases p.shape <;> rfl
      rw [ite_eq_right (by omega), zero k (by omega)]
      simp

/-- `EXEC` is full, and the operands of the row are those of `r`. -/
structure Moving (r q : Regs) : Prop where
  keeps : Keeps r q ((List.range 16).map (p.v + ·)) [p.s, p.s + 2, p.s + 3, execReg, execReg + 1]
  full : q.pair execReg = BitVec.allOnes 64
  saved : ∀ lane, q.mask (p.s + 2) lane = r.exec[lane]

variable {p}

theorem Moving.step {r q q' : Regs} (moving : p.Moving r q) (apart : p.Apart) {vregs : List Nat} (keeps : Keeps q q' vregs [p.s])
    (inside : ∀ index ∈ vregs, p.v ≤ index ∧ index < p.v + 16) : p.Moving r q' := by
  have free := apart.free
  refine ⟨moving.keeps.trans (keeps.mono (fun index member => ?_) (by simp)), ?_, fun lane => ?_⟩
  · have := inside index member
    exact List.mem_map.mpr ⟨index - p.v, List.mem_range.mpr (by omega), by omega⟩
  · rw [← moving.full]
    simp only [Regs.pair]
    rw [keeps.2 execReg (by simp; omega), keeps.2 (execReg + 1) (by simp; omega)]
  · rw [keeps.sameMask (p.s + 2) (by simp) (by simp; omega), moving.saved]

theorem Moving.operand {r q : Regs} (moving : p.Moving r q) {register : Nat} (away : register < p.v ∨ p.v + 16 ≤ register) :
    q.vgpr register = r.vgpr register := moving.keeps.1 _ fun member => by
  obtain ⟨k, below, equal⟩ := List.mem_map.mp member
  have equal : p.v + k = register := equal
  have := List.mem_range.mp below
  omega

variable (p)

/-- The accumulator of a warp after `n` instructions, for the columns that the warp uses. -/
def Holds (r q : Regs) (warp n : Nat) : Prop :=
  ∀ A B C, p.Spread r warp A B C → ∀ (row : Fin 16) (column : Fin 8),
    (q.vgpr (p.accumulator warp + outputReg row))[outputLane row (column.castLE (by decide))] =
      deepDot p.dot p.form.depth n (A row) (B · column) (C row column)

theorem packed_place (shape : WarpMma) (a : Nat) : a < shape.itemsA ∨ a < shape.itemsB →
    a / (match shape with | .k8Wide => 1 | _ => 2) < 4 := by
  cases shape <;> simp only [WarpMma.itemsA, WarpMma.itemsB] <;> omega

theorem originA_away (apart : p.Apart) (warp step word : Nat) (lane : Fin 64) (register : Nat) (from' : Fin 64)
    (found : p.originA warp step word lane = .of register from') : register < p.v ∨ p.v + 16 ≤ register := by
  simp only [originA] at found
  split_ifs at found with inside
  cases found
  have small : p.firstK step word lane < 16 := Nat.lt_of_lt_of_le inside (by cases p.shape <;> decide)
  obtain ⟨-, item, -⟩ := words_a p.shape ⟨lane.val % 16, Nat.mod_lt _ (by decide)⟩ ⟨_, small⟩ inside
  exact apart.a _ (packed_place p.shape _ (.inl item))

theorem originB_away (apart : p.Apart) (warp step word : Nat) (lane : Fin 64) (register : Nat) (from' : Fin 64)
    (found : p.originB warp step word lane = .of register from') : register < p.v ∨ p.v + 16 ≤ register := by
  simp only [originB] at found
  split_ifs at found with inside
  cases found
  have small : p.firstK step word lane < 16 := Nat.lt_of_lt_of_le inside.1 (by cases p.shape <;> decide)
  obtain ⟨-, item, -⟩ := words_b p.shape ⟨lane.val % 16, inside.2⟩ ⟨_, small⟩ inside.1
  exact apart.b _ (packed_place p.shape _ (.inr item))

theorem originC_away (apart : p.Apart) (warp reg : Nat) (small : reg < 4) (lane : Fin 64) (register : Nat) (from' : Fin 64)
    (found : p.originC warp reg lane = .of register from') : register < p.v ∨ p.v + 16 ≤ register := by
  simp only [originC] at found
  split_ifs at found with inside
  cases found
  obtain ⟨-, item, -⟩ := words_c ⟨4 * (lane.val / 16) + reg, by omega⟩ ⟨lane.val % 16, inside⟩
  exact apart.c _ item

/-- One matrix instruction with its factors. -/
theorem step_run (r q : Regs) (apart : p.Apart) (moving : p.Moving r q) (warp step : Nat) (two : warp < 2) (stepSmall : step < p.steps)
    (holds : p.Holds r q warp step) :
    ∃ q', Run (p.stepCode warp step) q q' ∧ p.Moving r q' ∧ p.Holds r q' warp (step + 1) ∧
      ∀ register, p.v + 4 ≤ register → (∀ reg < 4, register ≠ p.accumulator warp + reg) → q'.vgpr register = q.vgpr register := by
  obtain ⟨side, outputs, small, inputs, -, -⟩ := p.form_facts
  obtain ⟨q₁, run₁, wordsA, keeps₁⟩ := gather_expected p.s p.v p.form.inputRegs (p.originA warp step) q
    fun word inside lane register from' found => by
      have := p.originA_away apart warp step word lane register from' found
      omega
  have moving₁ := moving.step apart keeps₁ (by simp; omega)
  obtain ⟨q₂, run₂, wordsB, keeps₂⟩ := gather_expected p.s (p.v + 2) p.form.inputRegs (p.originB warp step) q₁
    fun word inside lane register from' found => by
      have := p.originB_away apart warp step word lane register from' found
      omega
  have moving₂ := moving₁.step apart keeps₂ (by simp; omega)
  have full : q₂.full = true := beq_iff_eq.mpr moving₂.full
  obtain ⟨q₃, run₃, results, keeps₃⟩ := matrix_run q₂ full p.target p.form (p.accumulator warp) p.v (p.v + 2)
  rw [outputs] at results keeps₃
  have moving₃ := moving₂.step apart (keeps₃.mono (List.Subset.refl _) (by simp)) (by simp [accumulator]; omega)
  have still : ∀ register, p.v + 4 ≤ register → q₂.vgpr register = q.vgpr register := fun register above => by
    rw [keeps₂.1 _ (by simp; omega), keeps₁.1 _ (by simp; omega)]
  refine ⟨q₃, run₁.append (run₂.append run₃), moving₃, fun A B C spread row column => ?_, fun register above other => ?_⟩
  · have before := holds A B C spread row column
    have rowReg : outputReg row < 4 := Nat.mod_lt _ (by decide)
    rw [results _ rowReg]
    obtain ⟨rowBack, columnBack⟩ := output_place p.form small row (column.castLE (by decide))
    refine (matrix_result_at p.form _ _ _ _ _ _).trans ?_
    rw [rowBack, columnBack, block_inside _ _ _ _ rowReg, still _ (by simp only [accumulator]; omega), before]
    have unfolded : deepDot p.dot p.form.depth (step + 1) (A row) (B · column) (C row column) =
        p.dot ((List.range p.form.depth).map fun k => (A row (p.form.depth * step + k), B (p.form.depth * step + k) column))
          (deepDot p.dot p.form.depth step (A row) (B · column) (C row column)) := by
      unfold deepDot
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [unfolded]
    refine congrArg (p.dot · _) (List.map_congr_left fun k member => ?_)
    have inside := List.mem_range.mp member
    have sameA : ∀ word < p.form.inputRegs, q₂.vgpr (p.v + word) = q₁.vgpr (p.v + word) := fun word below =>
      keeps₂.1 _ (by simp; omega)
    refine Prod.ext ?_ ?_
    · refine p.factor_value q₂ p.v p.shape.placeA (fun line k => A line k)
        (fun l register => (r.vgpr (p.a register))[laneOf warp l]) row step k row.isLt stepSmall inside ?_ ?_ ?_ fun k beyond => spread.zeroA _ k beyond
      · intro word below lane line
        simp only [sameA word below]
        rw [wordsA word below lane]
        simp only [originA, line]
        split_ifs with valid
        · have valid' : p.firstK step word lane < 16 := Nat.lt_of_lt_of_le valid (by cases p.shape <;> decide)
          obtain ⟨-, item, -⟩ := words_a p.shape row ⟨_, valid'⟩ valid
          have away := apart.a _ (packed_place p.shape _ (.inl item))
          have same := moving.operand away
          exact congrArg (fun lanes : Lanes Word => lanes[laneOf warp _]) same
        · rfl
      · exact fun k k16 valid narrow => (words_a p.shape row ⟨k, k16⟩ valid).2.2.2 narrow
      · intro k k16 valid
        obtain ⟨lane, item, back, -⟩ := words_a p.shape row ⟨k, k16⟩ valid
        have value := spread.a _ lane _ item
        rw [back] at value
        exact value
    · refine p.factor_value q₂ (p.v + 2) (fun line k => p.shape.placeB k line) (fun line k => B k line)
        (fun l register => (r.vgpr (p.b register))[laneOf warp l]) column step k (by omega) stepSmall inside ?_ ?_ ?_
          fun k beyond => spread.zeroB k _ beyond
      · intro word below lane line
        rw [wordsB word below lane]
        have used : lane.val % 16 < 8 := by omega
        simp only [originB, line, used, and_true]
        rw [ite_congr (by rw [show (column.val < 8) = True from eq_true column.isLt, and_true]) (fun _ => rfl) (fun _ => rfl)]
        split_ifs with valid
        · have valid' : p.firstK step word lane < 16 := Nat.lt_of_lt_of_le valid (by cases p.shape <;> decide)
          obtain ⟨-, item, -⟩ := words_b p.shape column ⟨_, valid'⟩ valid
          have away := apart.b _ (packed_place p.shape _ (.inr item))
          have same := moving₁.operand away
          exact congrArg (fun lanes : Lanes Word => lanes[laneOf warp _]) same
        · rfl
      · exact fun k k16 valid narrow => (words_b p.shape column ⟨k, k16⟩ valid).2.2.2 narrow
      · intro k k16 valid
        obtain ⟨lane, item, back, -⟩ := words_b p.shape column ⟨k, k16⟩ valid
        have value := spread.b _ lane _ item
        rw [back] at value
        exact value
  · rw [keeps₃.1 register fun member => ?_, still register above]
    obtain ⟨reg, below, equal⟩ := List.mem_map.mp member
    exact other reg (List.mem_range.mp below) equal.symm

/-- The product of one warp. -/
theorem warp_run (r q : Regs) (apart : p.Apart) (moving : p.Moving r q) (warp : Nat) (two : warp < 2) :
    ∃ q', Run (p.warpCode warp) q q' ∧ p.Moving r q' ∧ p.Holds r q' warp p.steps ∧
      ∀ register, p.v + 4 ≤ register → (∀ reg < 4, register ≠ p.accumulator warp + reg) → q'.vgpr register = q.vgpr register := by
  obtain ⟨q₁, run₁, words, keeps₁⟩ := gather_expected p.s (p.accumulator warp) 4 (p.originC warp) q
    fun reg inside lane register from' found => by
      have := p.originC_away apart warp reg inside lane register from' found
      simp only [accumulator]
      omega
  have moving₁ := moving.step apart keeps₁ (by simp [accumulator]; omega)
  have start : p.Holds r q₁ warp 0 := fun A B C spread row column => by
    have rowReg : outputReg row < 4 := Nat.mod_lt _ (by decide)
    rw [words _ rowReg]
    have lane : (outputLane row (column.castLE (by decide))).val = column.val + 16 * (row.val / 4) := rfl
    have place : 4 * ((outputLane row (column.castLE (by decide))).val / 16) + outputReg row = row.val := by
      rw [lane, outputReg]
      omega
    have col : (outputLane row (column.castLE (by decide))).val % 16 = column.val := by rw [lane]; omega
    simp only [originC, place, col, column.isLt, ite_true, Origin.value]
    obtain ⟨small, item, back⟩ := words_c row column
    have value := spread.c _ small _ item
    rw [back] at value
    have same := moving.operand (apart.c _ item)
    simp only [same]
    exact value.symm
  suffices some_ : ∀ n ≤ p.steps, ∃ q', Run ((List.range n).flatMap (p.stepCode warp)) q₁ q' ∧ p.Moving r q' ∧ p.Holds r q' warp n ∧
      ∀ register, p.v + 4 ≤ register → (∀ reg < 4, register ≠ p.accumulator warp + reg) → q'.vgpr register = q₁.vgpr register by
    obtain ⟨q₂, run₂, moving₂, holds₂, others₂⟩ := some_ p.steps le_rfl
    refine ⟨q₂, run₁.append run₂, moving₂, holds₂, fun register above other => ?_⟩
    rw [others₂ register above other, keeps₁.1 register fun member => ?_]
    obtain ⟨reg, below, equal⟩ := List.mem_map.mp member
    exact other reg (List.mem_range.mp below) equal.symm
  intro n
  induction n with
  | zero => exact fun _ => ⟨q₁, .nil q₁, moving₁, start, fun _ _ _ => rfl⟩
  | succ n step =>
    intro inside
    obtain ⟨q₂, run₂, moving₂, holds₂, others₂⟩ := step (by omega)
    obtain ⟨q₃, run₃, moving₃, holds₃, others₃⟩ := p.step_run r q₂ apart moving₂ warp n two inside holds₂
    refine ⟨q₃, ?_, moving₃, holds₃, fun register above other => (others₃ register above other).trans (others₂ register above other)⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact run₂.append run₃

theorem at_c_small : ∀ (l : Fin 32) (item : Fin 4), (WarpMma.atC l item).1 < 16 ∧ (WarpMma.atC l item).2 < 8 := by
  decide

end WarpProduct

open WarpProduct in
theorem warp_product_expected : WarpProductExpected := by
  intro p r apart
  have free := apart.free
  obtain ⟨r₁, run₁, saved₁, keeps₁⟩ := copy_pair r (p.s + 2) execReg
  let r₂ := r₁.setAll (writeS64 execReg (BitVec.allOnes 64))
  have run₂ : Run [.smov64 execReg (.lit (BitVec.allOnes 64))] r₁ r₂ := run_single fun _ => rfl
  have keeps₂ : Keeps r₁ r₂ [] [execReg, execReg + 1] := ⟨fun _ _ => rfl, fun index outside => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2⟩
  have moving₂ : p.Moving r r₂ := by
    refine ⟨(keeps₁.append keeps₂).mono (by simp) (by simp), pair_setAll_writeS64 r₁ _ _, fun lane => ?_⟩
    rw [keeps₂.sameMask (p.s + 2) (by simp; omega) (by simp; omega), saved₁, exec_mask]
  obtain ⟨r₃, run₃, moving₃, holds₃, -⟩ := p.warp_run r r₂ apart moving₂ 0 (by decide)
  obtain ⟨r₄, run₄, moving₄, holds₄, others₄⟩ := p.warp_run r r₃ apart moving₃ 1 (by decide)
  have holds₄' : p.Holds r r₄ 0 p.steps := fun A B C spread row column => by
    have reg : outputReg row < 4 := Nat.mod_lt _ (by decide)
    have same := others₄ (p.accumulator 0 + outputReg row) (by simp only [accumulator]; omega) fun other below => by
      simp only [accumulator]
      omega
    simp only [same]
    exact holds₃ A B C spread row column
  obtain ⟨r₅, run₅, words, keeps₅⟩ := gather_expected p.s (p.v + 12) 4 p.originD r₄ (by
    rintro item inside lane _ _ ⟨⟩
    have reg : outputReg (Fin.ofNat 16 (WarpMma.atC (lane.val % 32) item).1) < 4 := Nat.mod_lt _ (by decide)
    have := lane.isLt
    simp only [accumulator]
    omega)
  have moving₅ := moving₄.step apart keeps₅ (by simp; omega)
  obtain ⟨r₆, run₆, restored, keeps₆⟩ := copy_pair r₅ execReg (p.s + 2)
  have exec₆ : r₆.exec = r.exec := by
    refine Vector.ext fun lane bound => ?_
    change r₆.exec[(⟨lane, bound⟩ : Fin 64)] = r.exec[(⟨lane, bound⟩ : Fin 64)]
    rw [exec_mask, restored, moving₅.saved]
  have kept₆ : Keeps r r₆ ((List.range 16).map (p.v + ·)) [p.s, p.s + 2, p.s + 3, execReg, execReg + 1] :=
    (moving₅.keeps.append keeps₆).mono (by simp) (by simp)
  obtain ⟨r₇, run₇, keeps₇, values⟩ := vector_list (fun item => .vop1 .mov (p.dst item) (.vgpr (p.v + 12 + item))) p.dst
    (fun item q lane => (q.vgpr (p.v + 12 + item))[lane]) (fun _ _ _ => rfl) r₆ 4 fun item small q keeps => by
      funext lane
      have same : q.vgpr (p.v + 12 + item) = r₆.vgpr (p.v + 12 + item) := keeps.1 _ fun member => by
        obtain ⟨other, below, equal⟩ := List.mem_map.mp member
        have equal : p.dst other = p.v + 12 + item := equal
        have := apart.result other (by have := List.mem_range.mp below; omega)
        omega
      simp only [same]
  have value := fun item small lane => values item small (fun later above below equal => by
    have := apart.dst later below item small equal
    omega) lane
  refine ⟨r₇, (run₁.append run₂).append (run₃.append (run₄.append (run₅.append (run₆.append run₇)))),
    fun lane on A B C a zeroA b zeroB c item small => ?_, fun lane off item small => ?_,
    (keeps₇.sameExec (by simp)).trans exec₆, (kept₆.append keeps₇).mono (by simp) (by simp)⟩
  · have spread : p.Spread r (lane.val / 32) A B C := ⟨a, zeroA, b, zeroB, c⟩
    have moved := (value item small lane).resolve_left fun off => by
      rw [exec₆, on] at off
      cases off.2
    have same : r₆.vgpr (p.v + 12 + item) = r₅.vgpr (p.v + 12 + item) := keeps₆.1 _ List.not_mem_nil
    rw [moved.2]
    simp only [same]
    rw [words item small lane]
    obtain ⟨row, column⟩ := at_c_small ⟨lane.val % 32, Nat.mod_lt _ (by decide)⟩ ⟨item, small⟩
    have holds : p.Holds r r₄ (lane.val / 32) p.steps := by
      have two : lane.val / 32 = 0 ∨ lane.val / 32 = 1 := by omega
      rcases two with zero | one
      · rw [zero]; exact holds₄'
      · rw [one]; exact holds₄
    have result := holds A B C spread ⟨_, row⟩ ⟨_, column⟩
    have first : Fin.ofNat 16 (WarpMma.atC (lane.val % 32) item).1 = ⟨_, row⟩ := Fin.ext (Nat.mod_eq_of_lt row)
    have second : Fin.ofNat 16 (WarpMma.atC (lane.val % 32) item).2 = Fin.castLE (by decide) (⟨_, column⟩ : Fin 8) :=
      Fin.ext (Nat.mod_eq_of_lt (Nat.lt_trans column (by decide)))
    simp only [originD, Origin.value, first, second]
    exact result
  · have kept := (value item small lane).resolve_right fun on => by
      rw [exec₆, off] at on
      cases on.1
    have same : r₆.vgpr (p.dst item) = r.vgpr (p.dst item) := kept₆.1 _ fun member => by
      obtain ⟨k, below, equal⟩ := List.mem_map.mp member
      have equal : p.v + k = p.dst item := equal
      have := apart.result item small
      have := List.mem_range.mp below
      omega
    rw [kept.1]
    simp only [same]

end AMDGPU.Lowering.Rows
