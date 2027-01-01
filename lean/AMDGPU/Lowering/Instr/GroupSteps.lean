import AMDGPU.Lowering.Instr.GroupFactors

/-! `wgmma`: the matrix instructions for one warp and 16 columns. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

namespace GroupProduct

variable (p : GroupProduct)

/-! ### Parts of bytes -/

theorem part_register (q : Regs) (full : ∀ lane : Fin 64, q.exec[lane] = true) (part : BytePart) (dst src : Nat) :
    ∃ q', Run (match part with
        | .whole => [.vop1 .mov dst (.vgpr src)]
        | .half => [.vop2 .lshrrev dst (literal 1) (.vgpr src), .vop2 .and dst (literal 0x7f7f7f7f) (.vgpr dst)]
        | .bit => [.vop2 .and dst (literal 0x01010101) (.vgpr src)]) q q' ∧
      Keeps q q' [dst] [] ∧ ∀ lane : Fin 64, (q'.vgpr dst)[lane] = part.ofWord (q.vgpr src)[lane] := by
  cases part with
  | whole =>
    obtain ⟨q', run, writes, keeps⟩ := vector_step (r := q) (instr := .vop1 .mov dst (.vgpr src)) (fun _ => rfl)
    exact ⟨q', run, keeps, fun lane => writes.active lane (full lane)⟩
  | half =>
    obtain ⟨q₁, run₁, writes₁, keeps₁⟩ := vector_step (r := q) (instr := .vop2 .lshrrev dst (literal 1) (.vgpr src)) (fun _ => rfl)
    obtain ⟨q₂, run₂, writes₂, keeps₂⟩ := vector_step (r := q₁) (instr := .vop2 .and dst (literal 0x7f7f7f7f) (.vgpr dst)) (fun _ => rfl)
    refine ⟨q₂, run₁.append run₂, (keeps₁.append keeps₂).mono (by simp) (by simp), fun lane => ?_⟩
    rw [writes₂.active lane (by rw [keeps₁.sameExec (by simp)]; exact full lane)]
    have first := writes₁.active lane (full lane)
    change (0x7f7f7f7f : Word) &&& (q₁.vgpr dst)[lane] = _
    rw [first, BitVec.and_comm]
    rfl
  | bit =>
    obtain ⟨q', run, writes, keeps⟩ := vector_step (r := q) (instr := .vop2 .and dst (literal 0x01010101) (.vgpr src)) (fun _ => rfl)
    refine ⟨q', run, keeps, fun lane => (writes.active lane (full lane)).trans ?_⟩
    change (0x01010101 : Word) &&& (q.vgpr src)[lane] = _
    rw [BitVec.and_comm]
    rfl

theorem part_run (q : Regs) (full : ∀ lane : Fin 64, q.exec[lane] = true) (part : BytePart) (dst src : Nat)
    (apart : src + 2 ≤ dst) :
    ∃ q', Run (p.partCode part dst src) q q' ∧ Keeps q q' [dst, dst + 1] [] ∧
      ∀ index < p.form.inputRegs, ∀ lane : Fin 64, (q'.vgpr (dst + index))[lane] = part.ofWord (q.vgpr (src + index))[lane] := by
  obtain ⟨q₁, run₁, keeps₁, values₁⟩ := part_register q full part (dst + 0) (src + 0)
  have two : p.form.inputRegs = 1 ∨ p.form.inputRegs = 2 := by rcases p.form_cases.2.2.2.2.2.2 with h | h | h <;> omega
  unfold partCode
  rcases two with count | count <;> rw [count]
  · refine ⟨q₁, ?_, keeps₁.mono (by simp) (by simp), fun index below => ?_⟩
    · rw [show List.range 1 = [0] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases part <;> exact run₁
    · obtain rfl : index = 0 := by omega
      exact values₁
  · obtain ⟨q₂, run₂, keeps₂, values₂⟩ := part_register q₁ (fun lane => by rw [keeps₁.sameExec (by simp)]; exact full lane) part (dst + 1) (src + 1)
    refine ⟨q₂, ?_, (keeps₁.append keeps₂).mono (by simp) (by simp), fun index below lane => ?_⟩
    · have both := run₁.append run₂
      rw [show List.range 2 = [0, 1] from rfl, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases part <;> exact both
    · obtain rfl | rfl : index = 0 ∨ index = 1 := by omega
      · have same : q₂.vgpr (dst + 0) = q₁.vgpr (dst + 0) := keeps₂.1 _ (by simp)
        simp only [same]
        exact values₁ lane
      · have same : q₁.vgpr (src + 1) = q.vgpr (src + 1) := keeps₁.1 _ (by simp; omega)
        rw [values₂ lane]
        simp only [same]

theorem part_byte (part : BytePart) (word : Word) (byte : Fin 4) :
    part.ofWord word >>> (8 * byte.val) &&& 0xff = part.ofWord (word >>> (8 * byte.val) &&& 0xff) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  cases part <;> simp only [BytePart.ofWord]
  all_goals
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    fin_cases byte <;> interval_cases bit <;> simp

/-- The parts of the items of a factor are the items of its parts. -/
theorem part_factor (first second : Nat → Lanes Word) (part : BytePart) (fits : p.form.itemBits = 8 ∨ part = .whole)
    (same : ∀ index < p.form.inputRegs, ∀ lane : Fin 64, (second index)[lane] = part.ofWord (first index)[lane]) (line k : Nat) :
    p.form.factor second line k = part.ofWord (p.form.factor first line k) := by
  obtain ⟨-, shallow, -, side, -, depth, sizes⟩ := p.form_cases
  have place : p.form.place k = (k % p.form.perLane, k / p.form.perLane) := by
    simp only [MatrixForm.place, shallow]
    cases p.form.format <;> rfl
  have register : k % p.form.perLane * p.form.itemBits / 32 < p.form.inputRegs := by
    rcases sizes with ⟨bits, lanes, regs⟩ | ⟨bits, lanes, regs⟩ | ⟨bits, lanes, regs⟩ <;> rw [bits, lanes, regs] <;> omega
  unfold MatrixForm.factor
  simp only [place, same _ register]
  rcases fits with bits | rfl
  · rw [bits]
    have shift : k % p.form.perLane * 8 % 32 = 8 * (Fin.ofNat 4 (k % p.form.perLane)).val := by
      rw [Fin.val_ofNat]
      omega
    rw [shift]
    exact part_byte part _ _
  · rfl

theorem real_parts (type : FactorType) (real : type.isInteger = false) : type.parts = [.whole] := by
  cases type <;> first | rfl | cases real

theorem pairs_fit (types : p.a.isInteger = p.b.isInteger) :
    ∀ pair ∈ p.pairs, (p.form.itemBits = 8 ∨ pair.1 = .whole) ∧ (p.form.itemBits = 8 ∨ pair.2 = .whole) := by
  intro pair member
  cases whole : p.a.isInteger with
  | true =>
    have format : p.form.format = .i8 := by simp [form, whole]
    have bits : p.form.itemBits = 8 := by simp [MatrixForm.itemBits, format]
    exact ⟨.inl bits, .inl bits⟩
  | false =>
    rw [whole] at types
    rw [pairs, real_parts _ whole, real_parts _ types.symm] at member
    obtain rfl : pair = (.whole, .whole) := by simpa using member
    exact ⟨.inr rfl, .inr rfl⟩

/-! ### The products of one step -/

/-- One matrix instruction for each pair of parts. `left` and `right` are the converted elements. -/
def stepValue (left right : Nat → Word) (sum : Word) : Word :=
  p.pairs.foldl (fun sum pair => (device p.target).matrix p.form.format
    ((List.range p.form.depth).map fun k => (pair.1.ofWord (left k), pair.2.ofWord (right k))) sum) sum

/-- The result after `steps` steps. -/
def total (steps : Nat) (left right : Nat → Word) (start : Word) : Word :=
  (List.range steps).foldl (fun sum step =>
    p.stepValue (fun k => left (p.form.depth * step + k)) (fun k => right (p.form.depth * step + k)) sum) start

/-- The values of 16 rows and 16 columns in the registers of a warp. -/
def TileIs (q : Regs) (warp : Nat) (value : Fin 16 → Fin 16 → Word) : Prop :=
  ∀ row column : Fin 16, (q.vgpr (p.tile warp + outputReg row))[outputLane row column] = value row column

theorem products_run (apart : p.Apart) (q : Regs) (full : q.pair execReg = BitVec.allOnes 64) (warp : Nat) (two : warp < 2)
    (left right : Fin 16 → Nat → Word) (start : Fin 16 → Fin 16 → Word)
    (first : ∀ (row : Fin 16), ∀ k < p.form.depth, p.form.factor (q.block p.factorA p.form.inputRegs) row k = left row k)
    (second : ∀ (column : Fin 16), ∀ k < p.form.depth, p.form.factor (q.block p.factorB p.form.inputRegs) column k = right column k)
    (holds : p.TileIs q warp start) :
    ∃ q', Run (p.pairs.flatMap (p.productCode warp)) q q' ∧
      Keeps q q' ((List.range 4).map (p.partsA + ·) ++ (List.range 4).map (p.tile warp + ·)) [] ∧
      p.TileIs q' warp fun row column => p.stepValue (left row) (right column) (start row column) := by
  have inputs : p.form.inputRegs ≤ 2 := by rcases p.form_cases.2.2.2.2.2.2 with h | h | h <;> omega
  have small : p.form.large = false := p.form_cases.1
  have outputs : p.form.outputRegs = 4 := p.form_cases.2.2.2.2.1
  have noClamp : p.form.clamp = false := p.form_cases.2.2.1
  have fits := p.pairs_fit apart.types
  unfold stepValue
  generalize p.pairs = pairs at fits ⊢
  induction pairs generalizing q start with
  | nil => exact ⟨q, .nil q, (Keeps.refl q).mono (by simp) (by simp), holds⟩
  | cons pair pairs step =>
    have exec : ∀ q : Regs, q.pair execReg = BitVec.allOnes 64 → ∀ lane : Fin 64, q.exec[lane] = true := fun q full lane => by
      rw [exec_mask, Regs.mask, full, BitVec.getLsbD_allOnes]
      exact decide_eq_true lane.isLt
    have stays : ∀ {q q' : Regs} {vregs : List Nat}, Keeps q q' vregs [] → q.pair execReg = BitVec.allOnes 64 →
        q'.pair execReg = BitVec.allOnes 64 := fun keeps full => by
      simp only [Regs.pair, keeps.2 _ List.not_mem_nil] at full ⊢
      exact full
    obtain ⟨q₁, run₁, keeps₁, partsA⟩ := p.part_run q (exec q full) pair.1 p.partsA p.factorA (by simp only [GroupProduct.partsA, factorA]; omega)
    have full₁ := stays keeps₁ full
    obtain ⟨q₂, run₂, keeps₂, partsB⟩ := p.part_run q₁ (exec q₁ full₁) pair.2 p.partsB p.factorB (by simp only [GroupProduct.partsB, factorB]; omega)
    have full₂ := stays keeps₂ full₁
    obtain ⟨q₃, run₃, results, keeps₃⟩ := matrix_run q₂ (beq_iff_eq.mpr full₂) p.target p.form (p.tile warp) p.partsA p.partsB
    rw [outputs] at results keeps₃
    have total := (keeps₁.append keeps₂).append keeps₃
    have kept : ∀ index, index < p.v + 16 → q₃.vgpr index = q.vgpr index := fun index below => total.1 _ (by
      simp only [GroupProduct.partsA, GroupProduct.partsB, tile, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range]
      omega)
    have factors : ∀ factor, factor = p.factorA ∨ factor = p.factorB → q₃.block factor p.form.inputRegs = q.block factor p.form.inputRegs := by
      intro factor known
      funext index
      unfold Regs.block
      split_ifs with inside
      · exact kept _ (by rcases known with rfl | rfl <;> simp only [factorA, factorB] <;> omega)
      · rfl
    have product : p.TileIs q₃ warp fun row column => (device p.target).matrix p.form.format
        ((List.range p.form.depth).map fun k => (pair.1.ofWord (left row k), pair.2.ofWord (right column k))) (start row column) := by
      intro row column
      have rowReg : outputReg row < 4 := Nat.mod_lt _ (by decide)
      rw [results _ rowReg]
      obtain ⟨rowBack, columnBack⟩ := output_place p.form small row column
      refine (matrix_result_at p.form _ _ _ _ _ _).trans ?_
      have old : (q₂.vgpr (p.tile warp + outputReg row)) = q.vgpr (p.tile warp + outputReg row) := by
        refine (keeps₁.append keeps₂).1 _ ?_
        simp only [GroupProduct.partsA, GroupProduct.partsB, tile, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        omega
      rw [rowBack, columnBack, WarpProduct.block_inside _ _ _ _ rowReg, noClamp]
      simp only [Bool.false_eq_true, ite_false, old]
      rw [holds row column]
      refine congrArg (fun pairs => (device p.target).matrix p.form.format pairs (start row column)) (List.map_congr_left fun k member => ?_)
      have inside := List.mem_range.mp member
      have fit := fits pair List.mem_cons_self
      refine Prod.ext ?_ ?_
      · refine (p.part_factor (q.block p.factorA p.form.inputRegs) _ pair.1 fit.1 (fun index below lane => ?_) row k).trans
          (congrArg _ (first row k inside))
        rw [WarpProduct.block_inside _ _ _ _ below, WarpProduct.block_inside _ _ _ _ below, ← partsA index below lane]
        have same : q₂.vgpr (p.partsA + index) = q₁.vgpr (p.partsA + index) := keeps₂.1 _ (by
          simp only [GroupProduct.partsA, GroupProduct.partsB, List.mem_cons, List.not_mem_nil, or_false]; omega)
        simp only [same]
      · refine (p.part_factor (q.block p.factorB p.form.inputRegs) _ pair.2 fit.2 (fun index below lane => ?_) column k).trans
          (congrArg _ (second column k inside))
        rw [WarpProduct.block_inside _ _ _ _ below, WarpProduct.block_inside _ _ _ _ below, partsB index below lane]
        have same : q₁.vgpr (p.factorB + index) = q.vgpr (p.factorB + index) := keeps₁.1 _ (by
          simp only [GroupProduct.partsA, factorB, List.mem_cons, List.not_mem_nil, or_false]; omega)
        simp only [same]
    obtain ⟨q₄, run₄, keeps₄, holds₄⟩ := step q₃ (stays keeps₃ full₂) _ (fun row k inside => by rw [factors _ (.inl rfl)]; exact first row k inside)
      (fun column k inside => by rw [factors _ (.inr rfl)]; exact second column k inside) product
      (fun other member => fits other (List.mem_cons_of_mem _ member))
    refine ⟨q₄, ?_, (total.append keeps₄).mono (fun index member => ?_) (by simp), ?_⟩
    · rw [List.flatMap_cons]
      exact (run₁.append (run₂.append run₃)).append run₄
    · simp only [GroupProduct.partsA, GroupProduct.partsB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range] at member ⊢
      rcases member with (((rfl | rfl) | rfl | rfl) | tile) | rest
      · exact .inl ⟨0, by decide, rfl⟩
      · exact .inl ⟨1, by decide, rfl⟩
      · exact .inl ⟨2, by decide, rfl⟩
      · exact .inl ⟨3, by decide, by omega⟩
      · exact .inr tile
      · exact rest
    · exact holds₄

/-! ### One step with its factors -/

/-- The converted code of an element, or zero behind the last column. -/
def coded (type : FactorType) (negate : Bool) (codes : Nat → Word) (k : Nat) : Word :=
  p.convert type negate (if k < p.depth then codes k else 0)

/-- The lane and the item of an element in a factor. -/
theorem lane_place (row : Fin 16) (step k : Nat) (below : k < p.form.depth) :
    let lane := Fin.ofNat 64 (row.val + 16 * (k / p.form.perLane))
    lane.val % 16 = row.val ∧ p.column step (k % p.form.perLane) lane = p.form.depth * step + k := by
  have depth := p.form_cases.2.2.2.2.2.1
  have positive : 0 < p.form.perLane := by rcases p.form_cases.2.2.2.2.2.2 with h | h | h <;> omega
  have part : k / p.form.perLane < 4 := (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
  have value : (Fin.ofNat 64 (row.val + 16 * (k / p.form.perLane))).val = row.val + 16 * (k / p.form.perLane) := by
    rw [Fin.val_ofNat]
    omega
  simp only [column, value]
  have split_ := Nat.div_add_mod k p.form.perLane
  refine ⟨by omega, ?_⟩
  rw [show (row.val + 16 * (k / p.form.perLane)) / 16 = k / p.form.perLane by omega]
  omega

/-- The registers that a step changes. -/
def StepRegs (warp index : Nat) : Prop :=
  p.v + 1 ≤ index ∧ index < p.v + 14 ∨ p.tile warp ≤ index ∧ index < p.tile warp + 4 ∨ p.v + 36 ≤ index ∧ index < p.v + 40

/-- After `n` steps the registers of a warp have the sums of the first products. -/
structure TileState (r : Regs) (words : Nat → Word) (scale : Word) (done columns warp : Nat) (start : Machine Group waves)
    (addend : Fin 16 → Fin 16 → Word) (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (n : Nat)
    (m : Machine Group waves) : Prop where
  ready : p.Ready r words scale done (m.wave g i).regs
  others : ∀ index, ¬p.StepRegs warp index → (m.wave g i).regs.vgpr index = (start.wave g i).regs.vgpr index
  same : OwnSame own g start m
  values : ∃ A B : Fin 16 → Nat → Word,
    (∀ row : Fin 16, ∀ k < p.form.depth * n, k < p.depth → p.ElementA program g start m r words (16 * warp + row) k (A row k)) ∧
    (∀ column : Fin 16, ∀ k < p.form.depth * n, k < p.depth → p.ElementB program g start m words (16 * columns + column) k (B column k)) ∧
    p.TileIs (m.wave g i).regs warp fun row column =>
      p.total n (p.coded p.a p.negateA (A row)) (p.coded p.b p.negateB (B column)) (addend row column)

theorem total_congr (n : Nat) {left left' right right' : Nat → Word} (start : Word) (first : ∀ k < p.form.depth * n, left k = left' k)
    (second : ∀ k < p.form.depth * n, right k = right' k) : p.total n left right start = p.total n left' right' start := by
  induction n with
  | zero => rfl
  | succ n step =>
    have grown : p.form.depth * (n + 1) = p.form.depth * n + p.form.depth := Nat.mul_succ _ _
    unfold total at step ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_append, step (fun k below => first k (by omega)) (fun k below => second k (by omega))]
    simp only [List.foldl_cons, List.foldl_nil, stepValue]
    refine congrArg (fun f => List.foldl f _ p.pairs) (funext fun sum => funext fun pair => ?_)
    refine congrArg (fun list => (device p.target).matrix p.form.format list sum) (List.map_congr_left fun k member => ?_)
    have inside := List.mem_range.mp member
    rw [first _ (by omega), second _ (by omega)]

theorem step_performs (apart : p.Apart) {r : Regs} {words : Nat → Word} {scale : Word} {done columns warp : Nat}
    {start : Machine Group waves} {addend : Fin 16 → Fin 16 → Word} (two : warp < 2) (few : columns < 32) (n : Nat) (inside : n < p.steps)
    (m : Machine Group waves) (reached : start.Reachable program m)
    (state : p.TileState r words scale done columns warp start addend program g i own n m) :
    Performs program g i own (p.stepCode columns warp n) m
      (p.TileState r words scale done columns warp start addend program g i own (n + 1)) := by
  have sizes := apart.sizes
  have inputs : p.form.inputRegs ≤ 2 := by rcases p.form_cases.2.2.2.2.2.2 with h | h | h <;> omega
  have depth := p.form_cases.2.2.2.2.2.1
  have positive : 0 < p.form.perLane ∧ p.form.perLane ≤ 8 := by rcases p.form_cases.2.2.2.2.2.2 with h | h | h <;> omega
  have grown : p.form.depth * (n + 1) = p.form.depth * n + p.form.depth := Nat.mul_succ _ _
  have bound : p.form.depth * n ≤ 2 ^ 8 := by
    unfold steps at inside
    have := (Nat.le_div_iff_mul_le (by omega : 0 < p.form.depth)).mp inside
    rw [Nat.mul_comm, Nat.succ_eq_add_one] at this
    omega
  obtain ⟨ready, others, same, A, B, elementsA, elementsB, tile⟩ := state
  refine (p.items_run apart m ready p.factorA (.inl rfl) p.a (.inl rfl) p.negateA n (by omega)
    (fun item => match p.placeA with
        | .memory _ _ kMajor => p.addressCode kMajor p.a.bytes (32 * p.upper.toNat + 16 * warp) (p.form.depth * n + item) p.descriptors ++
            p.loadCode p.a.bytes
        | .registers _ => p.fetchCode warp n item)
    (fun m m' lane k code => p.ElementA program g m m' r words (16 * warp + lane.val % 16) k code)
    (fun _ _ _ _ _ element => element.small) (fun _ _ _ _ _ _ reached element => element.later reached)
    (fun _ _ _ _ _ _ reached element => element.earlier reached)
    (fun item below m ready => p.fetch_a apart m ready warp n item two (by omega))).append fun m₁ reach₁ ⟨others₁, ready₁, same₁, codesA, lanesA, packedA⟩ => ?_
  refine (p.items_run apart m₁ ready₁ p.factorB (.inr rfl) p.b (.inr rfl) p.negateB n (by omega)
    (fun item => p.addressCode p.kMajorB p.b.bytes (16 * columns) (p.form.depth * n + item) (p.descriptors + 2) ++ p.loadCode p.b.bytes)
    (fun m m' lane k code => p.ElementB program g m m' words (16 * columns + lane.val % 16) k code)
    (fun _ _ _ _ _ element => element.1) (fun _ _ _ _ _ _ reached element => SeenElement.later element reached)
    (fun _ _ _ _ _ _ reached element => SeenElement.earlier element reached)
    (fun item below m ready => p.fetch_b apart m ready columns n item few (by omega))).append fun m₂ reach₂ ⟨others₂, ready₂, same₂, codesB, lanesB, packedB⟩ => ?_
  have packedA₂ : p.Packed (m₂.wave g i).regs p.factorA p.form.perLane fun lane item =>
      p.convert p.a p.negateA (if p.column n item lane < p.depth then codesA lane item else 0) := by
    intro lane word below bit within
    have short : word < 2 := by
      rcases p.form_cases.2.2.2.2.2.2 with ⟨bits, lanes, -⟩ | ⟨bits, lanes, -⟩ | ⟨bits, lanes, -⟩ <;> rw [bits, lanes] at below <;> omega
    have kept : (m₂.wave g i).regs.vgpr (p.factorA + word) = (m₁.wave g i).regs.vgpr (p.factorA + word) := others₂ _ (by
      simp only [FactorRegs, factorA, factorB]; omega)
    simp only [kept]
    exact packedA lane word below bit within
  have smallA : ∀ (lane : Fin 64) (item : Nat), item < p.form.perLane →
      (if p.column n item lane < p.depth then codesA lane item else 0).toNat < 2 ^ (8 * p.a.bytes) := fun lane item below => by
    split_ifs with used
    · exact (lanesA lane item below used).small
    · exact Nat.two_pow_pos _
  have smallB : ∀ (lane : Fin 64) (item : Nat), item < p.form.perLane →
      (if p.column n item lane < p.depth then codesB lane item else 0).toNat < 2 ^ (8 * p.b.bytes) := fun lane item below => by
    split_ifs with used
    · exact (lanesB lane item below used).1
    · exact Nat.two_pow_pos _
  let pick (codes : Fin 64 → Nat → Word) (line : Fin 16) (k : Nat) : Word :=
    codes (Fin.ofNat 64 (line.val + 16 * ((k - p.form.depth * n) / p.form.perLane))) ((k - p.form.depth * n) % p.form.perLane)
  let A' (row : Fin 16) (k : Nat) : Word := if k < p.form.depth * n then A row k else pick codesA row k
  let B' (column : Fin 16) (k : Nat) : Word := if k < p.form.depth * n then B column k else pick codesB column k
  have factorsA : ∀ (row : Fin 16), ∀ k < p.form.depth, p.form.factor ((m₂.wave g i).regs.block p.factorA p.form.inputRegs) row k =
      p.coded p.a p.negateA (A' row) (p.form.depth * n + k) := fun row k below => by
    obtain ⟨-, place⟩ := p.lane_place row n k below
    rw [p.packed_factor packedA₂ (fun lane item below => p.convert_small p.a p.negateA _ apart.types (.inl rfl) (smallA lane item below)) row k below]
    simp only [coded, A', pick, place, Nat.add_sub_cancel_left, show ¬p.form.depth * n + k < p.form.depth * n by omega, ite_false]
  have factorsB : ∀ (column : Fin 16), ∀ k < p.form.depth, p.form.factor ((m₂.wave g i).regs.block p.factorB p.form.inputRegs) column k =
      p.coded p.b p.negateB (B' column) (p.form.depth * n + k) := fun column k below => by
    obtain ⟨-, place⟩ := p.lane_place column n k below
    rw [p.packed_factor packedB (fun lane item below => p.convert_small p.b p.negateB _ apart.types (.inr rfl) (smallB lane item below)) column k below]
    simp only [coded, B', pick, place, Nat.add_sub_cancel_left, show ¬p.form.depth * n + k < p.form.depth * n by omega, ite_false]
  have tile₂ : p.TileIs (m₂.wave g i).regs warp fun row column =>
      p.total n (p.coded p.a p.negateA (A row)) (p.coded p.b p.negateB (B column)) (addend row column) := fun row column => by
    have rowReg : outputReg row < 4 := Nat.mod_lt _ (by decide)
    have kept : (m₂.wave g i).regs.vgpr (p.tile warp + outputReg row) = (m.wave g i).regs.vgpr (p.tile warp + outputReg row) :=
      (others₂ _ (by simp only [FactorRegs, GroupProduct.tile, factorB]; omega)).trans
        (others₁ _ (by simp only [FactorRegs, GroupProduct.tile, factorA]; omega))
    simp only [kept]
    exact tile row column
  obtain ⟨q, run, keeps, holds⟩ := p.products_run apart (m₂.wave g i).regs ready₂.full warp two
    (fun row k => p.coded p.a p.negateA (A' row) (p.form.depth * n + k)) (fun column k => p.coded p.b p.negateB (B' column) (p.form.depth * n + k))
    _ factorsA factorsB tile₂
  refine (Performs.run run).weaken fun m₃ reach₃ after₃ => ?_
  have changed : ∀ index ∈ (List.range 4).map (p.partsA + ·) ++ (List.range 4).map (p.tile warp + ·),
      p.v + 36 ≤ index ∧ index < p.v + 40 ∨ p.tile warp ≤ index ∧ index < p.tile warp + 4 := fun index member => by
    simp only [GroupProduct.partsA, List.mem_append, List.mem_map, List.mem_range] at member
    rcases member with ⟨k, below, rfl⟩ | ⟨k, below, rfl⟩ <;> omega
  constructor
  · rw [after₃.regs]
    refine ready₂.step apart (keeps.mono (List.Subset.refl _) (by simp)) fun index member => ?_
    have := changed index member
    simp only [GroupProduct.tile] at this
    unfold scratch
    omega
  · intro index outside
    rw [after₃.regs, keeps.1 index fun member => outside (by have := changed index member; unfold StepRegs; omega),
      others₂ index fun member => outside (by unfold FactorRegs factorB at member; unfold StepRegs; omega),
      others₁ index fun member => outside (by unfold FactorRegs factorA at member; unfold StepRegs; omega)]
    exact others index outside
  · exact ((same.trans same₁).trans same₂).trans after₃.same
  · refine ⟨A', B', fun row k below used => ?_, fun column k below used => ?_, fun row column => ?_⟩
    · by_cases old : k < p.form.depth * n
      · simp only [A', old, ite_true]
        exact (elementsA row k old used).later (reach₁.trans (reach₂.trans reach₃))
      · simp only [A', old, ite_false, pick]
        obtain ⟨line, place⟩ := p.lane_place row n (k - p.form.depth * n) (by omega)
        have element := lanesA (Fin.ofNat 64 (row.val + 16 * ((k - p.form.depth * n) / p.form.perLane))) _ (Nat.mod_lt _ positive.1)
          (by rw [place]; omega)
        rw [place, line, Nat.add_sub_cancel' (Nat.le_of_not_lt old)] at element
        exact (element.later (reach₂.trans reach₃)).earlier reached
    · by_cases old : k < p.form.depth * n
      · simp only [B', old, ite_true]
        exact SeenElement.later (elementsB column k old used) (reach₁.trans (reach₂.trans reach₃))
      · simp only [B', old, ite_false, pick]
        obtain ⟨line, place⟩ := p.lane_place column n (k - p.form.depth * n) (by omega)
        have element := lanesB (Fin.ofNat 64 (column.val + 16 * ((k - p.form.depth * n) / p.form.perLane))) _ (Nat.mod_lt _ positive.1)
          (by rw [place]; omega)
        rw [place, line, Nat.add_sub_cancel' (Nat.le_of_not_lt old)] at element
        exact SeenElement.earlier (SeenElement.later element reach₃) (reached.trans reach₁)
    · rw [after₃.regs, holds row column]
      have before := p.total_congr n (addend row column)
        (left := p.coded p.a p.negateA (A row)) (left' := p.coded p.a p.negateA (A' row))
        (right := p.coded p.b p.negateB (B column)) (right' := p.coded p.b p.negateB (B' column))
        (fun k below => by simp only [coded, A', below, ite_true]) (fun k below => by simp only [coded, B', below, ite_true])
      beta_reduce
      rw [before]
      unfold total
      rw [List.range_succ, List.foldl_append]
      rfl

end GroupProduct

end AMDGPU.Lowering.Rows
