import AMDGPU.Lowering.Instr.GroupItems

/-! `wgmma`: the factors of one matrix instruction in the layout that it takes. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

namespace GroupProduct

variable (p : GroupProduct)

/-- `code` is element `(row, k)` of the first factor, for the 32 rows of a wave. `words` are the descriptors, and `r` has the
registers at the start of the code. -/
def ElementA (program : Program) (g : Group) (start m : Machine Group waves) (r : Regs) (words : Nat → Word) (row k : Nat)
    (code : Word) : Prop :=
  match p.placeA with
  | .memory _ _ kMajor => SeenElement program g start m p.a.bytes
      (Descriptor.address ⟨words 0, words 1⟩ kMajor p.a.bytes (32 * p.upper.toNat + row) k) code
  | .registers regs =>
    let source := groupSource (4 / p.a.bytes) p.depth row k
    code = (r.vgpr (regs source.2.1))[Fin.ofNat 64 source.1] >>> (8 * p.a.bytes * source.2.2) &&&
      BitVec.ofNat 32 (2 ^ (8 * p.a.bytes) - 1)

/-- The same for element `(k, column)` of the second factor. -/
def ElementB (program : Program) (g : Group) (start m : Machine Group waves) (words : Nat → Word) (column k : Nat)
    (code : Word) : Prop :=
  SeenElement program g start m p.b.bytes (Descriptor.address ⟨words 2, words 3⟩ p.kMajorB p.b.bytes column k) code

variable {p}

theorem ElementA.later {start m m' : Machine Group waves} {r : Regs} {words : Nat → Word} {row k : Nat} {code : Word}
    (element : p.ElementA program g start m r words row k code) (reached : m.Reachable program m') :
    p.ElementA program g start m' r words row k code := by
  unfold ElementA at element ⊢
  cases place : p.placeA with
  | memory low high kMajor => rw [place] at element; exact SeenElement.later element reached
  | registers regs => rw [place] at element; exact element

theorem ElementA.earlier {start start' m : Machine Group waves} {r : Regs} {words : Nat → Word} {row k : Nat} {code : Word}
    (element : p.ElementA program g start' m r words row k code) (reached : start.Reachable program start') :
    p.ElementA program g start m r words row k code := by
  unfold ElementA at element ⊢
  cases place : p.placeA with
  | memory low high kMajor => rw [place] at element; exact SeenElement.earlier element reached
  | registers regs => rw [place] at element; exact element

theorem _root_.AMDGPU.Lowering.Rows.FactorType.bytes_cases (type : FactorType) : type.bytes = 1 ∨ type.bytes = 2 ∨ type.bytes = 4 := by
  cases type <;> simp [FactorType.bytes]

theorem ElementA.small {start m : Machine Group waves} {r : Regs} {words : Nat → Word} {row k : Nat} {code : Word}
    (element : p.ElementA program g start m r words row k code) : code.toNat < 2 ^ (8 * p.a.bytes) := by
  unfold ElementA at element
  cases place : p.placeA with
  | memory low high kMajor => rw [place] at element; exact element.1
  | registers regs =>
    rw [place] at element
    rw [element, BitVec.toNat_and, BitVec.toNat_ofNat]
    refine Nat.lt_of_le_of_lt (Nat.and_le_right.trans (Nat.mod_le _ _)) ?_
    exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)

variable (p)

/-! ### A first factor in registers -/

theorem fetch_run (apart : p.Apart) {r q : Regs} {words : Nat → Word} {scale : Word} {done : Nat} (ready : p.Ready r words scale done q)
    (regs : Nat → Nat) (place : p.placeA = .registers regs) (warp step item : Nat) (two : warp < 2) :
    ∃ q', Run (p.fetchCode warp step item) q q' ∧ Keeps q q' p.elementRegs [p.s, p.flag, p.flag + 1] ∧
      ∀ lane : Fin 64, p.column step item lane < p.depth → (q'.vgpr p.raw)[lane] =
        let source := groupSource (4 / p.a.bytes) p.depth (16 * warp + lane.val % 16) (p.column step item lane)
        (r.vgpr (regs source.2.1))[Fin.ofNat 64 source.1] >>> (8 * p.a.bytes * source.2.2) &&&
          BitVec.ofNat 32 (2 ^ (8 * p.a.bytes) - 1) := by
  have free := apart.free
  have whole : p.depth * p.a.bytes = 32 := by
    have := apart.registers
    rw [place] at this
    exact this
  obtain ⟨q₁, run₁, first, keeps₁⟩ := gather_expected p.s p.raw 1 (fun _ lane => (p.sourceOf warp step item lane).1) q (by
    intro index _ lane register from' found
    simp only [sourceOf] at found
    split_ifs at found
    cases found
    simp only [GroupProduct.copies, raw]
    omega)
  obtain ⟨q₂, run₂, second, keeps₂⟩ := gather_expected p.s p.place 1
    (fun _ lane => .word (BitVec.ofNat 32 (p.sourceOf warp step item lane).2)) q₁ (by rintro _ _ _ _ _ ⟨⟩)
  have exec : q₂.exec = q.exec := (keeps₁.append keeps₂).sameExec (by simp; omega)
  obtain ⟨q₃, run₃, shifted, keeps₃⟩ := vector_step (r := q₂) (instr := .vop2 .lshrrev p.raw (.vgpr p.place) (.vgpr p.raw)) (fun _ => rfl)
  obtain ⟨q₄, run₄, masked, keeps₄⟩ := vector_step (r := q₃)
    (instr := .vop2 .and p.raw (literal (2 ^ (8 * p.a.bytes) - 1)) (.vgpr p.raw)) (fun _ => rfl)
  refine ⟨q₄, run₁.append (run₂.append (run₃.append run₄)), (((keeps₁.append keeps₂).append keeps₃).append keeps₄).mono
    (fun index member => ?_) (by simp), fun lane inside => ?_⟩
  · rw [mem_elementRegs]
    simp [raw, GroupProduct.place] at member
    omega
  · have on : q₂.exec[lane] = true := by rw [exec]; exact ready.exec lane
    rw [masked.active lane (by rw [keeps₃.sameExec (by simp)]; exact on)]
    have moved := shifted.active lane on
    change (q₃.vgpr p.raw)[lane] = (q₂.vgpr p.raw)[lane] >>> (((q₂.vgpr p.place)[lane]).toNat % 32) at moved
    change BitVec.ofNat 32 (2 ^ (8 * p.a.bytes) - 1) &&& (q₃.vgpr p.raw)[lane] = _
    have distance := second 0 (by decide) lane
    have value := first 0 (by decide) lane
    simp only [Nat.add_zero, Origin.value] at distance value
    have kept : q₂.vgpr p.raw = q₁.vgpr p.raw := keeps₂.1 _ (by simp [raw, GroupProduct.place])
    rw [moved, distance]
    simp only [kept]
    rw [value, BitVec.and_comm]
    simp only [sourceOf, inside, ite_true, Origin.value]
    have line : (16 * warp + lane.val % 16) / 16 = warp ∧ (16 * warp + lane.val % 16) % 16 = lane.val % 16 ∧
        (16 * warp + lane.val % 16) % 8 = lane.val % 16 % 8 ∧ lane.val % 16 / 16 = 0 ∧ lane.val % 16 % 16 = lane.val % 16 := by omega
    simp only [groupSource, line.1, line.2.1, line.2.2.1, line.2.2.2.1, line.2.2.2.2, Nat.mul_zero, Nat.zero_add]
    have column : p.column step item lane / (p.depth / 2) < 2 := by
      rcases p.a.bytes_cases with bytes | bytes | bytes <;> rw [bytes] at whole <;>
        (obtain depth : p.depth = 32 ∨ p.depth = 16 ∨ p.depth = 8 := by omega) <;>
        rcases depth with depth | depth | depth <;> rw [depth] at inside ⊢ <;> omega
    have part : 8 * p.a.bytes * (p.column step item lane % (p.depth / 2) % (4 / p.a.bytes)) < 32 := by
      rcases p.a.bytes_cases with bytes | bytes | bytes <;> rw [bytes] <;> omega
    have amount : (BitVec.ofNat 32 (8 * p.a.bytes * (p.column step item lane % (p.depth / 2) % (4 / p.a.bytes)))).toNat % 32 =
        8 * p.a.bytes * (p.column step item lane % (p.depth / 2) % (4 / p.a.bytes)) := by
      rw [BitVec.toNat_ofNat]
      omega
    have copied := ready.copies regs place (2 * (p.column step item lane / (p.depth / 2)) + lane.val % 16 / 8) (by
      change 2 * (p.column step item lane / (p.depth / 2)) + lane.val % 16 / 8 < 4
      omega)
    rw [amount]
    simp only [copied, Nat.add_assoc]

/-! ### Any first factor -/

theorem fetch_a (apart : p.Apart) {r : Regs} {words : Nat → Word} {scale : Word} {done : Nat} (m : Machine Group waves)
    (ready : p.Ready r words scale done (m.wave g i).regs) (warp step item : Nat) (two : warp < 2)
    (column : p.form.depth * step + item + 32 ≤ 2 ^ 10) :
    Performs program g i own (match p.placeA with
        | .memory _ _ kMajor => p.addressCode kMajor p.a.bytes (32 * p.upper.toNat + 16 * warp) (p.form.depth * step + item) p.descriptors ++
            p.loadCode p.a.bytes
        | .registers _ => p.fetchCode warp step item) m fun m' =>
      Keeps (m.wave g i).regs (m'.wave g i).regs p.elementRegs [p.s, p.flag, p.flag + 1] ∧ OwnSame own g m m' ∧
      ∀ lane : Fin 64, p.column step item lane < p.depth →
        p.ElementA program g m m' r words (16 * warp + lane.val % 16) (p.column step item lane) ((m'.wave g i).regs.vgpr p.raw)[lane] := by
  have upper : p.upper.toNat ≤ 1 := by cases p.upper <;> decide
  unfold ElementA
  cases place : p.placeA with
  | memory low high kMajor =>
    refine (p.memory_element apart m ready.exec ready.lanes p.descriptors (by simp only [descriptors]; omega) (words 0) (words 1)
      (fun lane => ⟨ready.words 0 (by decide) lane, ready.words 1 (by decide) lane⟩) kMajor p.a.bytes _ _ p.a.bytes_cases
      (by omega) column).weaken fun m' _ holds => ⟨holds.1, holds.2.1, fun lane _ => ?_⟩
    have seen := holds.2.2 lane
    rw [Nat.add_assoc] at seen
    exact seen
  | registers regs =>
    obtain ⟨q, run, keeps, values⟩ := p.fetch_run apart ready regs place warp step item two
    refine (Performs.run run).weaken fun m' _ after => ?_
    rw [after.regs]
    exact ⟨keeps, after.same, values⟩

theorem fetch_b (apart : p.Apart) {r : Regs} {words : Nat → Word} {scale : Word} {done : Nat} (m : Machine Group waves)
    (ready : p.Ready r words scale done (m.wave g i).regs) (columns step item : Nat) (small : columns < 32)
    (column : p.form.depth * step + item + 32 ≤ 2 ^ 10) :
    Performs program g i own (p.addressCode p.kMajorB p.b.bytes (16 * columns) (p.form.depth * step + item) (p.descriptors + 2) ++
        p.loadCode p.b.bytes) m fun m' =>
      Keeps (m.wave g i).regs (m'.wave g i).regs p.elementRegs [p.s, p.flag, p.flag + 1] ∧ OwnSame own g m m' ∧
      ∀ lane : Fin 64, p.column step item lane < p.depth →
        p.ElementB program g m m' words (16 * columns + lane.val % 16) (p.column step item lane) ((m'.wave g i).regs.vgpr p.raw)[lane] :=
  (p.memory_element apart m ready.exec ready.lanes (p.descriptors + 2) (by simp only [descriptors]; omega) (words 2) (words 3)
    (fun lane => ⟨ready.words 2 (by decide) lane, ready.words 3 (by decide) lane⟩) p.kMajorB p.b.bytes _ _ p.b.bytes_cases
    (by omega) column).weaken fun _ _ holds => ⟨holds.1, holds.2.1, fun lane _ => holds.2.2 lane⟩

/-! ### All elements of a factor -/

/-- The registers that the code for a factor changes. -/
def FactorRegs (factor index : Nat) : Prop := p.v + 1 ≤ index ∧ index < p.v + 9 ∨ factor ≤ index ∧ index < factor + 2

/-- The code for a factor puts the converted elements of all lanes into its registers. `Element` says which codes an element may
have. -/
theorem items_run (apart : p.Apart) {r : Regs} {words : Nat → Word} {scale : Word} {done : Nat} (start : Machine Group waves)
    (ready : p.Ready r words scale done (start.wave g i).regs) (factor : Nat) (known : factor = p.factorA ∨ factor = p.factorB)
    (type : FactorType) (one : type = p.a ∨ type = p.b) (negate : Bool) (step : Nat) (column : p.form.depth * step + 64 ≤ 2 ^ 10)
    (fetch : Nat → List Instr) (Element : Machine Group waves → Machine Group waves → Fin 64 → Nat → Word → Prop)
    (small : ∀ m m' lane item code, Element m m' lane item code → code.toNat < 2 ^ (8 * type.bytes))
    (later : ∀ m m' m'' lane item code, m'.Reachable program m'' → Element m m' lane item code → Element m m'' lane item code)
    (earlier : ∀ m m' m'' lane item code, m.Reachable program m' → Element m' m'' lane item code → Element m m'' lane item code)
    (turn : ∀ item < p.form.perLane, ∀ m, p.Ready r words scale done (m.wave g i).regs →
      Performs program g i own (fetch item) m fun m' =>
        Keeps (m.wave g i).regs (m'.wave g i).regs p.elementRegs [p.s, p.flag, p.flag + 1] ∧ OwnSame own g m m' ∧
        ∀ lane : Fin 64, p.column step item lane < p.depth → Element m m' lane (p.column step item lane) ((m'.wave g i).regs.vgpr p.raw)[lane]) :
    Performs program g i own ((List.range p.form.perLane).flatMap fun item =>
        fetch item ++ (p.convertCode type negate (p.form.depth * step + item) ++ p.packCode factor item)) start fun m =>
      (∀ index, ¬p.FactorRegs factor index → (m.wave g i).regs.vgpr index = (start.wave g i).regs.vgpr index) ∧
      p.Ready r words scale done (m.wave g i).regs ∧ OwnSame own g start m ∧
      ∃ codes : Fin 64 → Nat → Word,
        (∀ lane, ∀ item < p.form.perLane, p.column step item lane < p.depth → Element start m lane (p.column step item lane) (codes lane item)) ∧
        p.Packed (m.wave g i).regs factor p.form.perLane fun lane item =>
          p.convert type negate (if p.column step item lane < p.depth then codes lane item else 0) := by
  have factors : p.v + 10 ≤ factor ∧ factor ≤ p.v + 12 := by rcases known with rfl | rfl <;> simp only [factorA, factorB] <;> omega
  have registers : ∀ item < p.form.perLane, item * p.form.itemBits / 32 < 2 := fun item below => by
    rcases p.form_cases.2.2.2.2.2.2 with ⟨bits, lanes, -⟩ | ⟨bits, lanes, -⟩ | ⟨bits, lanes, -⟩ <;> rw [bits] <;> omega
  have perLane : p.form.perLane ≤ 8 := by rcases p.form_cases.2.2.2.2.2.2 with h | h | h <;> omega
  have inner : ∀ index, p.FactorRegs factor index → p.scratch index := fun index inside => by
    unfold FactorRegs at inside
    unfold scratch
    omega
  refine (Performs.range p.form.perLane _ (fun n m =>
    (∀ index, ¬p.FactorRegs factor index → (m.wave g i).regs.vgpr index = (start.wave g i).regs.vgpr index) ∧
    p.Ready r words scale done (m.wave g i).regs ∧ OwnSame own g start m ∧
    ∃ codes : Fin 64 → Nat → Word,
      (∀ lane, ∀ item < n, p.column step item lane < p.depth → Element start m lane (p.column step item lane) (codes lane item)) ∧
      p.Packed (m.wave g i).regs factor n fun lane item =>
        p.convert type negate (if p.column step item lane < p.depth then codes lane item else 0)) start
    ⟨fun _ _ => rfl, ready, .refl _, fun _ _ => 0, fun _ _ impossible => absurd impossible (Nat.not_lt_zero _),
      fun _ _ impossible => by omega⟩ ?_)
  rintro n inside m reached ⟨others, ready, same, codes, elements, packed⟩
  refine (turn n inside m ready).append fun m₁ reach₁ ⟨keeps₁, same₁, loaded⟩ => ?_
  have ready₁ : p.Ready r words scale done (m₁.wave g i).regs := ready.step apart keeps₁ fun index member => by
    have := (p.mem_elementRegs index).mp member
    unfold scratch
    omega
  have near := registers n inside
  obtain ⟨q, run, keeps₂, written⟩ := p.convert_run apart (m₁.wave g i).regs ready₁.exec ready₁.lanes type negate
    (p.form.depth * step + n) factor n (by omega) (by omega)
  refine (Performs.run run).weaken fun m₂ reach₂ after₂ => ?_
  rw [after₂.regs]
  have total := keeps₁.append keeps₂
  have changed : ∀ index ∈ p.elementRegs ++ (p.elementRegs ++ [factor + n * p.form.itemBits / 32]), p.FactorRegs factor index := by
    intro index member
    simp only [List.mem_append, mem_elementRegs, List.mem_singleton] at member
    unfold FactorRegs
    omega
  refine ⟨fun index outside => (total.1 index fun member => outside (changed index member)).trans (others index outside),
    ready₁.step apart keeps₂ fun index member => inner index (changed index (List.mem_append_right _ member)),
    (same.trans same₁).trans after₂.same,
    fun lane item => if item = n then ((m₁.wave g i).regs.vgpr p.raw)[lane] else codes lane item, fun lane item below used => ?_, ?_⟩
  · by_cases new : item = n
    · subst new
      simp only [ite_true]
      exact later _ _ _ _ _ _ reach₂ (earlier _ _ _ _ _ _ reached (loaded lane used))
    · simp only [new, ite_false]
      exact later _ _ _ _ _ _ (reach₁.trans reach₂) (elements lane item (by omega) used)
  · have stays : ∀ word < 2, (m₁.wave g i).regs.vgpr (factor + word) = (m.wave g i).regs.vgpr (factor + word) := fun word _ =>
      keeps₁.1 _ fun member => by
        have := (p.mem_elementRegs _).mp member
        omega
    have next := p.packed_next (q' := q) packed
      (fun lane => p.convert type negate (if p.column step n lane < p.depth then ((m₁.wave g i).regs.vgpr p.raw)[lane] else 0))
      (fun lane => p.convert_small type negate _ apart.types one (by
        split_ifs with used
        · exact small _ _ _ _ _ (loaded lane used)
        · exact Nat.two_pow_pos _))
      (fun lane => by
        rw [written lane]
        simp only [stays _ near]
        rfl)
      (fun word below other => by
        have short : word < 2 := by
          have := registers n inside
          omega
        rw [keeps₂.1 _ ?_, stays word short]
        intro member
        simp only [List.mem_append, mem_elementRegs, List.mem_singleton] at member
        omega)
    intro lane word below bit within
    rw [next lane word below bit within]
    split_ifs with early
    · congr 1
      by_cases new : (32 * word + bit) / p.form.itemBits = n
      · simp only [new, ite_true]
      · simp only [new, ite_false]
    · rfl

/-- The matrix instruction finds the elements that the lanes packed. -/
theorem packed_factor {q : Regs} {factor : Nat} {value : Fin 64 → Nat → Word} (packed : p.Packed q factor p.form.perLane value)
    (small : ∀ lane, ∀ item < p.form.perLane, (value lane item).toNat < 2 ^ p.form.itemBits) (line k : Nat) (below : k < p.form.depth) :
    p.form.factor (q.block factor p.form.inputRegs) line k = value (Fin.ofNat 64 (line + 16 * (k / p.form.perLane))) (k % p.form.perLane) := by
  obtain ⟨-, shallow, -, side, -, depth, sizes⟩ := p.form_cases
  have place : p.form.place k = (k % p.form.perLane, k / p.form.perLane) := by
    simp only [MatrixForm.place, shallow]
    cases p.form.format <;> rfl
  have facts : 0 < p.form.itemBits ∧ k % p.form.perLane * p.form.itemBits / 32 < p.form.inputRegs ∧
      k % p.form.perLane * p.form.itemBits % 32 + p.form.itemBits ≤ 32 ∧
      k % p.form.perLane * p.form.itemBits + p.form.itemBits ≤ p.form.perLane * p.form.itemBits := by
    rcases sizes with ⟨bits, lanes, regs⟩ | ⟨bits, lanes, regs⟩ | ⟨bits, lanes, regs⟩ <;> rw [bits, lanes, regs] <;> omega
  obtain ⟨positive, register, whole, inside⟩ := facts
  have less' : k % p.form.perLane < p.form.perLane := Nat.mod_lt _ (by omega)
  have item : ∀ j < p.form.itemBits, (k % p.form.perLane * p.form.itemBits + j) / p.form.itemBits = k % p.form.perLane ∧
      (k % p.form.perLane * p.form.itemBits + j) % p.form.itemBits = j := fun j less => by
    rw [Nat.mul_comm, Nat.mul_add_div positive, Nat.mul_add_mod, Nat.div_eq_of_lt less, Nat.mod_eq_of_lt less]
    exact ⟨rfl, rfl⟩
  have split_ := Nat.div_add_mod (k % p.form.perLane * p.form.itemBits) 32
  unfold MatrixForm.factor
  simp only [place, side, WarpProduct.block_inside _ _ _ _ register]
  apply BitVec.eq_of_getLsbD_eq
  intro j within
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, decide_eq_true within, Bool.true_and]
  by_cases less : j < p.form.itemBits
  · obtain ⟨number, rest⟩ := item j less
    rw [packed _ _ (by omega) _ (by omega), ← Nat.add_assoc, split_, ite_eq_left (by omega), number, rest, decide_eq_true less,
      Bool.and_true]
  · rw [decide_eq_false less, Bool.and_false]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small _ _ less') (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt less)))).symm

end GroupProduct

end AMDGPU.Lowering.Rows
