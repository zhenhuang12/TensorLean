import AMDGPU.Lowering.Instr.GroupLoads
import AMDGPU.Lowering.Instr.GroupNumbers

/-! `wgmma`: both factors of one matrix instruction, element by element. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

theorem SeenElement.later {start m m' : Machine Group waves} {size address : Nat} {code : Word}
    (seen : SeenElement program g start m size address code) (reached : m.Reachable program m') :
    SeenElement program g start m' size address code :=
  ⟨seen.1, fun byte below => (seen.2 byte below).later reached⟩

theorem SeenElement.earlier {start start' m : Machine Group waves} {size address : Nat} {code : Word}
    (seen : SeenElement program g start' m size address code) (reached : start.Reachable program start') :
    SeenElement program g start m size address code :=
  ⟨seen.1, fun byte below => (seen.2 byte below).earlier reached⟩

namespace GroupProduct

variable (p : GroupProduct)

theorem form_cases : p.form.large = false ∧ p.form.deep = false ∧ p.form.clamp = false ∧ p.form.side = 16 ∧ p.form.outputRegs = 4 ∧
    p.form.depth = 4 * p.form.perLane ∧
    (p.form.itemBits = 32 ∧ p.form.perLane = 1 ∧ p.form.inputRegs = 1 ∨ p.form.itemBits = 16 ∧ p.form.perLane = 4 ∧ p.form.inputRegs = 2 ∨
      p.form.itemBits = 8 ∧ p.form.perLane = 8 ∧ p.form.inputRegs = 2) := by
  have side : p.form.side = 16 := rfl
  refine ⟨rfl, rfl, rfl, side, by rw [MatrixForm.outputRegs, side], ?_, ?_⟩
  · rw [MatrixForm.depth, side]
    omega
  · have formats : p.form.format = .i8 ∨ p.form.format = .bf16 ∨ p.form.format = .f16 ∨ p.form.format = .f32 := by
      simp only [form]
      split_ifs <;> simp
    have shallow : p.form.deep = false := rfl
    rcases formats with format | format | format | format <;>
      simp [MatrixForm.inputRegs, MatrixForm.perLane, MatrixForm.itemBits, format, shallow]

/-! ### The number of a lane -/

theorem lane_line (base : Nat) (lane : Fin 64) :
    BitVec.ofNat 32 base + (15 &&& BitVec.ofNat 32 lane.val) = BitVec.ofNat 32 (base + lane.val % 16) := by
  rw [BitVec.and_comm, show (15 : Word) = BitVec.ofNat 32 (2 ^ 4 - 1) from rfl, ofNat_low _ 4 (by decide), ← BitVec.ofNat_add]
  rfl

theorem lane_column (from' : Nat) (lane : Fin 64) :
    p.columnWord from' (BitVec.ofNat 32 lane.val) = BitVec.ofNat 32 (from' + p.form.perLane * (lane.val / 16)) := by
  rw [columnWord, ofNat_shift _ 4 (by omega), ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm p.form.perLane]
  rfl

theorem address_small (d : Descriptor) (kMajor : Bool) (size mn k : Nat) (sizes : size ≤ 4) (line : mn < 2 ^ 10) (column : k < 2 ^ 10) :
    d.address kMajor size mn k < 2 ^ 32 := by
  have start : d.start < 2 ^ 18 := by unfold Descriptor.start; omega
  have stride : d.stride ≤ 2 ^ 18 := by unfold Descriptor.stride; omega
  have leading : d.leading ≤ 2 ^ 18 := by unfold Descriptor.leading; omega
  have bytes : mn * size ≤ 2 ^ 12 := (Nat.mul_le_mul (Nat.le_of_lt line) sizes).trans (by decide)
  have bytes' : k * size ≤ 2 ^ 12 := (Nat.mul_le_mul (Nat.le_of_lt column) sizes).trans (by decide)
  have lineSize : d.line ≤ 128 ∧ 16 ≤ d.line := by unfold Descriptor.line; split <;> omega
  have product (a b : Nat) (first : a ≤ 2 ^ 9) (second : b ≤ 2 ^ 18) : a * b ≤ 2 ^ 27 := (Nat.mul_le_mul first second).trans (by decide)
  have inLine (a : Nat) (first : a ≤ 7) : a * d.line ≤ 896 := (Nat.mul_le_mul first lineSize.1).trans (by decide)
  have lines (a : Nat) (bound : a ≤ 2 ^ 12) : a / d.line ≤ 2 ^ 8 :=
    (Nat.div_le_div_left lineSize.2 (by decide)).trans ((Nat.div_le_div_right bound).trans (by decide))
  have rest (a : Nat) : a % d.line < d.line := Nat.mod_lt _ (by omega)
  have offset : d.offset kMajor size mn k < 2 ^ 31 := by
    unfold Descriptor.offset
    split
    · have := product (mn / 8) d.stride (by omega) stride
      have := product (k * size / 16) d.leading (by omega) leading
      omega
    · have := product (mn / 8) d.stride (by omega) stride
      have := inLine (mn % 8) (by omega)
      omega
    · have := product (mn * size / 16) d.stride (by omega) stride
      have := product (k / 8) d.leading (by omega) leading
      omega
    · have := product (mn * size / d.line) d.leading ((lines _ bytes).trans (by decide)) leading
      have := product (k / 8) d.stride (by omega) stride
      have := inLine (k % 8) (by omega)
      have := rest (mn * size)
      omega
  unfold Descriptor.address Descriptor.swizzle
  refine Nat.xor_lt_two_pow (by omega) ?_
  have bits : ((d.start + d.offset kMajor size mn k) >>> 7 &&& (match d.mode with | 1 => 7 | 2 => 3 | 3 => 1 | _ => 0)) ≤ 7 := by
    refine Nat.and_le_right.trans ?_
    split <;> decide
  rw [Nat.shiftLeft_eq]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ bits) (by decide)

/-! ### One element from memory -/

/-- The registers that the code for an element changes before it packs the element. -/
def elementRegs : List Nat := (List.range 8).map (p.v + 1 + ·)

theorem mem_elementRegs (index : Nat) : index ∈ p.elementRegs ↔ p.v + 1 ≤ index ∧ index < p.v + 9 := by
  simp only [elementRegs, List.mem_map, List.mem_range]
  exact ⟨fun ⟨k, below, equal⟩ => by omega, fun inside => ⟨index - (p.v + 1), by omega, by omega⟩⟩

theorem load_regs_apart (apart : p.Apart) {index : Nat} (member : index ∈ [p.s, p.flag, p.flag + 1]) : index < execReg := by
  have free := apart.free
  simp only [flag, List.mem_cons, List.not_mem_nil, or_false] at member
  omega

theorem memory_element (apart : p.Apart) (m : Machine Group waves) (full : ∀ lane : Fin 64, (m.wave g i).regs.exec[lane] = true)
    (lanes : ∀ lane : Fin 64, ((m.wave g i).regs.vgpr p.v)[lane] = BitVec.ofNat 32 lane.val)
    (low : Nat) (away : p.v + 9 ≤ low) (first second : Word)
    (words : ∀ lane : Fin 64, ((m.wave g i).regs.vgpr low)[lane] = first ∧ ((m.wave g i).regs.vgpr (low + 1))[lane] = second)
    (kMajor : Bool) (size base from' : Nat) (sizes : size = 1 ∨ size = 2 ∨ size = 4) (line : base + 16 ≤ 2 ^ 10)
    (column : from' + 32 ≤ 2 ^ 10) :
    Performs program g i own (p.addressCode kMajor size base from' low ++ p.loadCode size) m fun m' =>
      Keeps (m.wave g i).regs (m'.wave g i).regs p.elementRegs [p.s, p.flag, p.flag + 1] ∧ OwnSame own g m m' ∧
      ∀ lane : Fin 64, SeenElement program g m m' size
        (Descriptor.address ⟨first, second⟩ kMajor size (base + lane.val % 16) (from' + p.form.perLane * (lane.val / 16)))
        ((m'.wave g i).regs.vgpr p.raw)[lane] := by
  have free := apart.free
  have perLane : p.form.perLane ≤ 8 := by rcases p.form_cases.2.2.2.2.2.2 with h | h | h <;> omega
  obtain ⟨q, run, view, keeps⟩ := plain_run p.flag (by simp only [flag]; omega) _ (p.address_plain kMajor size base from' low) (m.wave g i).regs
  have exec : q.exec = (m.wave g i).regs.exec := keeps.sameExec (by simp [flag]; omega)
  have placed : ∀ lane : Fin 64, ((q.vgpr p.place)[lane]).toNat =
      Descriptor.address ⟨first, second⟩ kMajor size (base + lane.val % 16) (from' + p.form.perLane * (lane.val / 16)) := fun lane => by
    have part : lane.val / 16 ≤ 3 := by omega
    have inside : p.form.perLane * (lane.val / 16) ≤ 24 := (Nat.mul_le_mul perLane part).trans (by decide)
    have value := congrArg (fun view : LaneView => view.word p.place) (view lane (full lane))
    have columnWord_ := p.lane_column from' lane
    rw [columnWord] at columnWord_
    change (q.vgpr p.place)[lane] = _ at value
    rw [value, p.address_eval kMajor size base from' low _ (by omega) (by omega)]
    simp only [viewOf, lanes lane, (words lane).1, (words lane).2, lane_line, columnWord_]
    have word := address_word kMajor first second size (base + lane.val % 16) (from' + p.form.perLane * (lane.val / 16))
      (by rcases sizes with rfl | rfl | rfl <;> omega) (by rcases sizes with rfl | rfl | rfl <;> omega) (by omega)
    have shape : addressWord kMajor first second
        (if kMajor then BitVec.ofNat 32 (base + lane.val % 16) else BitVec.ofNat 32 (from' + p.form.perLane * (lane.val / 16)))
        ((if kMajor then BitVec.ofNat 32 (from' + p.form.perLane * (lane.val / 16)) else BitVec.ofNat 32 (base + lane.val % 16)) *
          BitVec.ofNat 32 size) =
        BitVec.ofNat 32 (Descriptor.address ⟨first, second⟩ kMajor size (base + lane.val % 16) (from' + p.form.perLane * (lane.val / 16))) := by
      rw [← word]
      cases kMajor <;> simp only [Bool.false_eq_true, ite_true, ite_false, BitVec.ofNat_mul]
    rw [shape, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (address_small _ _ _ _ _ (by omega) (by omega) (by omega))]
  refine (Performs.run run).append fun m₁ reach₁ after₁ => ?_
  obtain ⟨instr, op, code, effect, calm, lands⟩ := p.load_element (Group := Group) (waves := waves) q size sizes
  rw [code]
  refine (Performs.memory (queue := .lgkm) (op := op) (fun next => by rw [after₁.regs]; exact effect next) calm).weaken
    fun m₂ reach₂ done => ?_
  obtain ⟨at', rest, result, done⟩ := done
  obtain ⟨values, keeps₂, memory⟩ := lands at' g i rest result done.allowed
  rw [← done.kept] at keeps₂ values
  rw [done.regs, after₁.regs] at keeps₂
  refine ⟨(keeps.append keeps₂).mono (fun index member => ?_) (by simp), after₁.same.trans (done.own_same fun _ _ _ => by rw [memory]),
    fun lane => ?_⟩
  · rw [mem_elementRegs]
    rcases List.mem_append.mp member with member | member
    · have := p.address_words kMajor size base from' low index member
      omega
    · rw [List.mem_singleton.mp member, raw]
      omega
  · obtain ⟨small, bytes⟩ := values lane (by rw [exec]; exact full lane)
    refine ⟨small, fun byte below => ?_⟩
    have visible := bytes byte below
    rw [placed lane] at visible
    exact ⟨at', reach₁.trans done.before, (Machine.Reachable.start.step done.lands).trans done.after, visible⟩

/-! ### Conversion -/

/-- Which types meet in which format. -/
theorem form_types : ∀ a b type : FactorType, a.isInteger = b.isInteger → type = a ∨ type = b →
    let form : MatrixForm := { format := if a.isInteger then .i8 else if a = .bf16 ∧ b = .bf16 then .bf16
      else if a ∈ [.f16, .e4m3, .e5m2] ∧ b ∈ [.f16, .e4m3, .e5m2] then .f16 else .f32, large := false }
    form.itemBits = 32 ∨ form.format ≠ .f32 ∧ (form.itemBits = 16 ∧ type.isInteger = false ∧ type ≠ .tf32 ∨
      form.itemBits = 8 ∧ type.isInteger = true ∧ type.bytes = 1) := by
  intro a b type
  cases a <;> cases b <;> cases type <;> decide

theorem e4m3_half_small : ∀ code : BitVec 8, (e4m3Half (code.setWidth 32)).toNat < 2 ^ 16 := by decide +kernel
theorem e5m2_half_small : ∀ code : BitVec 8, ((code.setWidth 32 : Word) <<< 8).toNat < 2 ^ 16 := by decide +kernel

theorem byte_word (code : Word) (small : code.toNat < 2 ^ 8) : code = (code.setWidth 8).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

theorem convert_small (type : FactorType) (negate : Bool) (code : Word) (types : p.a.isInteger = p.b.isInteger)
    (one : type = p.a ∨ type = p.b) (small : code.toNat < 2 ^ (8 * type.bytes)) :
    (p.convert type negate code).toNat < 2 ^ p.form.itemBits := by
  rcases form_types p.a p.b type types one with wide | ⟨narrow, ⟨bits, real, notWord⟩ | ⟨bits, whole, one⟩⟩
  · change p.form.itemBits = 32 at wide
    rw [wide]
    exact BitVec.isLt _
  · change p.form.format ≠ .f32 at narrow
    change p.form.itemBits = 16 at bits
    have half : (match type with | .e4m3 => e4m3Half code | .e5m2 => code <<< 8 | _ => code).toNat < 2 ^ 16 := by
      cases type with
      | f16 | bf16 => exact small
      | tf32 => exact absurd rfl notWord
      | e4m3 => rw [byte_word code small]; exact e4m3_half_small _
      | e5m2 => rw [byte_word code small]; exact e5m2_half_small _
      | s8 | u8 => cases real
    simp only [convert, narrow, ite_false, bits]
    split_ifs
    · rw [BitVec.toNat_xor]
      exact Nat.xor_lt_two_pow (by decide) half
    · exact half
  · change p.form.format ≠ .f32 at narrow
    change p.form.itemBits = 8 at bits
    rw [one] at small
    simp only [convert, narrow, ite_false, bits, whole, Bool.true_eq_false, and_false]
    cases type <;> first | exact small | cases whole

/-- The element of every lane is converted and goes to its place. -/
theorem convert_run (apart : p.Apart) (q : Regs) (full : ∀ lane : Fin 64, q.exec[lane] = true)
    (lanes : ∀ lane : Fin 64, (q.vgpr p.v)[lane] = BitVec.ofNat 32 lane.val) (type : FactorType) (negate : Bool) (from' factor item : Nat)
    (away : p.v + 9 ≤ factor) (column : from' + 32 ≤ 2 ^ 10) :
    ∃ q', Run (p.convertCode type negate from' ++ p.packCode factor item) q q' ∧
      Keeps q q' (p.elementRegs ++ [factor + item * p.form.itemBits / 32]) [p.s, p.flag, p.flag + 1] ∧
      ∀ lane : Fin 64, (q'.vgpr (factor + item * p.form.itemBits / 32))[lane] = p.packed item
        (p.convert type negate (if from' + p.form.perLane * (lane.val / 16) < p.depth then (q.vgpr p.raw)[lane] else 0))
        (q.vgpr (factor + item * p.form.itemBits / 32))[lane] := by
  have free := apart.free
  have sizes := apart.sizes
  have perLane : p.form.perLane ≤ 8 := by rcases p.form_cases.2.2.2.2.2.2 with h | h | h <;> omega
  obtain ⟨q₁, run₁, view, keeps₁⟩ := plain_run p.flag (by simp only [flag]; omega) _ (p.convert_plain type negate from') q
  have exec : q₁.exec = q.exec := keeps₁.sameExec (by simp [flag]; omega)
  have converted : ∀ lane : Fin 64, (q₁.vgpr p.raw)[lane] =
      p.convert type negate (if from' + p.form.perLane * (lane.val / 16) < p.depth then (q.vgpr p.raw)[lane] else 0) := fun lane => by
    have inside : p.form.perLane * (lane.val / 16) ≤ 24 := (Nat.mul_le_mul perLane (by omega : lane.val / 16 ≤ 3)).trans (by decide)
    have value := congrArg (fun view : LaneView => view.word p.raw) (view lane (full lane))
    change (q₁.vgpr p.raw)[lane] = _ at value
    rw [value, p.convert_eval type negate from' _ (by omega)]
    simp only [viewOf, lanes lane, p.lane_column from' lane, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have inner : ∀ index ∈ ((p.convertCode type negate from').map laneStep).flatMap LaneStep.words, index ∈ p.elementRegs := fun index member => by
    have := p.convert_words type negate from' index member
    rw [mem_elementRegs]
    omega
  have old : q₁.vgpr (factor + item * p.form.itemBits / 32) = q.vgpr (factor + item * p.form.itemBits / 32) := keeps₁.1 _ fun member => by
    have := (p.mem_elementRegs _).mp (inner _ member)
    omega
  obtain ⟨q₂, run₂, writes, keeps₂⟩ : ∃ q₂, Run (p.packCode factor item) q₁ q₂ ∧
      Writes q₁ q₂ (factor + item * p.form.itemBits / 32) (fun lane => p.packed item (q₁.vgpr p.raw)[lane]
        (q₁.vgpr (factor + item * p.form.itemBits / 32))[lane]) ∧ Keeps q₁ q₂ [factor + item * p.form.itemBits / 32] [] := by
    unfold packCode packed
    by_cases first : item * p.form.itemBits % 32 = 0
    · simp only [first, ite_true]
      exact vector_step fun _ => rfl
    · simp only [first, ite_false]
      have amount : (BitVec.ofNat 32 (item * p.form.itemBits % 32)).toNat % 32 = item * p.form.itemBits % 32 := by
        rw [BitVec.toNat_ofNat]; omega
      refine vector_step fun next => ?_
      conv_rhs => rw [← amount]
      rfl
  refine ⟨q₂, run₁.append run₂, (keeps₁.append keeps₂).mono (fun index member =>
    List.mem_append.mpr ((List.mem_append.mp member).imp_left (inner index))) (by simp), fun lane => ?_⟩
  rw [writes.active lane (by rw [exec]; exact full lane), converted lane]
  simp only [old]

end GroupProduct

end AMDGPU.Lowering.Rows
