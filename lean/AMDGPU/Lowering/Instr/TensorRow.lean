import AMDGPU.Lowering.Instr.TensorRowSpec
import AMDGPU.Lowering.Instr.AsyncCopy

/-! Proofs for the transfers of a copy engine as whole rows. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

/-! ### Addresses -/

/-- A register pair in a lane. -/
def pairAt (r : Regs) (lane : Fin 64) (low : Nat) : BitVec 64 := (r.vgpr (low + 1))[lane] ++ (r.vgpr low)[lane]

theorem mad_value (x low high : Word) (sum : BitVec 64) :
    let wide : BitVec 65 := x.setWidth 65 * low.setWidth 65 + sum.setWidth 65
    ((x * high + wide.extractLsb' 32 32) ++ wide.extractLsb' 0 32 : BitVec 64).toNat =
      (sum.toNat + x.toNat * (high ++ low).toNat) % 2 ^ 64 := by
  intro wide
  have value : wide.toNat = (x.toNat * low.toNat + sum.toNat) % 2 ^ 65 := by
    simp only [wide, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (show x.toNat < 2 ^ 65 by omega), Nat.mod_eq_of_lt (show low.toNat < 2 ^ 65 by omega),
      Nat.mod_eq_of_lt (show sum.toNat < 2 ^ 65 by omega), Nat.mod_add_mod]
  have parts : (high ++ low).toNat = high.toNat * 2 ^ 32 + low.toNat := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt low.isLt]
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (BitVec.isLt _), parts,
    Nat.mul_add]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.extractLsb'_toNat, value, Nat.shiftRight_eq_div_pow, Nat.pow_zero,
    Nat.div_one]
  rw [show x.toNat * (high.toNat * 2 ^ 32) = x.toNat * high.toNat * 2 ^ 32 by rw [Nat.mul_assoc]]
  generalize x.toNat * high.toNat = p
  generalize x.toNat * low.toNat = q
  have := sum.isLt
  omega

/-- `v_mad_u64_u32` on its own pair. -/
theorem mad_pair (r : Regs) (low carry : Nat) (a b : VSrc) :
    ∃ r', Run [.madU64 low carry a b low] r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        let wide : BitVec 65 := (r.vsrc lane a).setWidth 65 * (r.vsrc lane b).setWidth 65 + (pairAt r lane low).setWidth 65
        (r'.vgpr low)[lane] = wide.extractLsb' 0 32 ∧ (r'.vgpr (low + 1))[lane] = wide.extractLsb' 32 32) ∧
      Keeps r r' [low, low + 1] [carry, carry + 1] := by
  refine ⟨_, run_single fun _ => rfl, fun lane active => ?_, fun index outside => ?_, fun index outside => ?_⟩
  · constructor
    · simp [pairAt, show r.exec[lane.val] = true from active]
    · simp [pairAt, show r.exec[lane.val] = true from active]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    simp [outside.1, outside.2]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    simp only [setAll_cons]
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2

namespace Transfer

variable (c : Transfer)

theorem Avoids.same {c : Transfer} {source : VSrc} (avoids : c.Avoids source) {r q : Regs} (keeps : Keeps r q c.vregs c.sregs)
    (free : c.s + 10 ≤ execReg) (lane : Fin 64) : q.vsrc lane source = r.vsrc lane source := by
  refine keeps.sameSource source (fun index same member => ?_) (fun index same member => ?_) lane
  · have := avoids.1 index same
    simp only [vregs, List.mem_map, List.mem_range] at member
    omega
  · have := avoids.2 index same
    simp only [sregs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at member
    omega

/-- The registers that the axes change. -/
def axisVregs : List Nat := [c.v, c.v + 1, c.v + 2, c.v + 3]
def axisSregs : List Nat := [c.s + 4, c.s + 5, c.s + 6, c.s + 7, c.s + 8, c.s + 9]

theorem axis_step (a : Axis) (r q : Regs) (free : c.s + 10 ≤ execReg)
    (avoids : c.Avoids a.coord ∧ c.Avoids a.size ∧ c.Avoids a.strideLow ∧ c.Avoids a.strideHigh)
    (keeps : Keeps r q c.vregs c.sregs) :
    ∃ q', Run (c.axisCode a) q q' ∧ Keeps q q' c.axisVregs c.axisSregs ∧
      (∀ lane : Fin 64, q'.mask c.within lane = (q.mask c.within lane && (q.exec[lane] && a.inside r lane))) ∧
      ∀ lane : Fin 64, q.exec[lane] = true →
        (pairAt q' lane c.v).toNat = ((pairAt q lane c.v).toNat + a.index r lane * a.stride r lane) % 2 ^ 64 := by
  have source : ∀ {source : VSrc}, c.Avoids source → ∀ {q'}, Keeps q q' c.axisVregs c.axisSregs → ∀ lane : Fin 64,
      q'.vsrc lane source = r.vsrc lane source := fun {source} avoid {q'} later lane => by
    refine (later.sameSource source (fun index same member => ?_) (fun index same member => ?_) lane).trans
      (avoid.same keeps free lane)
    · have := avoid.1 index same
      simp only [axisVregs, List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    · have := avoid.2 index same
      simp only [axisSregs, List.mem_cons, List.not_mem_nil, or_false] at member
      omega
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := q)
    (instr := .vop2 .addU32 (c.v + 2) (.scalar (.lit (BitVec.ofNat 32 a.offset))) a.coord)
    (value := fun lane => BitVec.ofNat 32 a.offset + q.vsrc lane a.coord) fun _ => rfl
  have e₁ : r₁.exec = q.exec := keeps₁.sameExec (by simp)
  have k₁ : Keeps q r₁ c.axisVregs c.axisSregs := keeps₁.mono (by simp [axisVregs]) (by simp)
  obtain ⟨r₂, run₂, mask₂, keeps₂⟩ := compare_lanes (.u32 .lt) r₁ c.below (.vgpr (c.v + 2)) a.size
  have low₂ : ∀ index ∈ [c.below, c.below + 1], index < execReg := by simp [below]; omega
  have e₂ : r₂.exec = q.exec := (keeps₂.sameExec low₂).trans e₁
  have k₂ : Keeps q r₂ c.axisVregs c.axisSregs := (keeps₁.append keeps₂).mono (by simp [axisVregs]) (by simp [axisSregs, below])
  obtain ⟨r₃, run₃, mask₃, keeps₃⟩ := and_pair r₂ c.within c.within c.below
  have low₃ : ∀ index ∈ [c.within, c.within + 1], index < execReg := by simp [within]; omega
  have e₃ : r₃.exec = q.exec := (keeps₃.sameExec low₃).trans e₂
  have k₃ : Keeps q r₃ c.axisVregs c.axisSregs := ((keeps₁.append keeps₂).append keeps₃).mono (by simp [axisVregs])
    (by simp [axisSregs, below, within])
  obtain ⟨r₄, run₄, value₄, keeps₄⟩ := mad_pair r₃ c.v c.carry (.vgpr (c.v + 2)) a.strideLow
  have low₄ : ∀ index ∈ [c.carry, c.carry + 1], index < execReg := by simp [carry]; omega
  have e₄ : r₄.exec = q.exec := (keeps₄.sameExec low₄).trans e₃
  have k₄ : Keeps q r₄ c.axisVregs c.axisSregs := (((keeps₁.append keeps₂).append keeps₃).append keeps₄).mono
    (by simp [axisVregs]) (by simp [axisSregs, below, within, carry])
  obtain ⟨r₅, run₅, writes₅, keeps₅⟩ := vector_step (r := r₄) (instr := .vop2 .mulLoU32 (c.v + 3) (.vgpr (c.v + 2)) a.strideHigh)
    (value := fun lane => r₄.vsrc lane (.vgpr (c.v + 2)) * r₄.vsrc lane a.strideHigh) fun _ => rfl
  have e₅ : r₅.exec = q.exec := (keeps₅.sameExec (by simp)).trans e₄
  obtain ⟨r₆, run₆, writes₆, keeps₆⟩ := vector_step (r := r₅) (instr := .vop2 .addU32 (c.v + 1) (.vgpr (c.v + 3)) (.vgpr (c.v + 1)))
    (value := fun lane => (r₅.vgpr (c.v + 3))[lane] + (r₅.vgpr (c.v + 1))[lane]) fun _ => rfl
  have index : ∀ lane : Fin 64, q.exec[lane] = true → ((r₁.vgpr (c.v + 2))[lane]).toNat = a.index r lane := fun lane on => by
    rw [writes₁.active lane on, avoids.1.same keeps free, Axis.index, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_add_mod]
  refine ⟨r₆, run₁.append (run₂.append (run₃.append (run₄.append (run₅.append run₆)))), ?_, fun lane => ?_, fun lane on => ?_⟩
  · exact ((((((keeps₁.append keeps₂).append keeps₃).append keeps₄).append keeps₅).append keeps₆)).mono
      (by simp [axisVregs]) (by simp [axisSregs, below, within, carry])
  · rw [keeps₆.sameMask c.within (by simp) (by simp), keeps₅.sameMask c.within (by simp) (by simp),
      keeps₄.sameMask c.within (by simp [within, carry]) (by simp [within, carry]), mask₃,
      keeps₂.sameMask c.within (by simp [within, below]) (by simp [within, below]), keeps₁.sameMask c.within (by simp) (by simp),
      mask₂, e₁]
    cases on : q.exec[lane] with
    | false => simp
    | true =>
      have size := source avoids.2.1 k₁ lane
      have less : VCmp.eval (.u32 .lt) (r₁.vsrc lane (.vgpr (c.v + 2))) (r₁.vsrc lane a.size) = a.inside r lane := by
        rw [size, Axis.inside, ← index lane on]
        rfl
      rw [less]
  · have x : ∀ {q' : Regs}, Keeps r₁ q' [c.v, c.v + 1, c.v + 3] c.axisSregs →
        q'.vsrc lane (.vgpr (c.v + 2)) = (r₁.vgpr (c.v + 2))[lane] := fun {q'} later => by
      have same := later.1 (c.v + 2) (by simp)
      simp only [Regs.vsrc, same]
    have x₃ := x ((keeps₂.append keeps₃).mono (by simp) (by simp [axisSregs, below, within]))
    have x₄ := x (((keeps₂.append keeps₃).append keeps₄).mono (by simp) (by simp [axisSregs, below, within, carry]))
    have old : pairAt r₃ lane c.v = pairAt q lane c.v := by
      have same : ∀ index, index ≠ c.v + 2 → r₃.vgpr index = q.vgpr index := fun index other => by
        rw [keeps₃.1 _ (by simp), keeps₂.1 _ (by simp), keeps₁.1 _ (by simp [other])]
      simp only [pairAt, same c.v (by omega), same (c.v + 1) (by omega)]
    obtain ⟨low, high⟩ := value₄ lane (by rw [e₃]; exact on)
    rw [x₃, old, source avoids.2.2.1 k₃] at low high
    have product := writes₅.active lane (by rw [e₄]; exact on)
    beta_reduce at product
    rw [x₄, source avoids.2.2.2 k₄] at product
    have top := writes₆.active lane (by rw [e₅]; exact on)
    beta_reduce at top
    have high₅ := keeps₅.1 (c.v + 1) (by simp)
    have low₆ := (keeps₆.1 c.v (by simp)).trans (keeps₅.1 c.v (by simp))
    simp only [high₅, product, high] at top
    simp only [pairAt, low₆, low] at top ⊢
    rw [top, ← pairAt, mad_value, index lane on]
    rfl

theorem axes_steps (axes : List Axis) (r q : Regs) (free : c.s + 10 ≤ execReg)
    (avoids : ∀ a ∈ axes, c.Avoids a.coord ∧ c.Avoids a.size ∧ c.Avoids a.strideLow ∧ c.Avoids a.strideHigh)
    (keeps : Keeps r q c.vregs c.sregs) :
    ∃ q', Run (axes.flatMap c.axisCode) q q' ∧ Keeps q q' c.axisVregs c.axisSregs ∧
      (∀ lane : Fin 64, q.exec[lane] = true →
        q'.mask c.within lane = (q.mask c.within lane && axes.all fun a => a.inside r lane)) ∧
      ∀ lane : Fin 64, q.exec[lane] = true → (pairAt q' lane c.v).toNat =
        ((pairAt q lane c.v).toNat + (axes.map fun a => a.index r lane * a.stride r lane).sum) % 2 ^ 64 := by
  induction axes generalizing q with
  | nil =>
    refine ⟨q, .nil q, (Keeps.refl q).mono (by simp) (by simp), fun lane _ => by simp, fun lane _ => ?_⟩
    rw [List.map_nil, List.sum_nil, Nat.add_zero, Nat.mod_eq_of_lt (BitVec.isLt _)]
  | cons a axes ih =>
    obtain ⟨q₁, run₁, keeps₁, mask₁, sum₁⟩ := c.axis_step a r q free (avoids a (by simp)) keeps
    have e₁ : q₁.exec = q.exec := keeps₁.sameExec fun index member => by
      simp only [axisSregs, List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    have wider : Keeps r q₁ c.vregs c.sregs := keeps.trans (keeps₁.mono (fun index member => by
      simp only [axisVregs, List.mem_cons, List.not_mem_nil, or_false] at member
      simp only [vregs, List.mem_map, List.mem_range]
      exact ⟨index - c.v, by omega, by omega⟩) (fun index member => by
      simp only [axisSregs, List.mem_cons, List.not_mem_nil, or_false] at member
      simp only [sregs, List.mem_append, List.mem_map, List.mem_range]
      exact .inl ⟨index - c.s, by omega, by omega⟩))
    obtain ⟨q₂, run₂, keeps₂, mask₂, sum₂⟩ := ih q₁ (fun a member => avoids a (by simp [member])) wider
    refine ⟨q₂, run₁.append run₂, (keeps₁.append keeps₂).mono (by simp) (by simp), fun lane on => ?_, fun lane on => ?_⟩
    · rw [mask₂ lane (by rw [e₁]; exact on), mask₁, on, List.all_cons, Bool.true_and, Bool.and_assoc]
    · rw [sum₂ lane (by rw [e₁]; exact on), sum₁ lane on, Nat.mod_add_mod, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- What holds between the pieces. -/
structure Kept (c : Transfer) (r q : Regs) : Prop where
  keeps : Keeps r q c.vregs c.sregs
  entry : ∀ lane, q.mask c.entry lane = r.exec[lane]

theorem Kept.step {c : Transfer} {r q q' : Regs} (kept : c.Kept r q) (free : c.s + 10 ≤ execReg) {vregs sregs : List Nat}
    (keeps : Keeps q q' vregs sregs) (vector : ∀ index ∈ vregs, c.v ≤ index ∧ index < c.v + 8)
    (scalar : ∀ index ∈ sregs, c.s + 2 ≤ index ∧ index < c.s + 10 ∨ index = execReg ∨ index = execReg + 1) : c.Kept r q' := by
  refine ⟨kept.keeps.trans (keeps.mono (fun index member => ?_) fun index member => ?_), fun lane => ?_⟩
  · have := vector index member
    simp only [Transfer.vregs, List.mem_map, List.mem_range]
    exact ⟨index - c.v, by omega, by omega⟩
  · simp only [Transfer.sregs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    rcases scalar index member with inside | last
    · exact .inl ⟨index - c.s, by omega, by omega⟩
    · exact .inr last
  · rw [keeps.sameMask c.entry, kept.entry] <;>
    · intro member
      have := scalar _ member
      simp only [Transfer.entry] at this
      omega

/-- After `addresses`: at most the lane of the item is active, and it has both addresses. -/
structure Ready (c : Transfer) (r q : Regs) (lane : Fin 64) (p : Piece) : Prop where
  kept : c.Kept r q
  exec : ∀ other : Fin 64, q.exec[other] = (decide (other = lane) && (r.exec[lane] && p.inside r lane))
  saved : ∀ other : Fin 64, q.mask c.saved other = (decide (other = lane) && r.exec[lane])
  outer : r.exec[lane] = true → (pairAt q lane c.v).toNat = c.outer r lane p
  inner : r.exec[lane] = true → ((q.vgpr (c.v + 4))[lane]).toNat = c.inner r lane p
  zero : r.exec[lane] = true → (q.vgpr (c.v + 5))[lane] = 0

theorem lane_exec (q : Regs) (entry : Nat) (low : entry + 1 < execReg) (lane : Fin 64) :
    ∃ q', Run [.smov execReg (.lit ((BitVec.twoPow 64 lane.val).extractLsb' 0 32)),
        .smov (execReg + 1) (.lit ((BitVec.twoPow 64 lane.val).extractLsb' 32 32)), .sand64 execReg (.reg execReg) (.reg entry)] q q' ∧
      (∀ other : Fin 64, q'.exec[other] = (decide (other = lane) && q.mask entry lane)) ∧ Keeps q q' [] [execReg, execReg + 1] := by
  let mask := BitVec.twoPow 64 lane.val
  let a := q.setAll (writeS64 execReg mask)
  have runA : Run [.smov execReg (.lit (mask.extractLsb' 0 32)), .smov (execReg + 1) (.lit (mask.extractLsb' 32 32))]
      q a := .cons (fun _ => rfl) (.cons (fun _ => rfl) (.nil _))
  have keepsA : Keeps q a [] [execReg, execReg + 1] := ⟨fun _ _ => rfl, fun index outside => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2⟩
  obtain ⟨b, runB, both, keepsB⟩ := and_pair a execReg execReg entry
  refine ⟨b, runA.append runB, fun other => ?_, (keepsA.append keepsB).mono (by simp) (by simp)⟩
  rw [exec_mask, both, mask_writeS64, keepsA.sameMask entry]
  · by_cases same : other = lane
    · subst same
      simp [mask]
    · have : decide (lane.val = other.val) = false := decide_eq_false fun equal => same (Fin.ext equal.symm)
      rw [BitVec.getLsbD_twoPow, this, decide_eq_false same]
      simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem ready (r q : Regs) (apart : c.Apart) (lane : Fin 64) (p : Piece) (member : p ∈ c.pieces) (kept : c.Kept r q) :
    ∃ q', Run (c.addresses lane p) q q' ∧ c.Ready r q' lane p := by
  have free := apart.free
  obtain ⟨r₁, run₁, exec₁, keeps₁⟩ := lane_exec q c.entry (by simp only [entry]; omega) lane
  have kept₁ := kept.step free keeps₁ (by simp) (by simp)
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁) (instr := .vop1 .mov c.v c.low)
    (value := fun lane => r₁.vsrc lane c.low) fun _ => rfl
  have kept₂ := kept₁.step free keeps₂ (by simp) (by simp)
  have e₂ : r₂.exec = r₁.exec := keeps₂.sameExec (by simp)
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂) (instr := .vop1 .mov (c.v + 1) c.high)
    (value := fun lane => r₂.vsrc lane c.high) fun _ => rfl
  have kept₃ := kept₂.step free keeps₃ (by simp) (by simp)
  have e₃ : r₃.exec = r₁.exec := (keeps₃.sameExec (by simp)).trans e₂
  obtain ⟨r₄, run₄, mask₄, keeps₄⟩ := copy_pair r₃ c.within execReg
  have kept₄ := kept₃.step free keeps₄ (by simp) (by simp [within])
  have e₄ : r₄.exec = r₁.exec := (keeps₄.sameExec (by simp [within]; omega)).trans e₃
  obtain ⟨r₅, run₅, keeps₅, mask₅, sum₅⟩ := c.axes_steps p.axes r r₄ free (apart.axes p member) kept₄.keeps
  have kept₅ := kept₄.step free keeps₅ (by simp [axisVregs]) (by simp [axisSregs])
  have e₅ : r₅.exec = r₁.exec := (keeps₅.sameExec (by simp [axisSregs]; omega)).trans e₄
  obtain ⟨r₆, run₆, writes₆, keeps₆⟩ := vector_step (r := r₅)
    (instr := .vop2 .addU32 (c.v + 4) (.scalar (.lit (BitVec.ofNat 32 p.out))) c.shared)
    (value := fun lane => BitVec.ofNat 32 p.out + r₅.vsrc lane c.shared) fun _ => rfl
  have kept₆ := kept₅.step free keeps₆ (by simp) (by simp)
  have e₆ : r₆.exec = r₁.exec := (keeps₆.sameExec (by simp)).trans e₅
  obtain ⟨r₇, run₇, writes₇, keeps₇⟩ := vector_step (r := r₆) (instr := .vop1 .mov (c.v + 5) (.scalar (.lit 0)))
    (value := fun _ => 0) fun _ => rfl
  have kept₇ := kept₆.step free keeps₇ (by simp) (by simp)
  have e₇ : r₇.exec = r₁.exec := (keeps₇.sameExec (by simp)).trans e₆
  obtain ⟨r₈, run₈, mask₈, keeps₈⟩ := copy_pair r₇ c.saved execReg
  have kept₈ := kept₇.step free keeps₈ (by simp) (by simp [saved])
  have e₈ : r₈.exec = r₁.exec := (keeps₈.sameExec (by simp [saved]; omega)).trans e₇
  obtain ⟨r₉, run₉, mask₉, keeps₉⟩ := and_pair r₈ execReg execReg c.within
  have kept₉ := kept₈.step free keeps₉ (by simp) (by simp)
  have lanes : ∀ other : Fin 64, r₁.exec[other] = (decide (other = lane) && r.exec[lane]) := fun other => by
    rw [exec₁, kept.entry]
  have on : r.exec[lane] = true → r₁.exec[lane] = true := fun live => by simp [lanes, live]
  refine ⟨r₉, ((run₁.append (run₂.append (run₃.append run₄))).append run₅).append (run₆.append (run₇.append (run₈.append run₉))),
    kept₉, fun other => ?_, fun other => ?_, fun live => ?_, fun live => ?_, fun live => ?_⟩
  · rw [exec_mask, mask₉, ← exec_mask, e₈, lanes, keeps₈.sameMask c.within (by simp [within, saved]) (by simp [within, saved]),
      keeps₇.sameMask c.within (by simp) (by simp), keeps₆.sameMask c.within (by simp) (by simp)]
    by_cases same : other = lane
    · subst same
      cases live : r.exec[other] with
      | false => simp
      | true =>
        rw [mask₅ other (by rw [e₄]; exact on live), mask₄, ← exec_mask, e₃, on live]
        simp [Piece.inside]
    · simp [same]
  · rw [keeps₉.sameMask c.saved, mask₈, ← exec_mask, e₇, lanes] <;> simp only [saved, List.mem_cons, List.not_mem_nil, or_false] <;> omega
  · have same : pairAt r₉ lane c.v = pairAt r₅ lane c.v := by
      have kept : ∀ index, index ≠ c.v + 4 → index ≠ c.v + 5 → r₉.vgpr index = r₅.vgpr index := fun index four five => by
        rw [keeps₉.1 _ (by simp), keeps₈.1 _ (by simp), keeps₇.1 _ (by simp [five]), keeps₆.1 _ (by simp [four])]
      simp only [pairAt, kept c.v (by omega) (by omega), kept (c.v + 1) (by omega) (by omega)]
    have first : pairAt r₄ lane c.v = r.vsrc lane c.high ++ r.vsrc lane c.low := by
      have low := keeps₃.1 c.v (by simp)
      simp only [pairAt, keeps₄.1 _ List.not_mem_nil, low]
      rw [writes₃.active lane (by rw [e₂]; exact on live), writes₂.active lane (on live),
        apart.high.same kept₂.keeps free, apart.low.same kept₁.keeps free]
    rw [same, sum₅ lane (by rw [e₄]; exact on live), first]
    rfl
  · have same : r₉.vgpr (c.v + 4) = r₆.vgpr (c.v + 4) := by
      rw [keeps₉.1 _ (by simp), keeps₈.1 _ (by simp), keeps₇.1 _ (by simp)]
    simp only [same]
    rw [writes₆.active lane (by rw [e₅]; exact on live),
      apart.shared.same kept₅.keeps free, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_add_mod]
    rfl
  · have same : r₉.vgpr (c.v + 5) = r₇.vgpr (c.v + 5) := by rw [keeps₉.1 _ (by simp), keeps₈.1 _ (by simp)]
    simp only [same]
    rw [writes₇.active lane (by rw [e₆]; exact on live)]

theorem outer_place (q : Regs) : ∃ location, q.locate c.outerAddress = some location ∧ location.queue = some .vm ∧
    location.space = .global ∧ ∀ (extra : Nat) (lane : Fin 64),
      (location.address extra)[lane] = some ((pairAt q lane c.v).toNat + extra) :=
  ⟨_, rfl, rfl, rfl, fun extra lane => by simp [Location.address, pairAt]⟩

theorem inner_place (q : Regs) : ∃ location, q.locate c.innerAddress = some location ∧ location.queue = some .lgkm ∧
    location.space = .lds ∧ ∀ (extra : Nat) (lane : Fin 64),
      (location.address extra)[lane] = some (((q.vgpr (c.v + 4))[lane]).toNat + extra) :=
  ⟨_, rfl, rfl, rfl, fun extra lane => by simp [Location.address]⟩

end Transfer

theorem Seen.later {start m m' : Machine Group waves} {space : Space} {place : Nat} {value : BitVec 8}
    (seen : Seen program g start m space place value) (reached : m.Reachable program m') :
    Seen program g start m' space place value := by
  obtain ⟨at', before, after, visible⟩ := seen
  exact ⟨at', before, after.trans reached, visible⟩

theorem Seen.earlier {start start' m : Machine Group waves} {space : Space} {place : Nat} {value : BitVec 8}
    (seen : Seen program g start' m space place value) (reached : start.Reachable program start') :
    Seen program g start m space place value := by
  obtain ⟨at', before, after, visible⟩ := seen
  exact ⟨at', reached.trans before, after, visible⟩

/-- `EXEC` for the store of a piece. -/
theorem Transfer.restore {c : Transfer} {r q q' : Regs} {lane : Fin 64} {p : Piece} (free : c.s + 10 ≤ execReg) (ready : c.Ready r q lane p)
    (keeps : Keeps q q' [c.v + 5] []) (fill : Bool) :
    ∃ q'', Run (if fill then [.smov64 execReg (.reg c.saved)] else []) q' q'' ∧ Keeps q' q'' [] [execReg, execReg + 1] ∧
      ∀ other : Fin 64, q''.exec[other] = (decide (other = lane) && (r.exec[lane] && (fill || p.inside r lane))) := by
  cases fill with
  | false =>
    refine ⟨q', .nil q', (Keeps.refl q').mono (by simp) (by simp), fun other => ?_⟩
    rw [keeps.sameExec (by simp), ready.exec, Bool.false_or]
  | true =>
    obtain ⟨q'', run, mask, keeps'⟩ := copy_pair q' execReg c.saved
    refine ⟨q'', run, keeps', fun other => ?_⟩
    rw [exec_mask, mask, keeps.sameMask c.saved (by simp) (by simp), ready.saved]
    simp

theorem either {b : Bool} {p q p' q' : Prop} (holds : if b then p else q) (yes : p → p') (no : q → q') :
    if b then p' else q' := by
  cases b
  · exact no holds
  · exact yes holds

/-- One piece. -/
theorem Transfer.piece_step {c : Transfer} {r : Regs} (apart : c.Apart) (load fill : Bool) (lane : Fin 64) (p : Piece)
    (member : p ∈ c.pieces) (m : Machine Group waves) (kept : c.Kept r (m.wave g i).regs) :
    let fromSpace := if load then Space.global else .lds
    let toSpace := if load then Space.lds else .global
    let source := if load then c.outer r lane p else c.inner r lane p
    let target := if load then c.inner r lane p else c.outer r lane p
    let writes := r.exec[lane] = true ∧ (fill = true ∨ p.inside r lane = true)
    (writes → own toSpace target) →
    Performs program g i own (c.pieceCode load fill (lane, p)) m fun m' =>
      c.Kept r (m'.wave g i).regs ∧
      (writes → if p.inside r lane then Seen program g m m' fromSpace source (m'.memory g toSpace target)
        else m'.memory g toSpace target = 0) ∧
      ∀ space byte, own space byte → (writes → space = toSpace → byte ≠ target) →
        m'.memory g space byte = m.memory g space byte := by
  intro fromSpace toSpace source target writes owned
  have free := apart.free
  obtain ⟨q, run, ready⟩ := c.ready r (m.wave g i).regs apart lane p member kept
  refine (Performs.run run).append fun m₁ reach₁ after₁ => ?_
  -- the locations, whose addresses are those of the item when its lane is active
  have locations : ∀ q' : Regs, (∀ index, index ≠ c.v + 5 → q'.vgpr index = q.vgpr index) →
      (∃ location queue, q'.locate (if load then c.outerAddress else c.innerAddress) = some location ∧
        location.queue = some queue ∧ location.space = fromSpace ∧
        (r.exec[lane] = true → (location.address 0)[lane] = some source)) ∧
      ∃ location queue, q'.locate (if load then c.innerAddress else c.outerAddress) = some location ∧
        location.queue = some queue ∧ location.space = toSpace ∧
        (r.exec[lane] = true → (location.address 0)[lane] = some target) := by
    intro q' same
    obtain ⟨a, a₁, a₂, a₃, a₄⟩ := c.outer_place q'
    obtain ⟨b, b₁, b₂, b₃, b₄⟩ := c.inner_place q'
    have outer : r.exec[lane] = true → (a.address 0)[lane] = some (c.outer r lane p) := fun live => by
      rw [a₄, ← ready.outer live, Nat.add_zero]
      simp only [pairAt, same c.v (by omega), same (c.v + 1) (by omega)]
    have inner : r.exec[lane] = true → (b.address 0)[lane] = some (c.inner r lane p) := fun live => by
      rw [b₄, ← ready.inner live, Nat.add_zero]
      simp only [same (c.v + 4) (by omega)]
    cases load
    · exact ⟨⟨b, _, b₁, b₂, b₃, inner⟩, a, _, a₁, a₂, a₃, outer⟩
    · exact ⟨⟨a, _, a₁, a₂, a₃, outer⟩, b, _, b₁, b₂, b₃, inner⟩
  obtain ⟨from', loadQueue, found, queued, spaced, placed⟩ := (locations q fun _ _ => rfl).1
  obtain ⟨loads, effect, lands⟩ := load_byte (Group := Group) (waves := waves) q _ from' loadQueue (c.v + 5) 0 found queued
  refine (Performs.memory (queue := loadQueue) (op := loads) (fun _ => by rw [after₁.regs]; exact effect)
    (Instr.narrowLoad_calm effect)).append
    fun m₂ reach₂ loaded => ?_
  obtain ⟨at₁, rest₁, result₁, done₁⟩ := loaded
  obtain ⟨visible, off, keeps₂, memory₁⟩ := lands at₁ g i rest₁ result₁ done₁.allowed
  rw [done₁.regs, after₁.regs] at off keeps₂
  rw [← done₁.kept] at visible off keeps₂
  have kept₂ := ready.kept.step free keeps₂ (by simp) (by simp)
  obtain ⟨r₃, run₃, keeps₃, exec₃⟩ := Transfer.restore free ready keeps₂ fill
  have kept₃ := kept₂.step free keeps₃ (by simp) (by simp)
  refine (Performs.run run₃).append fun m₃ reach₃ after₃ => ?_
  obtain ⟨to', storeQueue, found', queued', spaced', placed'⟩ := (locations r₃ fun index other => by
    rw [keeps₃.1 _ (by simp), keeps₂.1 _ (by simpa using other)]).2
  let active (other : Fin 64) : Bool := decide (other = lane) && (r.exec[lane] && (fill || p.inside r lane))
  have only : ∀ other, active other = true → other = lane ∧ writes := fun other on => by
    simp only [active, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at on
    exact ⟨on.1, on.2⟩
  have here : writes → active lane = true := fun on => by
    simp only [active, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨trivial, on⟩
  obtain ⟨stores, effect', lands'⟩ := store_byte (Group := Group) (waves := waves) r₃ _ to' storeQueue (c.v + 5) 0
    found' queued' active exec₃
    (fun _ value => if p.inside r lane then Seen program g m m₂ fromSpace source value else value = 0)
    (fun other on => by
      obtain ⟨rfl, live, -⟩ := only other on
      have data := keeps₃.1 (c.v + 5) (by simp)
      simp only [data]
      split_ifs with inside
      · have value := visible other (by rw [ready.exec, live, inside]; simp) (by rw [placed live]; rfl)
        rw [placed live, Option.getD_some, spaced] at value
        exact ⟨at₁, after₁.reached.trans done₁.before, (Machine.Reachable.start.step done₁.lands).trans done₁.after, value⟩
      · rw [off other (by rw [ready.exec, Bool.eq_false_iff.mpr inside]; simp), ready.zero live]
        exact zero_byte 0)
    (fun other on => by
      obtain ⟨rfl, live, -⟩ := only other on
      rw [placed' live]
      rfl)
    (fun a b first second other => absurd ((only a first).1.trans (only b second).1.symm) other)
  refine (Performs.memory (queue := storeQueue) (op := stores) (fun _ => by
    rw [after₃.regs]; exact effect') (Instr.narrowStore_calm effect')).weaken fun m₄ reach₄ stored => ?_
  obtain ⟨at₂, rest₂, result₂, done₂⟩ := stored
  obtain ⟨written, away, others, -, regs⟩ := lands' at₂ g i rest₂ result₂ done₂.allowed
  rw [spaced'] at written away others
  have regs₄ : (m₄.wave g i).regs = r₃ := by rw [done₂.kept, regs, done₂.regs, after₃.regs]
  refine ⟨regs₄ ▸ kept₃, fun on => ?_, fun space byte mine outside => ?_⟩
  · have value := written lane (here on)
    beta_reduce at value
    rw [placed' on.1, Option.getD_some] at value
    rw [(done₂.same' _ _ (owned on)).1]
    exact either value (·.later (reach₃.trans reach₄)) id
  · rw [(done₂.same' _ _ mine).1]
    have same : at₂.memory g space byte = m.memory g space byte := by
      rw [(done₂.same _ _ mine).1, (after₃.same _ _ mine).1, (done₁.same' _ _ mine).1, memory₁, (done₁.same _ _ mine).1,
        (after₁.same _ _ mine).1]
    by_cases equal : space = toSpace
    · subst equal
      refine (away byte fun other on => ?_).trans same
      obtain ⟨rfl, live, rest⟩ := only other on
      beta_reduce
      rw [placed' live, Option.getD_some]
      exact outside ⟨live, rest⟩ rfl
    · rw [others space equal, same]

/-! ### Whole rows -/

theorem Landed.append {Item : Type} {items : List Item} {item : Item} {writes : Item → Nat → Prop}
    {value value' : Item → Nat → BitVec 8 → Prop} {byte : Nat} {before middle after : BitVec 8}
    (landed : Landed items writes value byte before middle)
    (now : writes item byte → value' item byte after) (away : ¬writes item byte → after = middle)
    (later : ∀ item x, value item byte x → value' item byte x) :
    Landed (items ++ [item]) writes value' byte before after := by
  by_cases on : writes item byte
  · exact .inr ⟨items, item, [], rfl, on, fun _ member => absurd member List.not_mem_nil, now on⟩
  · rcases landed with ⟨none, same⟩ | ⟨done, old, rest, split, wrote, last, holds⟩
    · refine .inl ⟨fun other member => ?_, (away on).trans same⟩
      rcases List.mem_append.mp member with inside | new
      · exact none other inside
      · rw [List.mem_singleton.mp new]
        exact on
    · refine .inr ⟨done, old, rest ++ [item], by rw [split]; simp, wrote, fun other member => ?_, ?_⟩
      · rcases List.mem_append.mp member with inside | new
        · exact last other inside
        · rw [List.mem_singleton.mp new]
          exact on
      · rw [away on]
        exact later old middle holds

theorem Transfer.item_piece {c : Transfer} {item : Fin 64 × Piece} (member : item ∈ c.items) : item.2 ∈ c.pieces := by
  obtain ⟨lane, -, inside⟩ := List.mem_flatMap.mp member
  obtain ⟨p, piece, rfl⟩ := List.mem_map.mp inside
  exact piece

/-- The registers at the start and at the end. -/
theorem Transfer.kept_start (c : Transfer) (r : Regs) :
    ∃ q, Run [.smov64 c.entry (.reg execReg)] r q ∧ c.Kept r q := by
  obtain ⟨q, run, entry, keeps⟩ := copy_pair r c.entry execReg
  refine ⟨q, run, keeps.mono (by simp) (fun index member => ?_), fun lane => by rw [entry, exec_mask]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Transfer.entry] at member
  simp only [Transfer.sregs, List.mem_append, List.mem_map, List.mem_range]
  exact .inl ⟨index - c.s, by omega, by omega⟩

theorem Transfer.kept_end {c : Transfer} {r q : Regs} (kept : c.Kept r q) :
    ∃ q', Run [.smov64 execReg (.reg c.entry)] q q' ∧ q'.exec = r.exec ∧ Keeps r q' c.vregs c.sregs := by
  obtain ⟨q', run, restored, keeps⟩ := copy_pair q execReg c.entry
  refine ⟨q', run, Vector.ext fun lane bound => ?_, kept.keeps.trans (keeps.mono (by simp) (by simp [Transfer.sregs]))⟩
  change q'.exec[(⟨lane, bound⟩ : Fin 64)] = r.exec[(⟨lane, bound⟩ : Fin 64)]
  rw [exec_mask, restored, kept.entry]

theorem tensor_row_expected : TensorRowExpected Group waves := by
  intro program g i own start c load fill apart r fromSpace toSpace source target writes owned
  have differ : fromSpace ≠ toSpace := by cases load <;> simp [fromSpace, toSpace]
  obtain ⟨r₀, run₀, kept₀⟩ := Transfer.kept_start c r
  refine (Performs.run run₀).append fun m₀ reach₀ after₀ => ?_
  refine (Performs.each c.items (c.pieceCode load fill) (fun done m => c.Kept r (m.wave g i).regs ∧
    (∀ byte, own toSpace byte → Landed done writes
      (fun item _ value => if item.2.inside r item.1 then Seen program g start m fromSpace (source item) value
        else value = 0) byte (start.memory g toSpace byte) (m.memory g toSpace byte)) ∧
    ∀ byte, own fromSpace byte → m.memory g fromSpace byte = start.memory g fromSpace byte) m₀ ?_ ?_).append
      fun m₁ reach₁ holds => ?_
  · exact ⟨after₀.regs ▸ kept₀, fun byte mine => .inl ⟨fun _ member => absurd member List.not_mem_nil, (after₀.same _ _ mine).1⟩,
      fun byte mine => (after₀.same _ _ mine).1⟩
  · rintro done ⟨lane, p⟩ rest split m reached ⟨kept, landed, same⟩
    have member : (lane, p) ∈ c.items := by rw [split]; simp
    refine (Transfer.piece_step apart load fill lane p (Transfer.item_piece member) m kept
      (fun on => owned _ member _ ⟨on.1, on.2, rfl⟩)).weaken fun m' reached' after => ?_
    obtain ⟨kept', now, away⟩ := after
    refine ⟨kept', fun byte mine => ?_, fun byte mine => ?_⟩
    · refine (landed byte mine).append (fun on => ?_) (fun off => away _ _ mine fun on _ equal => off ⟨on.1, on.2, equal⟩)
        fun item x holds => ?_
      · obtain ⟨live, chosen, rfl⟩ := on
        exact either (now ⟨live, chosen⟩) (·.earlier (reach₀.trans reached)) id
      · exact either holds (·.later reached') id
    · exact (away _ _ mine fun _ equal => absurd equal differ).trans (same byte mine)
  · obtain ⟨kept, landed, same⟩ := holds
    obtain ⟨r₂, run₂, exec, keeps⟩ := Transfer.kept_end kept
    refine (Performs.run run₂).weaken fun m₂ reach₂ after₂ => ?_
    refine ⟨fun byte mine => ?_, fun byte mine => ((after₂.same _ _ mine).1).trans (same byte mine), by rw [after₂.regs, exec],
      by rw [after₂.regs]; exact keeps⟩
    rw [(after₂.same _ _ mine).1]
    refine (landed byte mine).imp id fun ⟨done, item, rest, split, wrote, last, holds⟩ =>
      ⟨done, item, rest, split, wrote, last, either holds (·.later reach₂) id⟩

end AMDGPU.Lowering.Rows
