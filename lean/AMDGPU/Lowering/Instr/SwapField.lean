import AMDGPU.Lowering.Instr.SwapLoopSpec
import AMDGPU.Lowering.Instr.ElementArithmetic
import AMDGPU.Lowering.Instr.LaneSteps
import AMDGPU.Lowering.Instr.Divide

/-! Proofs for the new words of the loop with `cmpswap` on elements of 8 and 16 bits. -/

namespace AMDGPU.Lowering.Rows

/-! ### One lane -/

theorem insert_word (bits shift : Nat) (some_ : 0 < bits) (fits : shift + bits ≤ 32) (part seen : Word) :
    let amount : Word := BitVec.ofNat 32 shift
    let mask : Word := VOp2.lshlrev.eval amount (BitVec.ofNat 32 (2 ^ bits - 1))
    let new : Word := VOp3.bfi.eval mask (VOp2.lshlrev.eval amount part) seen
    (∀ index < bits, new.getLsbD (shift + index) = part.getLsbD index) ∧ SameAround bits shift seen new := by
  intro amount mask new
  have amount_ : amount.toNat % 32 = shift := by
    change (BitVec.ofNat 32 shift).toNat % 32 = _
    rw [BitVec.toNat_ofNat]
    omega
  have small : 2 ^ bits - 1 < 2 ^ 32 := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show bits ≤ 32 by omega)
    have := Nat.two_pow_pos bits
    omega
  have maskBit (index : Nat) (inside : index < 32) : mask.getLsbD index = (decide (shift ≤ index) && decide (index < shift + bits)) := by
    change ((BitVec.ofNat 32 (2 ^ bits - 1)) <<< (amount.toNat % 32)).getLsbD index = _
    rw [amount_, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, decide_eq_true inside]
    by_cases low : index < shift
    · simp [low]
    · by_cases high : index < shift + bits
      · simp [low, high, show index - shift < 32 by omega, show index - shift < bits by omega, not_lt.mp low]
      · simp [low, high, show ¬index - shift < bits by omega]
  have bit (index : Nat) (inside : index < 32) : new.getLsbD index =
      (mask.getLsbD index && (!decide (index < shift) && part.getLsbD (index - shift)) || !mask.getLsbD index && seen.getLsbD index) := by
    change ((mask &&& (part <<< (amount.toNat % 32))) ||| (~~~mask &&& seen)).getLsbD index = _
    rw [amount_, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      decide_eq_true inside, Bool.true_and, Bool.true_and]
  refine ⟨fun index within => ?_, fun index outside => ?_⟩
  · rw [bit _ (by omega), maskBit _ (by omega), Nat.add_sub_cancel_left]
    simp [within]
  · by_cases inside : index < 32
    · rw [bit _ inside, maskBit _ inside]
      rcases outside with low | high
      · simp [low, show ¬shift ≤ index by omega]
      · simp [show ¬index < shift + bits by omega]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

theorem field_of_bits {bits shift : Nat} {new part : Word} (same : ∀ index < bits, new.getLsbD (shift + index) = part.getLsbD index) :
    fieldOf bits shift new = part.toNat % 2 ^ bits := by
  refine Nat.eq_of_testBit_eq fun index => ?_
  rw [fieldOf, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm index shift]
  by_cases inside : index < bits
  · rw [decide_eq_true inside]
    exact congrArg _ (same index inside)
  · rw [decide_eq_false inside, Bool.false_and, Bool.false_and]

/-- The operation on elements at the top of their words. -/
def topResult (op : Atom) (width : ShortWidth) (signed : Bool) (a b c : Word) : Word :=
  let one : Word := BitVec.ofNat 32 (2 ^ (32 - width.bits))
  match op with
  | .add => a + b
  | .min => if signed then Ops.minI32 a b else Ops.minU32 a b
  | .max => if signed then Ops.maxI32 a b else Ops.maxU32 a b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .exch => b
  | .cas => if a == b then c else a
  | .inc => if b.ule a then 0 else one + a
  | .dec => if b.ult a then b else if (0 : Word) == a then b else -one + a

/-- The value that `min` and `max` compare. -/
def shortRead (width : ShortWidth) (signed : Bool) (n : Nat) : Int :=
  if signed ∧ 2 ^ (width.bits - 1) ≤ n then (n : Int) - 2 ^ width.bits else n

theorem top_less (width : ShortWidth) (signed : Bool) {a b : Word} {f g : Nat} (hf : f < 2 ^ width.bits) (hg : g < 2 ^ width.bits)
    (ha : a.toNat = f * 2 ^ (32 - width.bits)) (hb : b.toNat = g * 2 ^ (32 - width.bits)) :
    (if signed then a.slt b else a.ult b) = decide (shortRead width signed f < shortRead width signed g) := by
  have value (x : Word) (n : Nat) (hn : n < 2 ^ width.bits) (hx : x.toNat = n * 2 ^ (32 - width.bits)) :
      (if signed then x.toInt else (x.toNat : Int)) = shortRead width signed n * 2 ^ (32 - width.bits) := by
    cases signed with
    | false => simp [shortRead, hx]
    | true =>
      have whole := BitVec.toInt_eq_toNat_cond x
      rw [hx] at whole
      simp only [ite_true, shortRead, true_and, whole]
      clear whole hx ha hb hf hg
      cases width <;> simp only [ShortWidth.bits, Nat.reduceSub, Nat.reducePow, Int.reducePow, Nat.mul_one, Int.mul_one, pow_zero] at hn ⊢ <;>
        split_ifs <;> omega
  have scale (x y : Int) : x * 2 ^ (32 - width.bits) < y * 2 ^ (32 - width.bits) ↔ x < y :=
    mul_lt_mul_iff_left₀ (by positivity)
  rw [show decide (shortRead width signed f < shortRead width signed g) = decide (shortRead width signed f * 2 ^ (32 - width.bits) <
    shortRead width signed g * 2 ^ (32 - width.bits)) from decide_eq_decide.mpr (scale _ _).symm]
  simp only [← value a f hf ha, ← value b g hg hb]
  cases signed with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, BitVec.ult_eq_decide, Nat.cast_lt]

theorem top_result (op : Atom) (width : ShortWidth) (signed : Bool) (a b c : Word) (f g h : Nat)
    (hf : f < 2 ^ width.bits) (hg : g < 2 ^ width.bits) (hh : h < 2 ^ width.bits)
    (ha : a.toNat = f * 2 ^ (32 - width.bits)) (hb : b.toNat = g * 2 ^ (32 - width.bits))
    (hc : c.toNat = h * 2 ^ (32 - width.bits)) :
    (topResult op width signed a b c).toNat / 2 ^ (32 - width.bits) = op.shortResult width signed f g h := by
  have positive : 0 < 2 ^ (32 - width.bits) := Nat.two_pow_pos _
  have fa : a.toNat / 2 ^ (32 - width.bits) = f := by rw [ha, Nat.mul_div_cancel _ positive]
  have fb : b.toNat / 2 ^ (32 - width.bits) = g := by rw [hb, Nat.mul_div_cancel _ positive]
  have fc : c.toNat / 2 ^ (32 - width.bits) = h := by rw [hc, Nat.mul_div_cancel _ positive]
  have equal : (a = b) ↔ f = g := by
    rw [← BitVec.toNat_inj, ha, hb]
    exact ⟨fun same => Nat.eq_of_mul_eq_mul_right positive same, fun same => by rw [same]⟩
  let read := shortRead width signed
  have same : read f = read g → f = g := by
    simp only [read, shortRead]
    clear ha hb hc fa fb fc equal positive
    cases width <;> simp only [ShortWidth.bits] at hf hg ⊢ <;> split_ifs <;> omega
  cases op with
  | and => simp only [topResult, Atom.shortResult, BitVec.toNat_and, Nat.and_div_two_pow, fa, fb]
  | or => simp only [topResult, Atom.shortResult, BitVec.toNat_or, Nat.or_div_two_pow, fa, fb]
  | xor => simp only [topResult, Atom.shortResult, BitVec.toNat_xor, Nat.xor_div_two_pow, fa, fb]
  | exch => exact fb
  | cas =>
    simp only [topResult, Atom.shortResult, beq_iff_eq, equal]
    split_ifs
    · exact fc
    · exact fa
  | add =>
    simp only [topResult, Atom.shortResult, BitVec.toNat_add, ha, hb]
    cases width <;> simp only [ShortWidth.bits] at * <;> omega
  | min =>
    have order := top_less width signed hf hg ha hb
    have value : topResult .min width signed a b c = if (if signed then a.slt b else a.ult b) = true then a else b := by
      cases signed <;> rfl
    change _ = if read f ≤ read g then f else g
    rw [value, order]
    simp only [decide_eq_true_eq]
    split_ifs with less some_ some_
    · exact fa
    · exact absurd less.le some_
    · rw [fb]; exact (same (le_antisymm some_ (not_lt.mp less))).symm
    · exact fb
  | max =>
    have order : (if signed then b.sle a else b.ule a) = decide (read g ≤ read f) := by
      have less := top_less width signed hf hg ha hb
      have flip : decide (read g ≤ read f) = !decide (read f < read g) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      rw [flip]
      change _ = !decide (shortRead width signed f < shortRead width signed g)
      rw [← less]
      cases signed
      · simp only [Bool.false_eq_true, ite_false, BitVec.ule_eq_decide, BitVec.ult_eq_decide, ← decide_not, not_lt]
      · simp only [ite_true, BitVec.sle_eq_decide, BitVec.slt_eq_decide, ← decide_not, not_lt]
    have value : topResult .max width signed a b c = if (if signed then b.sle a else b.ule a) = true then a else b := by
      cases signed <;> rfl
    change _ = if read g ≤ read f then f else g
    rw [value, order]
    simp only [decide_eq_true_eq]
    split_ifs
    · exact fa
    · exact fb
  | inc =>
    have order : b.ule a = decide (g ≤ f) := by
      rw [BitVec.ule_eq_decide, ha, hb]
      exact decide_eq_decide.mpr (Nat.mul_le_mul_right_iff positive)
    simp only [topResult, Atom.shortResult, order, decide_eq_true_eq]
    split_ifs with less
    · exact Nat.zero_div _
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, ha]
      clear ha hb hc fa fb fc equal same order
      cases width <;> simp only [ShortWidth.bits, Nat.reduceSub, Nat.reducePow, Nat.reduceMod, Nat.mul_one, Nat.div_one] at * <;> omega
  | dec =>
    have order : b.ult a = decide (g < f) := by
      rw [BitVec.ult_eq_decide, ha, hb]
      exact decide_eq_decide.mpr (Nat.mul_lt_mul_right positive)
    have none : ((0 : Word) == a) = decide (f = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, ha, show (0 : Word).toNat = 0 from rfl]
      constructor
      · intro zero
        rcases Nat.mul_eq_zero.mp zero.symm with zero | zero
        · exact zero
        · omega
      · rintro rfl
        rw [Nat.zero_mul]
    simp only [topResult, Atom.shortResult, order, none, decide_eq_true_eq]
    by_cases less : g < f
    · rw [ite_eq_left less, ite_eq_left (.inr less)]
      exact fb
    · by_cases zero : f = 0
      · rw [ite_eq_right less, ite_eq_left zero, ite_eq_left (.inl zero)]
        exact fb
      · rw [ite_eq_right less, ite_eq_right zero, ite_eq_right (by omega), BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat, ha]
        clear ha hb hc fa fb fc equal same order none
        cases width <;> simp only [ShortWidth.bits, Nat.reduceSub, Nat.reducePow, Nat.reduceMod, Nat.mul_one, Nat.div_one] at * <;> omega

/-! ### Registers -/

theorem insert_field (width : ShortWidth) (shift part seen moved mask fresh : Nat) (at_ : Fin 64 → Nat) (r : Regs)
    (fits : ∀ lane, at_ lane + width.bits ≤ 32) (amount : ∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr shift)[lane] = BitVec.ofNat 32 (at_ lane))
    (a₁ : moved ≠ shift) (a₂ : moved ≠ mask) (a₃ : moved ≠ seen) (a₄ : mask ≠ shift) (a₅ : mask ≠ seen) :
    ∃ r', Run (insertField width shift part seen moved mask fresh) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        (∀ index < width.bits, ((r'.vgpr fresh)[lane]).getLsbD (at_ lane + index) = ((r.vgpr part)[lane]).getLsbD index) ∧
          SameAround width.bits (at_ lane) (r.vgpr seen)[lane] (r'.vgpr fresh)[lane]) ∧
      Keeps r r' [moved, mask, fresh] [] := by
  let ones : Word := BitVec.ofNat 32 (2 ^ width.bits - 1)
  obtain ⟨r', run⟩ := lanes_plain [
    .one (.vop2 .lshlrev moved (.vgpr shift) (.vgpr part)) moved fun view => VOp2.lshlrev.eval (view.word shift) (view.word part),
    .one (.vop1 .mov mask (.scalar (.lit ones))) mask fun _ => ones,
    .one (.vop2 .lshlrev mask (.vgpr shift) (.vgpr mask)) mask fun view => VOp2.lshlrev.eval (view.word shift) (view.word mask),
    .one (.vop3 .bfi fresh (.vgpr mask) (.vgpr moved) (.vgpr seen)) fresh
      fun view => VOp3.bfi.eval (view.word mask) (view.word moved) (view.word seen)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) rfl r
  refine ⟨r', run.1, fun lane on => ?_, run.2.2.2.mono (by simp [LaneStep.words]) (by simp [LaneStep.pairs])⟩
  have value : (r'.vgpr fresh)[lane] = _ := congrArg (fun view => view.word fresh) (run.2.1 lane on)
  simp only [runLanes, List.foldl, LaneStep.apply, viewOf, ite_true, Ne.symm a₁, Ne.symm a₃, Ne.symm a₄, Ne.symm a₅, a₂,
    ite_false, amount lane on] at value
  rw [value]
  exact insert_word width.bits (at_ lane) (by cases width <;> decide) (fits lane) _ _

/-- The steps of `shortOp`. -/
theorem short_op (op : Atom) (width : ShortWidth) (signed : Bool) (temp q : Nat) (r : Regs) (free : q + 4 ≤ execReg) :
    ∃ r', Run (shortOp op width signed temp q) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r'.vgpr (temp + 2))[lane] =
        topResult op width signed (r.vgpr temp)[lane] (r.vgpr (temp + 1))[lane] (r.vgpr (temp + 4))[lane]) ∧
      Keeps r r' [temp + 2] ((List.range 4).map (q + ·)) := by
  let one : Word := BitVec.ofNat 32 (2 ^ (32 - width.bits))
  have apart : Apart [q, q + 2] := ⟨by simp; omega, by simp⟩
  have plain (instr : VOp2) : ∃ r', Run [.vop2 instr (temp + 2) (.vgpr temp) (.vgpr (temp + 1))] r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r'.vgpr (temp + 2))[lane] = instr.eval (r.vgpr temp)[lane] (r.vgpr (temp + 1))[lane]) ∧
      Keeps r r' [temp + 2] ((List.range 4).map (q + ·)) := by
    obtain ⟨r', run, writes, keeps⟩ := vector_step (r := r) (instr := .vop2 instr (temp + 2) (.vgpr temp) (.vgpr (temp + 1)))
      (value := fun lane => instr.eval (r.vgpr temp)[lane] (r.vgpr (temp + 1))[lane]) fun _ => rfl
    exact ⟨r', run, writes.active, keeps.mono (List.Subset.refl _) (by simp)⟩
  have bit (r : Regs) (low : Nat) (known : low ∈ [q, q + 2]) (lane : Fin 64) : (viewOf r [q, q + 2] lane).bit low = r.mask low lane := by
    simp only [viewOf, decide_eq_true known, Bool.true_and]
  have select (low : Nat) (known : low ∈ [q, q + 2]) (dst no : Nat) (yes : VSrc) (value : LaneView → Word)
      (reads : ∀ (r : Regs) (lane : Fin 64), value (viewOf r [q, q + 2] lane) = r.vsrc lane yes) :
      (LaneStep.one (.vcndmask dst (.vgpr no) yes low) dst fun view => if view.bit low then value view else view.word no).Valid
        [q, q + 2] := by
    intro r next
    simp only [bit r low known, reads]
    rfl
  have finish (steps : List LaneStep) (valid : ∀ step ∈ steps, step.Valid [q, q + 2] ∧ ∀ low ∈ step.pairs, low ∈ [q, q + 2])
      (words : steps.flatMap LaneStep.words ⊆ [temp + 2])
      (value : ∀ lane : Fin 64, (runLanes steps (viewOf r [q, q + 2] lane)).word (temp + 2) =
        topResult op width signed (r.vgpr temp)[lane] (r.vgpr (temp + 1))[lane] (r.vgpr (temp + 4))[lane]) :
      ∃ r', Run (steps.map LaneStep.instr) r r' ∧
        (∀ lane : Fin 64, r.exec[lane] = true → (r'.vgpr (temp + 2))[lane] =
          topResult op width signed (r.vgpr temp)[lane] (r.vgpr (temp + 1))[lane] (r.vgpr (temp + 4))[lane]) ∧
        Keeps r r' [temp + 2] ((List.range 4).map (q + ·)) := by
    obtain ⟨r', run, active, -, keeps⟩ := lanes_run _ apart steps valid r
    refine ⟨r', run, fun lane on => (congrArg (fun view => view.word (temp + 2)) (active lane on)).trans (value lane),
      keeps.mono words fun index member => ?_⟩
    simp only [List.mem_flatMap] at member
    obtain ⟨low, ⟨step, inside, here⟩, index_⟩ := member
    have := (valid step inside).2 low here
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this index_
    rw [mem_block]
    omega
  cases op with
  | add => exact plain .addU32
  | and => exact plain .and
  | or => exact plain .or
  | xor => exact plain .xor
  | min => cases signed; exacts [plain .minU32, plain .minI32]
  | max => cases signed; exacts [plain .maxU32, plain .maxI32]
  | exch =>
    obtain ⟨r', run, writes, keeps⟩ := vector_step (r := r) (instr := .vop1 .mov (temp + 2) (.vgpr (temp + 1)))
      (value := fun lane => (r.vgpr (temp + 1))[lane]) fun _ => rfl
    exact ⟨r', run, writes.active, keeps.mono (List.Subset.refl _) (by simp)⟩
  | cas =>
    refine finish [.flag (.vcmp (.u32 .eq) q (.vgpr temp) (.vgpr (temp + 1))) q fun view => view.word temp == view.word (temp + 1),
      .one (.vcndmask (temp + 2) (.vgpr temp) (.vgpr (temp + 4)) q) (temp + 2)
        fun view => if view.bit q then view.word (temp + 4) else view.word temp] ?_ (by simp [LaneStep.words]) fun lane => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LaneStep.pairs, false_imp_iff, implies_true,
        and_true, true_or]
      exact ⟨fun _ _ => rfl, select q (by simp) _ _ _ (fun view => view.word (temp + 4)) fun _ _ => rfl⟩
    · simp [runLanes, LaneStep.apply, viewOf, topResult]
  | inc =>
    refine finish [.flag (.vcmp (.u32 .le) q (.vgpr (temp + 1)) (.vgpr temp)) q fun view => (view.word (temp + 1)).ule (view.word temp),
      .one (.vop2 .addU32 (temp + 2) (.scalar (.lit one)) (.vgpr temp)) (temp + 2) fun view => one + view.word temp,
      .one (.vcndmask (temp + 2) (.vgpr (temp + 2)) (.scalar (.lit 0)) q) (temp + 2)
        fun view => if view.bit q then 0 else view.word (temp + 2)] ?_ (by simp [LaneStep.words]) fun lane => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LaneStep.pairs, false_imp_iff, implies_true,
        and_true, true_or]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, select q (by simp) _ _ _ (fun _ => 0) fun _ _ => rfl⟩
    · simp [runLanes, LaneStep.apply, viewOf, topResult, one]
  | dec =>
    refine finish [.flag (.vcmp (.u32 .eq) q (.scalar (.lit 0)) (.vgpr temp)) q fun view => (0 : Word) == view.word temp,
      .flag (.vcmp (.u32 .lt) (q + 2) (.vgpr (temp + 1)) (.vgpr temp)) (q + 2) fun view => (view.word (temp + 1)).ult (view.word temp),
      .one (.vop2 .addU32 (temp + 2) (.scalar (.lit (-one))) (.vgpr temp)) (temp + 2) fun view => -one + view.word temp,
      .one (.vcndmask (temp + 2) (.vgpr (temp + 2)) (.vgpr (temp + 1)) q) (temp + 2)
        fun view => if view.bit q then view.word (temp + 1) else view.word (temp + 2),
      .one (.vcndmask (temp + 2) (.vgpr (temp + 2)) (.vgpr (temp + 1)) (q + 2)) (temp + 2)
        fun view => if view.bit (q + 2) then view.word (temp + 1) else view.word (temp + 2)] ?_ (by simp [LaneStep.words]) fun lane => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LaneStep.pairs, false_imp_iff, implies_true,
        and_true, true_or, or_true]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, select q (by simp) _ _ _ (fun view => view.word (temp + 1)) fun _ _ => rfl,
        select (q + 2) (by simp) _ _ _ (fun view => view.word (temp + 1)) fun _ _ => rfl⟩
    · simp [runLanes, LaneStep.apply, viewOf, topResult, one]

/-- What the loop asks of the registers of a computation in a block of temporaries. -/
theorem computes_block {c : SwapRegs} {compute : List Instr} {operands : List Nat} {temp size q : Nat} {valid : Regs → Prop}
    {change : Fin 64 → Word → Word → Prop} (apart : c.Apart operands temp size q)
    (run : ∀ r, valid r → ∃ r', Run compute r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → change lane (r.vgpr c.seen)[lane] (r'.vgpr c.fresh)[lane]) ∧
      Keeps r r' ((List.range size).map (temp + ·)) ((List.range 4).map (q + ·)))
    (reads : ∀ r r', (∀ index ∈ operands, r'.vgpr index = r.vgpr index) → valid r → valid r') :
    Computes c compute ((List.range size).map (temp + ·)) ((List.range 4).map (q + ·)) valid change := by
  have outside : ∀ index ∈ c.old :: c.seen :: c.addr :: (c.addr + 1) :: operands, index ∉ (List.range size).map (temp + ·) :=
    fun index member inside => by
    have := apart.outside index member
    rw [mem_block] at inside
    omega
  refine ⟨run, fun r r' keeps => reads r r' fun index member => keeps.1 index ?_, fun index member => outside index ?_,
    fun index member => ?_, ⟨apart.address.1, apart.address.2.1, apart.address.2.2.1, apart.address.2.2.2.1, apart.address.2.2.2.2,
      outside _ (by simp)⟩, apart.free.1⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨fun same => apart.kept.1 (same ▸ member), fun same => apart.kept.2 (same ▸ member), outside index (by simp [member])⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    tauto
  · have := apart.free.2
    rw [mem_block] at member
    omega

theorem swap_short_expected : SwapShortExpected := by
  intro op width signed c shift data other temp q at_ b d apart fits
  have away (index : Nat) (member : index ∈ c.old :: c.seen :: c.addr :: (c.addr + 1) :: [shift, data, other]) :=
    apart.outside index member
  have hSeen := away c.seen (by simp)
  have hShift := away shift (by simp)
  have hData := away data (by simp)
  have hOther := away other (by simp)
  refine computes_block apart (fun r valid => ?_) fun r r' same valid lane => by
    rw [same shift (by simp), same data (by simp), same other (by simp)]
    exact valid lane
  let above : Word := BitVec.ofNat 32 (32 - width.bits)
  have above_ : above.toNat % 32 = (32 - width.bits) % 32 := by cases width <;> rfl
  obtain ⟨r₁, run₁⟩ := lanes_plain [
    .one (.vop2 .lshrrev temp (.vgpr shift) (.vgpr c.seen)) temp fun view => VOp2.lshrrev.eval (view.word shift) (view.word c.seen),
    .one (.vop2 .lshlrev temp (.scalar (.lit above)) (.vgpr temp)) temp fun view => VOp2.lshlrev.eval above (view.word temp),
    .one (.vop2 .lshlrev (temp + 1) (.scalar (.lit above)) (.vgpr data)) (temp + 1) fun view => VOp2.lshlrev.eval above (view.word data),
    .one (.vop2 .lshlrev (temp + 4) (.scalar (.lit above)) (.vgpr other)) (temp + 4)
      fun view => VOp2.lshlrev.eval above (view.word other)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) rfl r
  have keeps₁ : Keeps r r₁ [temp, temp, temp + 1, temp + 4] [] := run₁.2.2.2
  have exec₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := short_op op width signed temp q r₁ apart.free.2
  have exec₂ : r₂.exec = r.exec := (keeps₂.sameExec fun index member => by
    have := apart.free.2
    rw [mem_block] at member
    omega).trans exec₁
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := vector_step (r := r₂)
    (instr := .vop2 .lshrrev (temp + 2) (.scalar (.lit above)) (.vgpr (temp + 2)))
    (value := fun lane => VOp2.lshrrev.eval above (r₂.vgpr (temp + 2))[lane]) fun _ => rfl
  have exec₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans exec₂
  have kept (index : Nat) (out : index < temp ∨ temp + 7 ≤ index) : r₃.vgpr index = r.vgpr index :=
    (keeps₃.1 index (by simp; omega)).trans ((keeps₂.1 index (by simp; omega)).trans (keeps₁.1 index (by simp; omega)))
  obtain ⟨r₄, run₄, value₄, keeps₄⟩ := insert_field width shift (temp + 2) c.seen (temp + 3) (temp + 5) (temp + 6) at_ r₃ fits
    (fun lane _ => by rw [kept shift hShift]; exact (valid lane).1) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨r₄, run₁.1.append (run₂.append (run₃.append run₄)), fun lane on => ?_,
    (keeps₁.append (keeps₂.append (keeps₃.append keeps₄))).mono (fun index member => ?_) (fun index member => ?_)⟩
  · obtain ⟨bits, around⟩ := value₄ lane (by rw [exec₃]; exact on)
    rw [kept c.seen hSeen] at around
    rw [apart.fresh]
    refine ⟨(field_of_bits bits).trans ?_, around⟩
    rw [value₃.active lane (by rw [exec₂]; exact on), value₂ lane (by rw [exec₁]; exact on)]
    have words : viewOf r₁ [] lane = _ := run₁.2.1 lane on
    have word (index : Nat) := congrArg (fun view => view.word index) words
    have first := word temp
    have second := word (temp + 1)
    have third := word (temp + 4)
    have n₁ : data ≠ temp := by omega
    have n₂ : other ≠ temp := by omega
    have n₃ : other ≠ temp + 1 := by omega
    simp only [runLanes, List.foldl, LaneStep.apply, viewOf, ite_true, ite_false, n₁, n₂, n₃, Nat.left_eq_add, Nat.add_eq_left, one_ne_zero,
      OfNat.ofNat_ne_zero, Nat.add_left_cancel_iff, Nat.reduceEqDiff, (valid lane).1, (valid lane).2.1, (valid lane).2.2] at first second third
    have shifted : ((BitVec.ofNat 32 (at_ lane)).toNat) % 32 = at_ lane := by
      have := fits lane
      have : 0 < width.bits := by cases width <;> decide
      rw [BitVec.toNat_ofNat]
      omega
    have raise (word : Word) : (VOp2.lshlrev.eval above word).toNat = word.toNat % 2 ^ width.bits * 2 ^ (32 - width.bits) := by
      change (word <<< (above.toNat % 32)).toNat = _
      have := word.isLt
      rw [above_, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      cases width <;> simp only [ShortWidth.bits, Nat.reduceSub, Nat.reducePow, Nat.reduceMod, Nat.mul_one] <;> omega
    have small (n : Nat) : n % 2 ^ width.bits < 2 ^ width.bits := Nat.mod_lt _ (Nat.two_pow_pos _)
    have result := top_result op width signed (r₁.vgpr temp)[lane] (r₁.vgpr (temp + 1))[lane] (r₁.vgpr (temp + 4))[lane]
      (fieldOf width.bits (at_ lane) (r.vgpr c.seen)[lane]) _ _ (small _) (small (b lane).toNat) (small (d lane).toNat)
      (by rw [first, raise]
          change ((r.vgpr c.seen)[lane] >>> ((BitVec.ofNat 32 (at_ lane)).toNat % 32)).toNat % _ * _ = _
          rw [shifted, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          rfl)
      (by rw [second, raise]) (by rw [third, raise])
    rw [← result]
    generalize topResult op width signed _ _ _ = top
    change (top >>> (above.toNat % 32)).toNat % 2 ^ width.bits = _
    have := top.isLt
    rw [above_, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    cases width <;> simp only [ShortWidth.bits, Nat.reduceSub, Nat.reducePow, Nat.reduceMod, Nat.div_one] <;> omega
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [mem_block]
    omega
  · simpa using member

theorem swap_half_sum_expected : SwapHalfSumExpected := by
  intro target element c shift data temp q at_ b short apart fits
  have away (index : Nat) (member : index ∈ c.old :: c.seen :: c.addr :: (c.addr + 1) :: [shift, data]) := apart.outside index member
  have hSeen := away c.seen (by simp)
  have hShift := away shift (by simp)
  have hData := away data (by simp)
  have wide : element ≠ .f64 := by rcases short with rfl | rfl <;> decide
  refine computes_block apart (fun r valid => ?_) fun r r' same valid lane => by
    rw [same shift (by simp), same data (by simp)]
    exact valid lane
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := vector_step (r := r) (instr := .vop2 .lshrrev temp (.vgpr shift) (.vgpr c.seen))
    (value := fun lane => VOp2.lshrrev.eval (r.vgpr shift)[lane] (r.vgpr c.seen)[lane]) fun _ => rfl
  have exec₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  let zero : VSrc := .scalar (.lit 0)
  obtain ⟨r₂, low, high, run₂, writes, -, sum, keeps₂⟩ := element_arithmetic_expected target .add element false (temp + 1)
    (.vgpr temp, zero) (.vgpr data, zero) (zero, zero) (temp + 3) q r₁ apart.free.2 (.inl (by omega)) (by
      intro index member
      have member : index = temp ∨ index = data := by simpa [zero] using member
      omega) (by simp [zero])
  rw [ite_eq_right wide] at keeps₂
  have exec₂ : r₂.exec = r.exec := (keeps₂.sameExec fun index member => by
    have := apart.free.2
    rw [mem_block] at member
    omega).trans exec₁
  have kept (index : Nat) (out : index < temp ∨ temp + 14 ≤ index) : r₂.vgpr index = r.vgpr index :=
    (keeps₂.1 index (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block]; omega)).trans
      (keeps₁.1 index (by simp; omega))
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := insert_field .w16 shift (temp + 1) c.seen (temp + 11) (temp + 12) (temp + 13) at_ r₂ fits
    (fun lane _ => by rw [kept shift hShift]; exact (valid lane).1) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨r₃, run₁.append (run₂.append run₃), fun lane on => ?_,
    (keeps₁.append (keeps₂.append keeps₃)).mono (fun index member => ?_) (fun index member => ?_)⟩
  · obtain ⟨bits, around⟩ := value₃ lane (by rw [exec₂]; exact on)
    rw [kept c.seen hSeen] at around
    rw [apart.fresh]
    refine ⟨?_, around⟩
    have on₁ : r₁.exec[lane] = true := by rw [exec₁]; exact on
    obtain ⟨value, exact_, holds⟩ := sum lane on₁
    have shifted : ((BitVec.ofNat 32 (at_ lane)).toNat) % 32 = at_ lane := by
      have := fits lane
      rw [BitVec.toNat_ofNat]
      omega
    have first : r₁.vsrc lane (.vgpr temp) = (r.vgpr c.seen)[lane] >>> at_ lane := by
      refine (value₁.active lane on).trans ?_
      rw [(valid lane).1]
      change (r.vgpr c.seen)[lane] >>> ((BitVec.ofNat 32 (at_ lane)).toNat % 32) = _
      rw [shifted]
    have second : r₁.vsrc lane (.vgpr data) = b lane := by
      refine Eq.trans ?_ (valid lane).2
      exact congrArg (·[lane]) (keeps₁.1 data (by simp; omega))
    simp only [Bool.false_eq_true, ite_false, first, second, ElementOp.exact] at exact_
    change value = (Exact.add (element.value _ 0) (element.value _ 0)).round F64.rounded at exact_
    rw [← exact_]
    have part : (r₂.vgpr (temp + 1))[lane] = low lane := writes.active lane on₁
    have lowHalf : half ((r₃.vgpr (temp + 13))[lane] >>> at_ lane) false = half (low lane) false := by
      apply BitVec.eq_of_getLsbD_eq
      intro i inside
      simp only [half, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, inside, decide_true, Bool.true_and, Bool.false_eq_true,
        ite_false, Nat.zero_add]
      rw [bits i inside, part]
    rcases short with rfl | rfl <;> simp only [Element.Holds, lowHalf] at holds ⊢ <;> exact holds
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member
    rw [mem_block]
    omega
  · simpa using member

end AMDGPU.Lowering.Rows
