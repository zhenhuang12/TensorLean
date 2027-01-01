import AMDGPU.Lowering.Instr.ConvertOnceSpec
import AMDGPU.Lowering.Instr.RoundOnce

/-! Proofs for the forms of `cvt` in `ConvertOnceSpec`. -/

namespace AMDGPU.Lowering.Rows

open Spec.Numerics Rounding
open F32 (signed)

/-- `narrowOnce` after code that puts the number of each lane in `temp`. -/
theorem narrow_after {code : List Instr} {target : Target} {result : Element} {dst temp p : Nat} {r r₁ : Regs}
    {exact : Fin 64 → Value} {vregs sregs : List Nat} (wide : result ≠ .f64) (free : p + 4 ≤ execReg)
    (apart : dst < temp ∨ temp + 12 ≤ dst) (run : Run code r r₁) (keeps : Keeps r r₁ vregs sregs)
    (inside : ∀ index ∈ vregs, temp ≤ index ∧ index < temp + 12) (masks : ∀ index ∈ sregs, p ≤ index ∧ index < p + 4)
    (value : ∀ lane : Fin 64, r.exec[lane] = true → pairValue r₁ temp lane = exact lane) :
    TypedResult (code ++ narrowOnce target result dst temp p) r dst ((List.range 12).map (temp + ·)) ((List.range 4).map (p + ·))
      fun lane word => result.HoldsOnce (exact lane) word := by
  obtain ⟨r₂, word, run₂, writes, holds, keeps₂⟩ := narrow_once_expected target result dst temp p r₁ wide free apart
  have exec : r₁.exec = r.exec := keeps.sameExec fun index member => by have := masks index member; omega
  refine ⟨r₂, word, run.append run₂, fun lane => ?_, fun lane on => ?_, (keeps.append keeps₂).mono ?_ ?_⟩
  · rw [writes lane, exec, keeps.1 dst fun member => by have := inside dst member; omega]
  · have := holds lane (by rw [exec]; exact on)
    change result.HoldsOnce (exact lane) (word lane)
    rw [← value lane on]
    exact this
  · intro index member
    simp only [List.mem_append, List.mem_cons, mem_block] at member ⊢
    rcases member with member | member
    · have := inside index member; omega
    · exact member
  · intro index member
    rw [List.mem_append] at member
    rcases member with member | member
    · rw [mem_block]; exact masks index member
    · exact member

theorem from_double_expected : FromDoubleExpected := by
  intro target result dst a temp p r wide free left apart
  let steps : List LaneStep := [
    .one (.vop1 .mov temp (.vgpr a)) temp fun view => view.word a,
    .one (.vop1 .mov (temp + 1) (.vgpr (a + 1))) (temp + 1) fun view => view.word (a + 1)]
  obtain ⟨r₁, run, active, -, keeps⟩ := lanes_plain steps (by
    simp only [steps, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩) rfl r
  refine narrow_after wide free apart run keeps (fun index member => ?_) (fun index member => ?_) fun lane on => ?_
  · simp only [steps, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, LaneStep.words, List.mem_cons,
      List.not_mem_nil, or_false] at member
    omega
  · simp [steps, LaneStep.pairs] at member
  · have value := congrArg (fun view => F64.decode (view.pair temp)) (active lane on)
    refine value.trans ?_
    have away : a + 1 ≠ temp := by omega
    simp only [steps, runLanes, List.foldl, LaneStep.apply, LaneView.pair, away, ite_true, ite_false, Nat.left_eq_add, one_ne_zero]
    rfl

/-! ### Integers in binary64 -/

theorem rounded_integer (z : ℤ) (exact : F64.Exactly z) : F64.rounded (z : ℚ) false = integerValue z := by
  obtain ⟨s, m, value, same⟩ := exact false
  unfold integerValue
  by_cases zero : z = 0
  · subst zero
    simp [F64.rounded]
  have nonzero : (z : ℚ) ≠ 0 := by exact_mod_cast zero
  have sign : decide ((z : ℚ) < 0) = decide (z < 0) := decide_eq_decide.mpr (by exact_mod_cast Iff.rfl)
  rw [F64.rounded, ite_eq_right nonzero] at value ⊢
  split_ifs at value ⊢ with large
  have parts := Value.finite.inj value
  rw [sign] at parts ⊢
  congr 1
  rw [parts.2, ← same, ← parts.1]
  have nonneg : 0 ≤ m := parts.2 ▸ abs_nonneg _
  cases decide (z < 0) <;> simp [signed, abs_of_nonneg nonneg]

theorem decode_integer (signed_ : Bool) (word : Word) :
    F64.decode (F64.ofInt signed_ word) = integerValue (if signed_ then word.toInt else word.toNat) := by
  refine (F64.decode_ofExact _ _).trans (rounded_integer _ (F64.exactly_integer _ ?_))
  have := word.isLt
  have := toInt_cases word
  rw [abs_le]
  cases signed_ <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> split_ifs at this <;> constructor <;> omega

theorem shifted_read (width : ShortWidth) (signed_ : Bool) (word : Word) :
    let above := BitVec.ofNat 32 (32 - width.bits)
    let wide := (if signed_ then VOp2.ashrrev else .lshrrev).eval above (VOp2.lshlrev.eval above word)
    (if signed_ then wide.toInt else wide.toNat : ℤ) = width.read signed_ word := by
  intro above wide
  have amount : above.toNat % 32 = 32 - width.bits ∧ above.toNat = 32 - width.bits := by cases width <;> decide
  have left : (word <<< (32 - width.bits)).toNat = word.toNat * 2 ^ (32 - width.bits) % 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have small := word.isLt
  cases signed_ with
  | false =>
    have value : wide = (word <<< (32 - width.bits)) >>> (32 - width.bits) := by
      change (word <<< (above.toNat % 32)) >>> (above.toNat % 32) = _
      rw [amount.1]
    simp only [Bool.false_eq_true, ite_false, value, BitVec.toNat_ushiftRight, left, Nat.shiftRight_eq_div_pow, ShortWidth.read,
      false_and]
    cases width <;> simp only [ShortWidth.bits] <;> norm_num <;> omega
  | true =>
    have value : wide = (word <<< (32 - width.bits)).sshiftRight (32 - width.bits) := by
      change (word <<< (above.toNat % 32)).sshiftRight (above.toNat % 32) = _
      rw [amount.1]
    have cases_ := toInt_cases (word <<< (32 - width.bits))
    rw [left] at cases_
    simp only [ite_true, value, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, ShortWidth.read, true_and]
    generalize (word <<< (32 - width.bits)).toInt = shifted at cases_ ⊢
    cases width <;> simp only [ShortWidth.bits] at cases_ ⊢ <;> norm_num at cases_ ⊢ <;> split_ifs at cases_ ⊢ <;> omega

theorem from_short_expected : FromShortExpected := by
  intro target width signed_ result dst a temp p r wide free apart
  let above : Word := BitVec.ofNat 32 (32 - width.bits)
  let extend : VOp2 := if signed_ then .ashrrev else .lshrrev
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r) (instr := .vop2 .lshlrev (temp + 2) (.scalar (.lit above)) a)
    (value := fun lane => VOp2.lshlrev.eval above (r.vsrc lane a)) fun _ => rfl
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
    (instr := .vop2 extend (temp + 2) (.scalar (.lit above)) (.vgpr (temp + 2)))
    (value := fun lane => extend.eval above (r₁.vgpr (temp + 2))[lane]) fun _ => rfl
  obtain ⟨r₃, run₃, low, high, keeps₃⟩ := pair_step (r := r₂) (instr := .cvtF64Int signed_ temp (.vgpr (temp + 2)))
    (value := fun lane => F64.ofInt signed_ (r₂.vgpr (temp + 2))[lane]) fun _ => rfl
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  refine narrow_after (code := [_, _, _]) wide free apart (run₁.append (run₂.append run₃)) ((keeps₁.append keeps₂).append keeps₃)
    (fun index member => ?_) (fun index member => ?_) fun lane on => ?_
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    omega
  · simp at member
  · rw [pairValue_written low high (by rw [e₂]; exact on), decode_integer, writes₂.active lane (by rw [e₁]; exact on),
      writes₁.active lane on]
    exact congrArg integerValue (shifted_read width signed_ (r.vsrc lane a))

/-! ### 64-bit integers -/

/-- The word has the integer, or 53 bits and the side of the integer to every multiple of `2 ^ 12`. -/
theorem sticky_low (signed_ : Bool) (high low : Word) :
    let n := readWide signed_ (high ++ low)
    let m := readWide signed_ (high ++ stickyLow signed_ high low)
    |m| ≤ 2 ^ 64 ∧ (m = n ∧ |n| ≤ 2 ^ 53 ∨ 2 ^ 52 ≤ |n| ∧ 2 ^ 52 ≤ |m| ∧ m % 2 ^ 11 = 0 ∧ (n < 0 ↔ m < 0) ∧
      ∀ j : ℤ, (2 ^ 12 * j ≤ n ↔ 2 ^ 12 * j ≤ m) ∧ (n ≤ 2 ^ 12 * j ↔ m ≤ 2 ^ 12 * j)) := by
  intro n m
  have join (l : Word) : (high ++ l).toNat = high.toNat * 2 ^ 32 + l.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt l.isLt, Nat.shiftLeft_eq]
  have value (l : Word) : readWide signed_ (high ++ l) =
      (if signed_ ∧ 2 ^ 31 ≤ high.toNat then (high.toNat : ℤ) - 2 ^ 32 else (high.toNat : ℤ)) * 2 ^ 32 + l.toNat := by
    have := l.isLt
    have := high.isLt
    rw [readWide, BitVec.toInt_eq_toNat_cond, join]
    cases signed_ <;> simp only [ite_true, Bool.false_eq_true, ite_false, true_and, false_and] <;> (try split_ifs) <;>
      push_cast <;> omega
  have hs := high.isLt
  have ls := low.isLt
  have word : (stickyLow signed_ high low).toNat =
      if (if signed_ then 2 ^ 21 ≤ (2 ^ 20 + high.toNat) % 2 ^ 32 else 2 ^ 20 ≤ high.toNat) then
        low.toNat / 2 ^ 12 * 2 ^ 12 + (if low.toNat % 2 ^ 12 = 0 then 0 else 2 ^ 11) else low.toNat := by
    have rest : ((0xfff : Word) &&& low).toNat = low.toNat % 2 ^ 12 := by
      rw [BitVec.toNat_and, Nat.and_comm]
      exact Nat.and_two_pow_sub_one_eq_mod low.toNat 12
    have bit : (VOp2.minU32.eval 1 (0xfff &&& low)).toNat = if low.toNat % 2 ^ 12 = 0 then 0 else 1 := by
      change (if _ then _ else _ : Word).toNat = _
      simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq, rest, show (1 : Word).toNat = 1 from rfl]
      split_ifs <;> simp only [rest, show (1 : Word).toNat = 1 from rfl] <;> omega
    have last : (VOp2.lshlrev.eval 11 (VOp2.minU32.eval 1 (0xfff &&& low))).toNat =
        if low.toNat % 2 ^ 12 = 0 then 0 else 2 ^ 11 := by
      change ((VOp2.minU32.eval 1 (0xfff &&& low)) <<< 11).toNat = _
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bit]
      split_ifs <;> norm_num
    have kept : (VOp2.lshlrev.eval 12 (VOp2.lshrrev.eval 12 low)).toNat = low.toNat / 2 ^ 12 * 2 ^ 12 := by
      change ((low >>> 12) <<< 12).toNat = _
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
    have join' : (VOp2.lshlrev.eval 12 (VOp2.lshrrev.eval 12 low) ||| VOp2.lshlrev.eval 11 (VOp2.minU32.eval 1 (0xfff &&& low))).toNat =
        low.toNat / 2 ^ 12 * 2 ^ 12 + (if low.toNat % 2 ^ 12 = 0 then 0 else 2 ^ 11) := by
      rw [BitVec.toNat_or, last, kept, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt (by split_ifs <;> norm_num)]
    have large : (VOp2.lshrrev.eval (if signed_ then 21 else 20) ((if signed_ then 0x100000 else 0) + high) ≠ 0) ↔
        (if signed_ then 2 ^ 21 ≤ (2 ^ 20 + high.toNat) % 2 ^ 32 else 2 ^ 20 ≤ high.toNat) := by
      rw [ne_eq, ← BitVec.toNat_inj]
      cases signed_
      · change ¬((0 + high) >>> 20).toNat = 0 ↔ 2 ^ 20 ≤ high.toNat
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, show (0 : Word).toNat = 0 from rfl]
        omega
      · change ¬(((0x100000 : Word) + high) >>> 21).toNat = 0 ↔ 2 ^ 21 ≤ (2 ^ 20 + high.toNat) % 2 ^ 32
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, show (0x100000 : Word).toNat = 2 ^ 20 from rfl]
        omega
    rw [stickyLow]
    simp only [large]
    by_cases big : if signed_ then 2 ^ 21 ≤ (2 ^ 20 + high.toNat) % 2 ^ 32 else 2 ^ 20 ≤ high.toNat
    · rw [ite_eq_left big, ite_eq_left big]
      exact join'
    · rw [ite_eq_right big, ite_eq_right big]
  have first : n = _ := value low
  have second : m = _ := value (stickyLow signed_ high low)
  rw [word] at second
  clear_value n m
  generalize high.toNat = h at *
  generalize low.toNat = l at *
  have split : l = l / 2 ^ 12 * 2 ^ 12 + l % 2 ^ 12 := by omega
  have small : l % 2 ^ 12 < 2 ^ 12 := by omega
  have quotient : l / 2 ^ 12 < 2 ^ 20 := by omega
  generalize l / 2 ^ 12 = q at *
  generalize l % 2 ^ 12 = t at *
  subst split
  cases signed_ <;> simp only [ite_true, Bool.false_eq_true, ite_false, true_and, false_and] at first second <;>
    split_ifs at first second <;> push_cast at first second <;>
    (refine ⟨by rw [abs_le]; constructor <;> omega, ?_⟩) <;>
    first
      | (left; refine ⟨by omega, ?_⟩; rw [abs_le]; constructor <;> omega)
      | (right
         refine ⟨le_abs.mpr (by omega), le_abs.mpr (by omega), by omega, by omega, fun j => ⟨by omega, by omega⟩⟩)

/-- Two integers on the same side of the multiples of `2 ^ 12` round to the same value of every format. -/
theorem same_rounding {n m : ℤ} (hn : 2 ^ 52 ≤ |n|) (hm : 2 ^ 52 ≤ |m|) (sign : n < 0 ↔ m < 0)
    (sides : ∀ j : ℤ, (2 ^ 12 * j ≤ n ↔ 2 ^ 12 * j ≤ m) ∧ (n ≤ 2 ^ 12 * j ↔ m ≤ 2 ^ 12 * j)) {p : ℕ} {emin : ℤ} (some_ : 0 < p)
    (bits : p ≤ 24) : roundTo p emin |(n : ℚ)| = roundTo p emin |(m : ℚ)| := by
  have positive (z : ℤ) (h : 2 ^ 52 ≤ |z|) : 0 < |(z : ℚ)| := by
    have : 0 < |z| := lt_of_lt_of_le (by norm_num) h
    exact_mod_cast this
  refine round_cell some_ (positive n hn) (positive m hm) fun c k short _ => ?_
  have count : (c : ℚ) ≤ 2 ^ (25 : ℤ) := by
    have : c ≤ 2 ^ 25 := short.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast this
  rcases lt_or_ge k 12 with fine | coarse
  · have low (z : ℤ) (h : 2 ^ 52 ≤ |z|) : (c : ℚ) * 2 ^ k < |(z : ℚ)| := by
      have size : (2 ^ 52 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast h
      refine lt_of_lt_of_le ?_ size
      calc (c : ℚ) * 2 ^ k ≤ 2 ^ (25 : ℤ) * 2 ^ (11 : ℤ) :=
            mul_le_mul count (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
        _ < 2 ^ 52 := by norm_num
    exact ⟨iff_of_true (low n hn).le (low m hm).le, iff_of_false (not_le.mpr (low n hn)) (not_le.mpr (low m hm))⟩
  · obtain ⟨j, multiple⟩ : ∃ j : ℤ, (c : ℚ) * 2 ^ k = ((2 ^ 12 * j : ℤ) : ℚ) := by
      refine ⟨c * 2 ^ (k - 12).toNat, ?_⟩
      rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, mul_left_comm, ← zpow_natCast (2 : ℚ) (k - 12).toNat, Int.toNat_of_nonneg (by omega),
        ← zpow_natCast (2 : ℚ) 12, ← zpow_add₀ two_ne_zero]
      congr 2; push_cast; ring
    rw [multiple]
    have here := sides j
    have there := sides (-j)
    have goal : (2 ^ 12 * j ≤ |n| ↔ 2 ^ 12 * j ≤ |m|) ∧ (|n| ≤ 2 ^ 12 * j ↔ |m| ≤ 2 ^ 12 * j) := by
      by_cases negative : n < 0
      · rw [abs_of_neg negative, abs_of_neg (sign.mp negative)]
        omega
      · rw [abs_of_nonneg (not_lt.mp negative), abs_of_nonneg (not_lt.mp (mt sign.mpr negative))]
        exact here
    exact ⟨by exact_mod_cast goal.1, by exact_mod_cast goal.2⟩

theorem holds_same {n m : ℤ} (hn : 2 ^ 52 ≤ |n|) (hm : 2 ^ 52 ≤ |m|) (sign : n < 0 ↔ m < 0)
    (sides : ∀ j : ℤ, (2 ^ 12 * j ≤ n ↔ 2 ^ 12 * j ≤ m) ∧ (n ≤ 2 ^ 12 * j ↔ m ≤ 2 ^ 12 * j)) (result : Element) {value : Word}
    (holds : result.HoldsOnce (integerValue m) value) : result.HoldsOnce (integerValue n) value := by
  have signs : decide (m < 0) = decide (n < 0) := decide_eq_decide.mpr sign.symm
  have single : F32.rounded (signed (decide (n < 0)) |(n : ℚ)|) (decide (n < 0)) =
      F32.rounded (signed (decide (m < 0)) |(m : ℚ)|) (decide (m < 0)) := by
    have same (z : ℤ) : signed (decide (z < 0)) |(z : ℚ)| = z := by
      by_cases negative : z < 0
      · have : (z : ℚ) < 0 := by exact_mod_cast negative
        simp [signed, negative, abs_of_neg this]
      · have : (0 : ℚ) ≤ z := by exact_mod_cast not_lt.mp negative
        simp [signed, negative, abs_of_nonneg this]
    have nonzero (z : ℤ) (h : 2 ^ 52 ≤ |z|) : (z : ℚ) ≠ 0 := by
      intro zero
      have : z = 0 := by exact_mod_cast zero
      subst this
      norm_num at h
    have magnitude : |FloatFormat.fp32.round (n : ℚ)| = |FloatFormat.fp32.round (m : ℚ)| := by
      change |roundTo 24 (-126) (n : ℚ)| = |roundTo 24 (-126) (m : ℚ)|
      rw [abs_roundTo, abs_roundTo]
      exact same_rounding hn hm sign sides (by norm_num) le_rfl
    have cast (z : ℤ) : decide ((z : ℚ) < 0) = decide (z < 0) := decide_eq_decide.mpr (by exact_mod_cast Iff.rfl)
    have fits : F32.NoOverflow (n : ℚ) ↔ F32.NoOverflow (m : ℚ) := by
      rw [F32.noOverflow_expected, F32.noOverflow_expected, magnitude]
    rw [same, same]
    simp only [F32.rounded, nonzero n hn, nonzero m hm, ite_false, magnitude, cast, signs, fits]
  have half16 : F16.roundValue (integerValue n) = F16.roundValue (integerValue m) := by
    have : FloatFormat.fp16.round |(n : ℚ)| = FloatFormat.fp16.round |(m : ℚ)| := by
      change roundTo 11 (-14) _ = roundTo 11 (-14) _
      exact same_rounding (p := 11) (emin := -14) hn hm sign sides (by norm_num) (by norm_num)
    simp only [integerValue, F16.roundValue, F16.rounded, this, signs]
  have brain : F32.roundBf16 (integerValue n) = F32.roundBf16 (integerValue m) := by
    have : FloatFormat.bf16.round |(n : ℚ)| = FloatFormat.bf16.round |(m : ℚ)| := by
      change roundTo 8 (-126) _ = roundTo 8 (-126) _
      exact same_rounding (p := 8) (emin := -126) hn hm sign sides (by norm_num) (by norm_num)
    simp only [integerValue, F32.roundBf16, this, signs]
  cases result with
  | f16 => exact holds.trans half16.symm
  | bf16 => exact holds.trans brain.symm
  | f32 | f64 =>
    change F32.decode value = F32.rounded _ _ at holds
    change F32.decode value = F32.rounded _ _
    exact holds.trans single.symm

/-- The sum of the two words rounds once. -/
theorem of_pair_value (target : Target) (signed_ : Bool) (high low : Word) :
    F64.decode (ofPair target signed_ high low) = F64.rounded ((readWide signed_ (high ++ low) : ℤ) : ℚ) false := by
  have join : (high ++ low).toNat = high.toNat * 2 ^ 32 + low.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq]
  have small := low.isLt
  have large := high.isLt
  have range := toInt_cases high
  have first := F64.ofInt_number signed_ high
  have second := decode_integer false low
  simp only [Bool.false_eq_true, ite_false] at second
  generalize wide : (if signed_ then high.toInt else high.toNat : ℤ) = top at first
  have bound : |top| ≤ 2 ^ 32 := by
    rw [abs_le, ← wide]
    cases signed_ <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> split_ifs at range <;> constructor <;> omega
  have total : readWide signed_ (high ++ low) = top * 2 ^ 32 + low.toNat := by
    rw [readWide, ← wide, BitVec.toInt_eq_toNat_cond, join]
    cases signed_ <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> split_ifs at range ⊢ <;> push_cast <;> omega
  have power : (32 : Word).toInt = 32 := by decide
  have scaled : F64.number? (F64.ldexp target (F64.ofInt signed_ high) 32) = some ((top : ℚ) * 2 ^ (32 : ℤ)) := by
    obtain ⟨s, m, value, same⟩ := F64.number_finite first
    have eval := F64.decode_ldexp target (F64.ofInt signed_ high) 32
    rw [value, power] at eval
    simp only [← same] at eval
    exact F64.number_rounded eval (F64.exactly_scaled top 32 (bound.trans (by norm_num)) (by norm_num) (by norm_num))
  obtain ⟨s, m, valueH, sameH⟩ := F64.number_finite scaled
  have sum := F64.double_expected.1 target (F64.ldexp target (F64.ofInt signed_ high) 32) (F64.ofInt false low) 0
  rw [valueH, second] at sum
  have plain : ¬((low.toNat : ℤ) < 0) := by omega
  simp only [integerValue, Exact.add, Exact.round, ← sameH, plain, decide_false, Bool.and_false] at sum
  refine sum.trans (congrArg (F64.rounded · false) ?_)
  rw [total]
  have : (0 : ℚ) ≤ (low.toNat : ℤ) := by exact_mod_cast Nat.zero_le _
  simp only [signed, Bool.false_eq_true, ite_false, abs_of_nonneg this]
  push_cast
  norm_num

/-- The word of `stickyLow` makes the sum exact. -/
theorem sticky_value (target : Target) (signed_ : Bool) (high low : Word) (result : Element) {value : Word}
    (holds : result.HoldsOnce (F64.decode (ofPair target signed_ high (stickyLow signed_ high low))) value) :
    result.HoldsOnce (integerValue (readWide signed_ (high ++ low))) value := by
  obtain ⟨size, cases_⟩ := sticky_low signed_ high low
  rw [of_pair_value] at holds
  rcases cases_ with ⟨same, small⟩ | ⟨hn, hm, multiple, sign, sides⟩
  · rw [same, rounded_integer _ (F64.exactly_integer _ small)] at holds
    exact holds
  · refine holds_same hn hm sign sides result ?_
    have exact : F64.Exactly ((readWide signed_ (high ++ stickyLow signed_ high low) : ℤ) : ℚ) := by
      generalize readWide signed_ (high ++ stickyLow signed_ high low) = m at size multiple
      have form : (m : ℚ) = ((m / 2 ^ 11 : ℤ) : ℚ) * 2 ^ (11 : ℤ) := by
        have : m = m / 2 ^ 11 * 2 ^ 11 := by omega
        nth_rw 1 [this]
        push_cast
        norm_num
      rw [form]
      refine F64.exactly_scaled _ 11 ?_ (by norm_num) (by norm_num)
      rw [abs_le] at size ⊢
      omega
    rw [rounded_integer _ exact] at holds
    exact holds

def wideSteps (signed_ : Bool) (a temp p : Nat) : List LaneStep :=
  let lit (word : Word) : VSrc := .scalar (.lit word)
  [
    .one (.vop2 .and (temp + 4) (lit 0xfff) (.vgpr a)) (temp + 4) fun view => 0xfff &&& view.word a,
    .one (.vop2 .minU32 (temp + 4) (lit 1) (.vgpr (temp + 4))) (temp + 4) fun view => VOp2.minU32.eval 1 (view.word (temp + 4)),
    .one (.vop2 .lshlrev (temp + 4) (lit 11) (.vgpr (temp + 4))) (temp + 4) fun view => VOp2.lshlrev.eval 11 (view.word (temp + 4)),
    .one (.vop2 .lshrrev (temp + 5) (lit 12) (.vgpr a)) (temp + 5) fun view => VOp2.lshrrev.eval 12 (view.word a),
    .one (.vop2 .lshlrev (temp + 5) (lit 12) (.vgpr (temp + 5))) (temp + 5) fun view => VOp2.lshlrev.eval 12 (view.word (temp + 5)),
    .one (.vop2 .or (temp + 4) (.vgpr (temp + 5)) (.vgpr (temp + 4))) (temp + 4)
      fun view => view.word (temp + 5) ||| view.word (temp + 4),
    .one (.vop2 .addU32 (temp + 5) (lit (if signed_ then 0x100000 else 0)) (.vgpr (a + 1))) (temp + 5)
      fun view => (if signed_ then 0x100000 else 0) + view.word (a + 1),
    .one (.vop2 .lshrrev (temp + 5) (lit (if signed_ then 21 else 20)) (.vgpr (temp + 5))) (temp + 5)
      fun view => VOp2.lshrrev.eval (if signed_ then 21 else 20) (view.word (temp + 5)),
    .flag (.vcmp (.u32 .ne) p (lit 0) (.vgpr (temp + 5))) p fun view => (VCmp.u32 .ne).eval 0 (view.word (temp + 5)),
    .one (.vcndmask (temp + 2) (.vgpr a) (.vgpr (temp + 4)) p) (temp + 2)
      fun view => if view.bit p then view.word (temp + 4) else view.word a,
    .one (.vop1 .mov (temp + 3) (.vgpr (a + 1))) (temp + 3) fun view => view.word (a + 1)]

def sumSteps (target : Target) (signed_ : Bool) (temp : Nat) : List LaneStep :=
  [
    .two (.cvtF64Int signed_ (temp + 6) (.vgpr (temp + 3))) (temp + 6) fun view => F64.ofInt signed_ (view.word (temp + 3)),
    .two (.cvtF64Int false (temp + 4) (.vgpr (temp + 2))) (temp + 4) fun view => F64.ofInt false (view.word (temp + 2)),
    .two (.f64Ldexp target (temp + 6) (doubleRegister (temp + 6)) (.scalar (.lit 32))) (temp + 6)
      fun view => F64.ldexp target (view.pair (temp + 6)) 32,
    .two (.f64 target .add temp (doubleRegister (temp + 6)) (doubleRegister (temp + 4)) (doubleLiteral 0)) temp
      fun view => F64Op.add.eval target (view.pair (temp + 6)) (view.pair (temp + 4)) 0]

theorem sticky_words (signed_ : Bool) (a temp p : Nat) (r : Regs) (free : p + 4 ≤ execReg) (left : a + 2 ≤ temp) :
    ∃ r₁, Run ((wideSteps signed_ a temp p).map LaneStep.instr) r r₁ ∧ (∀ lane : Fin 64, r.exec[lane] = true →
      (r₁.vgpr (temp + 2))[lane] = stickyLow signed_ (r.vgpr (a + 1))[lane] (r.vgpr a)[lane] ∧
      (r₁.vgpr (temp + 3))[lane] = (r.vgpr (a + 1))[lane]) ∧
      Keeps r r₁ [temp + 2, temp + 3, temp + 4, temp + 5] [p, p + 1] := by
  have bit (r : Regs) (lane : Fin 64) : (viewOf r [p] lane).bit p = r.mask p lane := by simp [viewOf]
  obtain ⟨r₁, run₁, active, -, keeps₁⟩ := lanes_run [p] ⟨by simp; omega, by simp⟩ (wideSteps signed_ a temp p) (by
    simp only [wideSteps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LaneStep.pairs, false_imp_iff,
      implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, select_valid _ _ _ _ _ (fun r lane => ?_), ?_⟩
    all_goals first
      | exact fun _ _ => rfl
      | (rw [bit]; rfl)) r
  have away (k : Nat) : a ≠ temp + k ∧ a + 1 ≠ temp + k := by omega
  refine ⟨r₁, run₁, fun lane on => ⟨?_, ?_⟩, keeps₁.mono (fun index member => ?_) (fun index member => ?_)⟩
  · refine (congrArg (fun view => view.word (temp + 2)) (active lane on)).trans ?_
    have compare (x : Word) : (VCmp.u32 .ne).eval 0 x = true ↔ x ≠ 0 := by
      change (0 != x) = true ↔ _
      rw [bne_iff_ne]
      exact ne_comm
    simp only [wideSteps, runLanes, List.foldl, LaneStep.apply, away, ite_true, ite_false, Nat.add_left_cancel_iff,
      Nat.reduceEqDiff, compare]
    rfl
  · refine (congrArg (fun view => view.word (temp + 3)) (active lane on)).trans ?_
    simp only [wideSteps, runLanes, List.foldl, LaneStep.apply, away, ite_true, ite_false, Nat.add_left_cancel_iff,
      Nat.reduceEqDiff]
    rfl
  · simp only [wideSteps, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, LaneStep.words,
      List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    omega
  · simpa [wideSteps, LaneStep.pairs] using member

theorem wide_sum (target : Target) (signed_ : Bool) (temp : Nat) (r : Regs) :
    ∃ r₁, Run ((sumSteps target signed_ temp).map LaneStep.instr) r r₁ ∧ (∀ lane : Fin 64, r.exec[lane] = true →
      pairValue r₁ temp lane = F64.decode (ofPair target signed_ (r.vgpr (temp + 3))[lane] (r.vgpr (temp + 2))[lane])) ∧
      Keeps r r₁ [temp, temp + 1, temp + 4, temp + 5, temp + 6, temp + 7] [] := by
  obtain ⟨r₁, run, active, -, keeps⟩ := lanes_plain (sumSteps target signed_ temp) (by
    simp only [sumSteps, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) rfl r
  refine ⟨r₁, run, fun lane on => ?_, keeps.mono (fun index member => ?_) (fun index member => ?_)⟩
  · change F64.decode ((viewOf r₁ [] lane).pair temp) = _
    rw [active lane on]
    simp only [sumSteps, runLanes, List.foldl, LaneStep.apply, LaneView.pair, ite_true, ite_false, Nat.add_assoc, Nat.reduceAdd,
      Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.left_eq_add, one_ne_zero, pair_code]
    rfl
  · simp only [sumSteps, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, LaneStep.words,
      List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    omega
  · simp [sumSteps, LaneStep.pairs] at member

theorem from_wide_expected : FromWideExpected := by
  intro target signed_ result dst a temp p r wide free left apart
  obtain ⟨r₁, run₁, words, keeps₁⟩ := sticky_words signed_ a temp p r free left
  obtain ⟨r₂, run₂, value, keeps₂⟩ := wide_sum target signed_ temp r₁
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec fun index member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    omega
  obtain ⟨r₃, word, run₃, writes, holds, keeps₃⟩ := narrow_after (target := target) (result := result) wide free apart
    (run₁.append run₂) (keeps₁.append keeps₂)
    (fun index member => by simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member; omega)
    (fun index member => by simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member; omega)
    fun lane on => value lane (by rw [e₁]; exact on)
  refine ⟨r₃, word, ?_, writes, fun lane on => ?_, keeps₃⟩
  · rw [List.append_assoc] at run₃
    exact run₃
  · have here := holds lane on
    beta_reduce at here
    rw [(words lane on).1, (words lane on).2] at here
    exact sticky_value target signed_ _ _ result here

/-! ### Integers from floats -/

theorem double_to_short_expected : DoubleToShortExpected := by
  intro target mode width signed_ dst a temp r apart
  let below : Word := BitVec.ofInt 32 (width.low signed_)
  let above : Word := BitVec.ofInt 32 (width.high signed_)
  let least : VOp2 := if signed_ then .minI32 else .minU32
  let most : VOp2 := if signed_ then .maxI32 else .maxU32
  let steps : List LaneStep := [
    .two (.f64 target mode.opcode64 temp (doubleRegister a) (doubleLiteral 0) (doubleLiteral 0)) temp
      fun view => mode.opcode64.eval target (view.pair a) 0 0,
    .one (.cvtIntF64 signed_ temp (doubleRegister temp)) temp fun view => F64.toInt signed_ (view.pair temp),
    .one (.vop2 least temp (.scalar (.lit above)) (.vgpr temp)) temp fun view => least.eval above (view.word temp),
    .one (.vop2 most dst (.scalar (.lit below)) (.vgpr temp)) dst fun view => most.eval below (view.word temp)]
  obtain ⟨r', run⟩ := lanes_plain steps (by
    simp only [steps, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) rfl r
  refine run.typed rfl (by simp [steps, LaneStep.words]) fun lane => ?_
  have value : (runLanes steps (viewOf r [] lane)).word dst =
      most.eval below (least.eval above (F64.toInt signed_ (mode.opcode64.eval target (r.vsrc64 lane (.vgpr a)) 0 0))) := by
    simp only [steps, runLanes, List.foldl, LaneStep.apply, LaneView.pair, ite_true, Nat.left_eq_add, one_ne_zero, ite_false,
      pair_code]
    rfl
  rw [value]
  generalize r.vsrc64 lane (.vgpr a) = operand
  have eval := F64.decode_integral target mode operand 0 0
  rw [F64.toInt_eq]
  have outer := clamp_word width signed_
  have bounds (z : ℤ) : max (integerLow signed_ 32) (min (integerHigh signed_ 32) z) =
      max (if signed_ then -2 ^ 31 else 0) (min (if signed_ then 2 ^ 31 - 1 else 2 ^ 32 - 1) z) := by cases signed_ <;> rfl
  refine ⟨fun x h => ⟨mode.round x, round_takes mode x, ?_⟩, fun negative h => ?_, fun h => ?_⟩
  · rw [F64.toInteger_number _ _ (F64.integral_number target mode h), bounds]
    exact outer (mode.round x)
  · rw [h] at eval
    simp only [F64.toInteger, eval, least, most, above, below]
    cases width <;> cases signed_ <;> cases negative <;> decide
  · rw [h] at eval
    simp only [F64.toInteger, eval, least, most, above, below]
    cases width <;> cases signed_ <;> decide

theorem element_to_wide_expected : ElementToWideExpected := by
  intro target source mode signed_ dst low high temp r away apart
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := widen_element target source temp low high r away
  obtain ⟨r₂, word, run₂, writeLow, writeHigh, holds, keeps₂⟩ :=
    double_to_pair_expected target mode signed_ dst temp (temp + 2) r₁ (by omega)
  have exec : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have outside (index : Nat) (h : index = dst ∨ index = dst + 1) : r₁.vgpr index = r.vgpr index :=
    keeps₁.1 index (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  refine ⟨r₂, word, run₁.append run₂, fun lane => ?_, fun lane => ?_, fun lane on => ?_, (keeps₁.append keeps₂).mono ?_ (by simp)⟩
  · rw [writeLow lane, exec, outside dst (.inl rfl)]
  · rw [writeHigh lane, exec, outside (dst + 1) (.inr rfl)]
  · exact ⟨r₁.vsrc64 lane (.vgpr temp), value₁ lane on, holds lane⟩
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member ⊢
    omega

end AMDGPU.Lowering.Rows
