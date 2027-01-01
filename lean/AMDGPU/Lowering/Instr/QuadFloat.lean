import AMDGPU.Lowering.Instr.QuadFloatSpec
import AMDGPU.Lowering.Instr.ConvertOnce
import AMDGPU.Lowering.Instr.ConvertSat
import AMDGPU.Lowering.Instr.Divide

/-! Proofs for conversions between 128-bit integers and floats. -/

namespace AMDGPU.Lowering.Rows

open Spec.Numerics AMDGPU.Rounding

/-! ### Rounding with a sticky bit -/

/-- `A * 2 ^ s` plus something below `2 ^ s`. Only whether that is 0 matters for the side of every shorter number. -/
theorem same_cell {p : ℕ} {emin : ℤ} {A s a b : ℕ} (long : 2 ^ (p + 1) ≤ A) (ha : a < 2 ^ s) (hb : b < 2 ^ s)
    (zero : a = 0 ↔ b = 0) (q : ℤ) :
    SameCell p emin (((A * 2 ^ s + a : ℕ) : ℚ) * 2 ^ q) (((A * 2 ^ s + b : ℕ) : ℚ) * 2 ^ q) := by
  intro n k short _
  have move (y : ℕ) : ((n : ℚ) * 2 ^ k ≤ (y : ℚ) * 2 ^ q ↔ (n : ℚ) * 2 ^ (k - q) ≤ y) ∧
      ((y : ℚ) * 2 ^ q ≤ (n : ℚ) * 2 ^ k ↔ (y : ℚ) ≤ n * 2 ^ (k - q)) := by
    have split : (n : ℚ) * 2 ^ k = n * 2 ^ (k - q) * 2 ^ q := by rw [mul_assoc, ← zpow_add₀ two_ne_zero]; congr 2; ring
    have pos : (0 : ℚ) < 2 ^ q := by positivity
    rw [split]
    exact ⟨mul_le_mul_iff_left₀ pos, mul_le_mul_iff_left₀ pos⟩
  rw [(move _).1, (move _).2, (move _).1, (move _).2]
  generalize k - q = e
  by_cases none : a = 0
  · rw [none, zero.mp none]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have other : b ≠ 0 := mt zero.mpr none
  rcases lt_or_ge e s with fine | coarse
  · -- A multiple of a smaller power is below both.
    have below (y : ℕ) (some_ : y ≠ 0) : (n : ℚ) * 2 ^ e < ((A * 2 ^ s + y : ℕ) : ℚ) := by
      have count : (n : ℚ) ≤ A := by exact_mod_cast short.trans long
      have power : (2 : ℚ) ^ e ≤ 2 ^ s := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ (by norm_num) fine.le
      have product : (n : ℚ) * 2 ^ e ≤ A * 2 ^ s := mul_le_mul count power (by positivity) (by positivity)
      have : (0 : ℚ) < y := by exact_mod_cast Nat.pos_of_ne_zero some_
      push_cast
      linarith
    exact ⟨iff_of_true (below a none).le (below b other).le, iff_of_false (not_le.mpr (below a none)) (not_le.mpr (below b other))⟩
  · obtain ⟨d, same⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr coarse)
    have whole : (n : ℚ) * 2 ^ e = ((n * 2 ^ d * 2 ^ s : ℕ) : ℚ) := by
      rw [show e = (d : ℤ) + s by omega, zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast]
      push_cast
      ring
    rw [whole]
    have side (y : ℕ) (some_ : y ≠ 0) (small : y < 2 ^ s) : (n * 2 ^ d * 2 ^ s ≤ A * 2 ^ s + y ↔ n * 2 ^ d ≤ A) ∧
        (A * 2 ^ s + y ≤ n * 2 ^ d * 2 ^ s ↔ A + 1 ≤ n * 2 ^ d) := by
      generalize n * 2 ^ d = c
      have pos : 0 < 2 ^ s := Nat.two_pow_pos s
      refine ⟨⟨fun less => ?_, fun less => ?_⟩, ⟨fun less => ?_, fun less => ?_⟩⟩
      · by_contra more
        have := Nat.mul_le_mul_right (2 ^ s) (Nat.succ_le_of_lt (not_le.mp more))
        rw [Nat.succ_mul] at this
        omega
      · have := Nat.mul_le_mul_right (2 ^ s) less
        omega
      · by_contra more
        have := Nat.mul_le_mul_right (2 ^ s) (Nat.le_of_lt_succ (not_le.mp more))
        omega
      · have := Nat.mul_le_mul_right (2 ^ s) less
        rw [Nat.succ_mul] at this
        omega
    constructor
    · rw [Nat.cast_le, Nat.cast_le, (side a none ha).1, (side b other hb).1]
    · rw [Nat.cast_le, Nat.cast_le, (side a none ha).2, (side b other hb).2]

/-- Numbers in one cell round to the same value of every type of up to 32 bits. -/
theorem holds_cell {x y : ℚ} (hx : 0 < x) (hy : 0 < y) (cell : ∀ (p : ℕ) (emin : ℤ), p ≤ 24 → SameCell p emin x y)
    (negative : Bool) (result : Element) {value : Word} (holds : result.HoldsOnce (.finite negative y) value) :
    result.HoldsOnce (.finite negative x) value := by
  have same {p : ℕ} (emin : ℤ) (some_ : 0 < p) (bits : p ≤ 24) : roundTo p emin x = roundTo p emin y :=
    round_cell some_ hx hy (cell p emin bits)
  have single : F32.rounded (F32.signed negative x) negative = F32.rounded (F32.signed negative y) negative := by
    have nonzero (z : ℚ) (h : 0 < z) : F32.signed negative z ≠ 0 := by cases negative <;> simp [F32.signed, h.ne']
    have size (z : ℚ) (h : 0 < z) : |F32.signed negative z| = z := by cases negative <;> simp [F32.signed, abs_of_pos h]
    have sign (z : ℚ) (h : 0 < z) : decide (F32.signed negative z < 0) = negative := by
      cases negative <;> simp [F32.signed, h, h.le]
    have magnitude : |FloatFormat.fp32.round (F32.signed negative x)| = |FloatFormat.fp32.round (F32.signed negative y)| := by
      change |roundTo 24 (-126) _| = |roundTo 24 (-126) _|
      rw [abs_roundTo, abs_roundTo, size x hx, size y hy]
      exact same (-126) (by norm_num) le_rfl
    have fits : F32.NoOverflow (F32.signed negative x) ↔ F32.NoOverflow (F32.signed negative y) := by
      rw [F32.noOverflow_expected, F32.noOverflow_expected, magnitude]
    simp only [F32.rounded, nonzero x hx, nonzero y hy, ite_false, magnitude, sign x hx, sign y hy, fits]
  have half16 : FloatFormat.fp16.round x = FloatFormat.fp16.round y := by
    change roundTo 11 (-14) _ = roundTo 11 (-14) _
    exact same (-14) (by norm_num) (by norm_num)
  have brain : FloatFormat.bf16.round x = FloatFormat.bf16.round y := by
    change roundTo 8 (-126) _ = roundTo 8 (-126) _
    exact same (-126) (by norm_num) (by norm_num)
  cases result with
  | f16 =>
    refine Eq.trans holds ?_
    simp only [F16.roundValue, F16.rounded, half16]
  | bf16 =>
    refine Eq.trans holds ?_
    simp only [F32.roundBf16, brain]
  | f32 | f64 =>
    change F32.decode value = F32.rounded _ _ at holds
    change F32.decode value = F32.rounded _ _
    exact holds.trans single.symm

/-! ### The words of a shifted magnitude -/

theorem word_or_add {a b : Word} {k : Nat} (left : a.toNat % 2 ^ k = 0) (right : b.toNat < 2 ^ k) :
    (a ||| b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_or]
  have split : a.toNat = 2 ^ k * (a.toNat / 2 ^ k) := by have := Nat.div_add_mod a.toNat (2 ^ k); omega
  rw [split, ← Nat.two_pow_add_eq_or_of_lt right]

theorem min_one (a : Word) : (VOp2.minU32.eval 1 a).toNat = if a = 0 then 0 else 1 := by
  change (if _ then _ else _ : Word).toNat = _
  have one : (1 : Word).toNat = 1 := rfl
  have zero : a = 0 ↔ a.toNat = 0 := by rw [← BitVec.toNat_inj]; rfl
  simp only [BitVec.ult, decide_eq_true_eq, one, zero]
  split_ifs <;> omega

theorem bit_words (x₃ x₂ x₁ x₀ : Word) (top : x₃ ≠ 0) :
    let k := Ops.ffbhU32 x₃
    let wide := Ops.lshlrevB64 k (x₃ ++ x₂)
    let low := wide.extractLsb' 0 32 ||| VOp2.lshrrev.eval (~~~k) (VOp2.lshrrev.eval 1 x₁)
    let high := wide.extractLsb' 32 32
    let sticky := VOp2.minU32.eval 1 (VOp2.lshlrev.eval k x₁ ||| x₀)
    k.toNat ≤ 31 ∧ 2 ^ 31 ≤ high.toNat ∧ ∃ rest < 2 ^ 64, (sticky = 0 ↔ rest = 0) ∧
      (high.toNat * 2 ^ 32 + low.toNat) * 2 ^ 64 + rest =
        (x₃.toNat * 2 ^ 96 + x₂.toNat * 2 ^ 64 + x₁.toNat * 2 ^ 32 + x₀.toNat) * 2 ^ k.toNat := by
  intro k wide low high sticky
  have positive : x₃.toNat ≠ 0 := fun zero => top (BitVec.eq_of_toNat_eq zero)
  have log : x₃.toNat.log2 < 32 := (Nat.log2_lt positive).mpr x₃.isLt
  have amount : k.toNat = 31 - x₃.toNat.log2 := by
    change (Ops.ffbhU32 x₃).toNat = _
    rw [Ops.ffbhU32, Ops.find_top x₃ top, BitVec.toNat_ofNat]
    omega
  have least : 2 ^ 31 ≤ x₃.toNat * 2 ^ k.toNat := by
    have := Nat.mul_le_mul_right (2 ^ k.toNat) (Nat.log2_self_le positive)
    rwa [← pow_add, show x₃.toNat.log2 + k.toNat = 31 by omega] at this
  have most : x₃.toNat * 2 ^ k.toNat + 2 ^ k.toNat ≤ 2 ^ 32 := by
    have := Nat.mul_le_mul_right (2 ^ k.toNat) (Nat.succ_le_of_lt (Nat.lt_log2_self (n := x₃.toNat)))
    rw [← pow_add, show x₃.toNat.log2 + 1 + k.toNat = 32 by omega, Nat.succ_mul] at this
    exact this
  have small : k.toNat ≤ 31 := by omega
  have b₂ := x₂.isLt
  have b₁ := x₁.isLt
  have b₀ := x₀.isLt
  generalize size : k.toNat = n at *
  have powers : 2 ^ n * 2 ^ (32 - n) = 2 ^ 32 := by rw [← pow_add]; congr 1; omega
  have pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have pos' : 0 < 2 ^ (32 - n) := Nat.two_pow_pos _
  have join : (x₃ ++ x₂).toNat = x₃.toNat * 2 ^ 32 + x₂.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b₂, Nat.shiftLeft_eq]
  have whole : wide.toNat = (x₃.toNat * 2 ^ 32 + x₂.toNat) * 2 ^ n := by
    change ((x₃ ++ x₂) <<< (k.toNat % 64)).toNat = _
    rw [BitVec.toNat_shiftLeft, size, Nat.mod_eq_of_lt (by omega : n < 64), join, Nat.shiftLeft_eq]
    refine Nat.mod_eq_of_lt ?_
    have : x₂.toNat * 2 ^ n < 2 ^ 32 * 2 ^ n := Nat.mul_lt_mul_of_pos_right b₂ pos
    rw [Nat.add_mul, Nat.mul_right_comm]
    generalize x₃.toNat * 2 ^ n = u at *
    generalize x₂.toNat * 2 ^ n = v at *
    omega
  have lowWide : (wide.extractLsb' 0 32).toNat = x₂.toNat * 2 ^ n % 2 ^ 32 := by
    rw [BitVec.extractLsb'_toNat, whole, Nat.shiftRight_zero, Nat.add_mul, Nat.mul_right_comm]
    generalize x₃.toNat * 2 ^ n = u
    generalize x₂.toNat * 2 ^ n = v
    omega
  have highWide : high.toNat = x₃.toNat * 2 ^ n + x₂.toNat * 2 ^ n / 2 ^ 32 := by
    change (wide.extractLsb' 32 32).toNat = _
    rw [BitVec.extractLsb'_toNat, whole, Nat.shiftRight_eq_div_pow, Nat.add_mul, Nat.mul_right_comm,
      Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32), Nat.add_comm]
    refine Nat.mod_eq_of_lt ?_
    have : x₂.toNat * 2 ^ n / 2 ^ 32 < 2 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 32), Nat.mul_comm]
      exact Nat.mul_lt_mul_of_pos_left b₂ pos
    omega
  have spill : (VOp2.lshrrev.eval (~~~k) (VOp2.lshrrev.eval 1 x₁)).toNat = x₁.toNat / 2 ^ (32 - n) := by
    change ((x₁ >>> 1) >>> ((~~~k).toNat % 32)).toNat = _
    have flip : (~~~k).toNat % 32 = 31 - n := by
      rw [BitVec.toNat_not, size]
      omega
    rw [flip, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← pow_add, show 1 + (31 - n) = 32 - n by omega]
  have spillSmall : x₁.toNat / 2 ^ (32 - n) < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul pos', powers]
    exact b₁
  have lowValue : low.toNat = x₂.toNat * 2 ^ n % 2 ^ 32 + x₁.toNat / 2 ^ (32 - n) := by
    change (_ ||| _ : Word).toNat = _
    rw [word_or_add (k := n) (by
      rw [lowWide, ← powers, Nat.mod_mul_right_mod, Nat.mul_mod_left]) (by rw [spill]; exact spillSmall), lowWide, spill]
  have shifted : (VOp2.lshlrev.eval k x₁).toNat = x₁.toNat % 2 ^ (32 - n) * 2 ^ n := by
    change (x₁ <<< (k.toNat % 32)).toNat = _
    rw [size, Nat.mod_eq_of_lt (by omega : n < 32), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← powers, Nat.mul_comm (2 ^ n),
      Nat.mul_mod_mul_right]
  refine ⟨small, by rw [highWide]; omega, x₁.toNat % 2 ^ (32 - n) * 2 ^ n * 2 ^ 32 + x₀.toNat * 2 ^ n, ?_, ?_, ?_⟩
  · have first := Nat.mul_le_mul_right (2 ^ n) (Nat.succ_le_of_lt (Nat.mod_lt x₁.toNat pos'))
    rw [Nat.mul_comm (2 ^ (32 - n)), powers, Nat.succ_mul] at first
    have second := Nat.mul_lt_mul_of_pos_right b₀ pos
    nlinarith
  · have bit := min_one (VOp2.lshlrev.eval k x₁ ||| x₀)
    have none : sticky = 0 ↔ (VOp2.lshlrev.eval k x₁ ||| x₀) = 0 := by
      rw [← BitVec.toNat_inj]
      change (VOp2.minU32.eval 1 _).toNat = 0 ↔ _
      rw [bit]
      split_ifs with zero
      · exact iff_of_true rfl zero
      · exact iff_of_false (by simp) zero
    have both : (VOp2.lshlrev.eval k x₁ ||| x₀) = 0 ↔ (VOp2.lshlrev.eval k x₁).toNat = 0 ∧ x₀.toNat = 0 := by
      refine BitVec.or_eq_zero_iff.trans ?_
      rw [← BitVec.toNat_inj, ← BitVec.toNat_inj (x := x₀)]
      rfl
    rw [none, both, shifted]
    rw [Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.mul_eq_zero (m := 2 ^ 32), Nat.mul_eq_zero (n := x₀.toNat), Nat.mul_eq_zero]
    simp
  · rw [highWide, lowValue]
    have two := Nat.div_add_mod (x₂.toNat * 2 ^ n) (2 ^ 32)
    have one := Nat.div_add_mod x₁.toNat (2 ^ (32 - n))
    have one' : x₁.toNat * 2 ^ n = x₁.toNat / 2 ^ (32 - n) * 2 ^ 32 + x₁.toNat % 2 ^ (32 - n) * 2 ^ n := by
      nth_rw 1 [← one]
      rw [← powers]; ring
    generalize x₂.toNat * 2 ^ n / 2 ^ 32 = u at *
    generalize x₂.toNat * 2 ^ n % 2 ^ 32 = v at *
    generalize x₁.toNat / 2 ^ (32 - n) = c at *
    generalize x₁.toNat % 2 ^ (32 - n) * 2 ^ n = d at *
    calc _ = x₃.toNat * 2 ^ n * 2 ^ 96 + (2 ^ 32 * u + v) * 2 ^ 64 + (c * 2 ^ 32 + d) * 2 ^ 32 + x₀.toNat * 2 ^ n := by ring
      _ = _ := by rw [two, ← one']; ring

/-! ### The sum -/

theorem scaled_word (target : Target) (word power : Word) (low : -100 ≤ power.toInt) (high : power.toInt ≤ 100) :
    F64.decode (F64.ldexp target (F64.ofInt false word) power) = .finite false (word.toNat * 2 ^ power.toInt) := by
  have size : |((word.toNat : ℕ) : ℤ)| ≤ 2 ^ 53 := by have := word.isLt; rw [abs_of_nonneg (by omega)]; omega
  obtain ⟨t, n, short, fits, same⟩ : ∃ (t : Unit) (n : ℕ), n ≤ 2 ^ 53 ∧
      (n : ℚ) * 2 ^ (power.toInt + 52 - 52) ≤ F64.format.maxFinite ∧ n = word.toNat := by
    refine ⟨(), word.toNat, by have := word.isLt; omega, F64.fits_of_size ?_, rfl⟩
    have first : (word.toNat : ℚ) ≤ 2 ^ (32 : ℤ) := by exact_mod_cast word.isLt.le
    calc (word.toNat : ℚ) * 2 ^ (power.toInt + 52 - 52) ≤ 2 ^ (32 : ℤ) * 2 ^ (100 : ℤ) :=
          mul_le_mul first (F64.two_le (by omega)) (by positivity) (by positivity)
      _ ≤ _ := by rw [F64.two_join]; exact F64.two_le (by norm_num)
  have eval := F64.decode_ldexp target (F64.ofInt false word) power
  have whole := decode_integer false word
  have plain : ¬((word.toNat : ℤ) < 0) := by omega
  simp only [Bool.false_eq_true, ite_false, integerValue, plain, decide_false] at whole
  have positive : |(((word.toNat : ℕ) : ℤ) : ℚ)| = word.toNat := by rw [abs_of_nonneg (by positivity)]; push_cast; rfl
  rw [whole, positive] at eval
  have value := F64.rounded_fits false n (power.toInt + 52) short (by omega) fits
  rw [same, show power.toInt + 52 - 52 = power.toInt by ring] at value
  exact eval.trans value

theorem sum_value (target : Target) (first second p q : Word) (lowP : -100 ≤ p.toInt) (highP : p.toInt ≤ 100) (lowQ : -100 ≤ q.toInt)
    (highQ : q.toInt ≤ 100) :
    F64.decode (F64Op.add.eval target (F64.ldexp target (F64.ofInt false first) p) (F64.ldexp target (F64.ofInt false second) q) 0) =
      F64.rounded (first.toNat * 2 ^ p.toInt + second.toNat * 2 ^ q.toInt) false := by
  have sum := F64.double_expected.1 target (F64.ldexp target (F64.ofInt false first) p) (F64.ldexp target (F64.ofInt false second) q) 0
  rw [scaled_word target first p lowP highP, scaled_word target second q lowQ highQ] at sum
  exact sum

/-! ### The code -/

theorem number_four (r : Regs) (lane : Fin 64) (first : Nat) : number r lane first 4 =
    ((r.vgpr (first + 3))[lane]).toNat * 2 ^ 96 + ((r.vgpr (first + 2))[lane]).toNat * 2 ^ 64 +
      ((r.vgpr (first + 1))[lane]).toNat * 2 ^ 32 + ((r.vgpr first)[lane]).toNat := by
  simp only [number, Nat.add_assoc, Nat.reduceAdd]
  ring

theorem view_bit (r : Regs) (p : Nat) (lane : Fin 64) : (viewOf r [p] lane).bit p = r.mask p lane := by simp [viewOf]

/-- One pass over the words. -/
theorem word_shift (temp p : Nat) (r : Regs) (free : p + 4 ≤ execReg) :
    ∃ r', Run (wordShift temp p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        if (r.vgpr (temp + 15))[lane] = 0 then
          number r' lane (temp + 12) 4 = number r lane (temp + 12) 4 * 2 ^ 32 ∧
            (r'.vgpr (temp + 20))[lane] = -32 + (r.vgpr (temp + 20))[lane]
        else number r' lane (temp + 12) 4 = number r lane (temp + 12) 4 ∧ (r'.vgpr (temp + 15))[lane] ≠ 0 ∧
          (r'.vgpr (temp + 20))[lane] = (r.vgpr (temp + 20))[lane]) ∧
      Keeps r r' [temp + 12, temp + 13, temp + 14, temp + 15, temp + 20, temp + 21] [p + 2, p + 3] := by
  let q := p + 2
  let steps : List LaneStep := [
    .flag (.vcmp (.u32 .eq) q (lit 0) (.vgpr (temp + 15))) q fun view => (VCmp.u32 .eq).eval 0 (view.word (temp + 15)),
    .one (.vcndmask (temp + 15) (.vgpr (temp + 15)) (.vgpr (temp + 14)) q) (temp + 15)
      fun view => if view.bit q then view.word (temp + 14) else view.word (temp + 15),
    .one (.vcndmask (temp + 14) (.vgpr (temp + 14)) (.vgpr (temp + 13)) q) (temp + 14)
      fun view => if view.bit q then view.word (temp + 13) else view.word (temp + 14),
    .one (.vcndmask (temp + 13) (.vgpr (temp + 13)) (.vgpr (temp + 12)) q) (temp + 13)
      fun view => if view.bit q then view.word (temp + 12) else view.word (temp + 13),
    .one (.vcndmask (temp + 12) (.vgpr (temp + 12)) (lit 0) q) (temp + 12)
      fun view => if view.bit q then 0 else view.word (temp + 12),
    .one (.vop2 .addU32 (temp + 21) (lit (-32)) (.vgpr (temp + 20))) (temp + 21) fun view => -32 + view.word (temp + 20),
    .one (.vcndmask (temp + 20) (.vgpr (temp + 20)) (.vgpr (temp + 21)) q) (temp + 20)
      fun view => if view.bit q then view.word (temp + 21) else view.word (temp + 20)]
  obtain ⟨r', run, active, -, keeps⟩ := lanes_run [q] ⟨by simp [q]; omega, by simp⟩ steps (by
    simp only [steps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LaneStep.pairs, false_imp_iff,
      implies_true, and_true]
    refine ⟨?_, select_valid _ _ _ _ _ (fun r lane => ?_), select_valid _ _ _ _ _ (fun r lane => ?_),
      select_valid _ _ _ _ _ (fun r lane => ?_), select_valid _ _ _ _ _ (fun r lane => ?_), ?_,
      select_valid _ _ _ _ _ (fun r lane => ?_)⟩
    all_goals first
      | exact fun _ _ => rfl
      | (rw [view_bit]; rfl)) r
  refine ⟨r', run, fun lane on => ?_, keeps.mono (fun index member => ?_) (fun index member => ?_)⟩
  · have view := active lane on
    have word (index : Nat) : (r'.vgpr index)[lane] = (runLanes steps (viewOf r [q] lane)).word index :=
      congrArg (fun view => view.word index) view
    have compare (x : Word) : (VCmp.u32 .eq).eval 0 x = true ↔ x = 0 := by
      change (0 == x) = true ↔ _
      rw [beq_iff_eq]
      exact eq_comm
    have start (index : Nat) : (viewOf r [q] lane).word index = (r.vgpr index)[lane] := rfl
    have w₁₂ := word (temp + 12)
    have w₁₃ := word (temp + 13)
    have w₁₄ := word (temp + 14)
    have w₁₅ := word (temp + 15)
    have w₂₀ := word (temp + 20)
    simp only [steps, runLanes, List.foldl, LaneStep.apply, ite_true, ite_false, Nat.add_left_cancel_iff, Nat.reduceEqDiff,
      compare, start] at w₁₂ w₁₃ w₁₄ w₁₅ w₂₀
    rw [number_four, number_four]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    rw [w₁₂, w₁₃, w₁₄, w₁₅, w₂₀]
    split_ifs with zero
    · refine ⟨?_, rfl⟩
      rw [zero]
      rw [show (0 : Word).toNat = 0 from rfl]
      ring
    · exact ⟨rfl, zero, rfl⟩
  · simpa [steps, LaneStep.words] using by
      simp only [steps, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, LaneStep.words,
        List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      omega
  · simpa [steps, LaneStep.pairs, q] using member

/-- Three passes bring the top word of a number other than 0 into place. -/
theorem word_shifts (temp p : Nat) (r : Regs) (free : p + 4 ≤ execReg) :
    ∃ r', Run (wordShift temp p ++ wordShift temp p ++ wordShift temp p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr (temp + 20))[lane] = 0 → number r lane (temp + 12) 4 < 2 ^ 128 →
        ∃ j : Nat, j ≤ 3 ∧ number r' lane (temp + 12) 4 = number r lane (temp + 12) 4 * 2 ^ (32 * j) ∧
          (r'.vgpr (temp + 20))[lane] = BitVec.ofInt 32 (-32 * j) ∧
          ((r'.vgpr (temp + 15))[lane] ≠ 0 ∨ number r lane (temp + 12) 4 = 0)) ∧
      Keeps r r' [temp + 12, temp + 13, temp + 14, temp + 15, temp + 20, temp + 21] [p + 2, p + 3] := by
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := word_shift temp p r free
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := word_shift temp p r₁ free
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := word_shift temp p r₂ free
  have below : ∀ index ∈ [p + 2, p + 3], index < execReg := by simp; omega
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec below
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec below).trans e₁
  refine ⟨r₃, (run₁.append run₂).append run₃, fun lane on start small => ?_,
    ((keeps₁.append keeps₂).append keeps₃).mono (by simp) (by simp)⟩
  have v₁ := value₁ lane on
  have v₂ := value₂ lane (by rw [e₁]; exact on)
  have v₃ := value₃ lane (by rw [e₂]; exact on)
  have n₀ := number_four r lane (temp + 12)
  have n₁ := number_four r₁ lane (temp + 12)
  have n₂ := number_four r₂ lane (temp + 12)
  have n₃ := number_four r₃ lane (temp + 12)
  simp only [Nat.add_assoc, Nat.reduceAdd] at n₀ n₁ n₂ n₃
  have zero (w : Word) : w = 0 ↔ w.toNat = 0 := by rw [← BitVec.toNat_inj]; rfl
  have bound (q : Regs) (index : Nat) : ((q.vgpr index)[lane]).toNat < 2 ^ 32 := BitVec.isLt _
  by_cases t₀ : (r.vgpr (temp + 15))[lane] = 0
  · rw [ite_eq_left t₀] at v₁
    by_cases t₁ : (r₁.vgpr (temp + 15))[lane] = 0
    · rw [ite_eq_left t₁] at v₂
      by_cases t₂ : (r₂.vgpr (temp + 15))[lane] = 0
      · rw [ite_eq_left t₂] at v₃
        refine ⟨3, le_rfl, by rw [v₃.1, v₂.1, v₁.1]; ring, by rw [v₃.2, v₂.2, v₁.2, start]; decide, ?_⟩
        by_cases t₃ : (r₃.vgpr (temp + 15))[lane] = 0
        · right
          rw [zero] at t₀ t₁ t₂ t₃
          have := bound r₃ (temp + 14)
          have := bound r₃ (temp + 13)
          have := bound r₃ (temp + 12)
          omega
        · exact .inl t₃
      · rw [ite_eq_right t₂] at v₃
        exact ⟨2, by omega, by rw [v₃.1, v₂.1, v₁.1]; ring, by rw [v₃.2.2, v₂.2, v₁.2, start]; decide, .inl v₃.2.1⟩
    · rw [ite_eq_right t₁] at v₂
      rw [ite_eq_right v₂.2.1] at v₃
      exact ⟨1, by omega, by rw [v₃.1, v₂.1, v₁.1], by rw [v₃.2.2, v₂.2.2, v₁.2, start]; decide, .inl v₃.2.1⟩
  · rw [ite_eq_right t₀] at v₁
    rw [ite_eq_right v₁.2.1] at v₂
    rw [ite_eq_right v₂.2.1] at v₃
    exact ⟨0, by omega, by rw [v₃.1, v₂.1, v₁.1]; ring, by rw [v₃.2.2, v₂.2.2, v₁.2.2, start]; decide, .inl v₃.2.1⟩

/-- What `bitShift` and `scaledSum` compute in a lane, before the sign. -/
def scaledDouble (target : Target) (double : Bool) (x₃ x₂ x₁ x₀ e : Word) : Double :=
  let k := Ops.ffbhU32 x₃
  let wide := Ops.lshlrevB64 k (x₃ ++ x₂)
  let low := wide.extractLsb' 0 32 ||| VOp2.lshrrev.eval (~~~k) (VOp2.lshrrev.eval 1 x₁)
  let mixed := low ||| VOp2.minU32.eval 1 (VOp2.lshlrev.eval k x₁ ||| x₀)
  F64Op.add.eval target (F64.ldexp target (F64.ofInt false (wide.extractLsb' 32 32)) (96 + (e - k)))
    (F64.ldexp target (F64.ofInt false (if double then mixed else VOp2.minU32.eval 1 mixed)) ((if double then 64 else 95) + (e - k))) 0

theorem or_bit (a b : Word) (bit : b.toNat ≤ 1) : (a ||| b).toNat = if b = 0 then a.toNat else a.toNat / 2 * 2 + 1 := by
  have cases_ : b = 0 ∨ b = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bit with zero | one
    · exact .inl (BitVec.eq_of_toNat_eq zero)
    · exact .inr (BitVec.eq_of_toNat_eq one)
  rcases cases_ with rfl | rfl
  · simp
  · rw [ite_eq_right (by decide), BitVec.toNat_or]
    have join := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by norm_num) (a.toNat / 2)
    rw [pow_one] at join
    change a.toNat ||| 1 = _
    rcases Nat.mod_two_eq_zero_or_one a.toNat with even | odd
    · nth_rw 1 [show a.toNat = 2 * (a.toNat / 2) by omega]
      rw [← join, Nat.mul_comm]
    · nth_rw 1 [show a.toNat = 2 * (a.toNat / 2) + 1 by omega]
      rw [join, Nat.or_assoc, Nat.or_self, ← join, Nat.mul_comm]

theorem split_half (high low rest : Nat) : (high * 2 ^ 32 + low) * 2 ^ 64 + rest =
    (high * 2 ^ 31 + low / 2) * 2 ^ 65 + (low % 2 * 2 ^ 64 + rest) := by omega

theorem split_top (high low rest : Nat) : (high * 2 ^ 32 + low) * 2 ^ 64 + rest = high * 2 ^ 96 + (low * 2 ^ 64 + rest) := by
  omega

/-- The number `y` is the sum before its rounding. It is in the cell of the magnitude `M`. -/
theorem scaled_double (target : Target) (double : Bool) (x₃ x₂ x₁ x₀ e : Word) (M j : Nat) (top : x₃ ≠ 0) (few : j ≤ 3)
    (count : e = BitVec.ofInt 32 (-32 * j))
    (words : x₃.toNat * 2 ^ 96 + x₂.toNat * 2 ^ 64 + x₁.toNat * 2 ^ 32 + x₀.toNat = M * 2 ^ (32 * j)) :
    ∃ y : ℚ, 0 < y ∧ F64.decode (scaledDouble target double x₃ x₂ x₁ x₀ e) = F64.rounded y false ∧
      (∀ (p : ℕ) (emin : ℤ), p ≤ (if double then 53 else 24) → SameCell p emin M y) ∧
      (double = false → F64.rounded y false = .finite false y) ∧ y ≤ 2 ^ (200 : ℤ) := by
  obtain ⟨small, large, rest, restSmall, restZero, whole⟩ := bit_words x₃ x₂ x₁ x₀ top
  rw [words] at whole
  unfold scaledDouble
  set k := Ops.ffbhU32 x₃
  set wide := Ops.lshlrevB64 k (x₃ ++ x₂)
  set low := wide.extractLsb' 0 32 ||| VOp2.lshrrev.eval (~~~k) (VOp2.lshrrev.eval 1 x₁)
  set high := wide.extractLsb' 32 32
  set sticky := VOp2.minU32.eval 1 (VOp2.lshlrev.eval k x₁ ||| x₀) with stickyIs
  have stickySmall : sticky.toNat ≤ 1 := by rw [stickyIs, min_one]; split_ifs <;> omega
  have mixed := or_bit low sticky stickySmall
  have tail := min_one (low ||| sticky)
  have bh := high.isLt
  have bl := low.isLt
  -- The exponents.
  have power (c : Nat) (most : c ≤ 96) (least : 64 ≤ c) : ((BitVec.ofNat 32 c : Word) + (e - k)).toInt = (c : ℤ) - 32 * j - k.toNat := by
    have he : e.toNat = (2 ^ 32 - 32 * j) % 2 ^ 32 := by
      rw [count, BitVec.toNat_ofInt]
      omega
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_sub, he, BitVec.toNat_ofNat]
    split_ifs <;> omega
  have high96 : ((96 : Word) + (e - k)).toInt = ((96 : ℕ) : ℤ) - 32 * j - k.toNat := power 96 le_rfl (by norm_num)
  have low64 : ((64 : Word) + (e - k)).toInt = ((64 : ℕ) : ℤ) - 32 * j - k.toNat := power 64 (by norm_num) le_rfl
  have low95 : ((95 : Word) + (e - k)).toInt = ((95 : ℕ) : ℤ) - 32 * j - k.toNat := power 95 (by norm_num) (by norm_num)
  let q : ℤ := -(32 * j + k.toNat : ℕ)
  have M_eq : (M : ℚ) = (((high.toNat * 2 ^ 32 + low.toNat) * 2 ^ 64 + rest : ℕ) : ℚ) * 2 ^ q := by
    rw [whole, mul_assoc, ← pow_add, Nat.cast_mul, mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    simp [q]
  have qSmall : q ≤ 0 := by omega
  cases double with
  | true =>
    have sum := sum_value target high (low ||| sticky) (96 + (e - k)) (64 + (e - k)) (by rw [high96]; omega) (by rw [high96]; omega)
      (by rw [low64]; omega) (by rw [low64]; omega)
    let b := if sticky = 0 then low.toNat % 2 else 1
    have mixed' : (low ||| sticky).toNat = low.toNat / 2 * 2 + b := by
      rw [mixed]; simp only [b]; split_ifs <;> omega
    have bBit : b ≤ 1 := by simp only [b]; split_ifs <;> omega
    have value : (high.toNat : ℚ) * 2 ^ (96 + (e - k) : Word).toInt + ((low ||| sticky).toNat : ℚ) * 2 ^ (64 + (e - k) : Word).toInt =
        (((high.toNat * 2 ^ 31 + low.toNat / 2) * 2 ^ 65 + b * 2 ^ 64 : ℕ) : ℚ) * 2 ^ q := by
      rw [high96, low64, mixed', show ((96 : ℕ) : ℤ) - 32 * j - k.toNat = (96 : ℕ) + q by simp only [q]; push_cast; ring,
        show ((64 : ℕ) : ℤ) - 32 * j - k.toNat = (64 : ℕ) + q by simp only [q]; push_cast; ring, zpow_add₀ two_ne_zero,
        zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast]
      push_cast
      ring
    refine ⟨_, ?_, sum, fun p emin bits => ?_, (fun impossible => nomatch impossible), ?_⟩
    · rw [value]
      have : 0 < (high.toNat * 2 ^ 31 + low.toNat / 2) * 2 ^ 65 + b * 2 ^ 64 := by omega
      exact mul_pos (Nat.cast_pos.mpr this) (zpow_pos (by norm_num) _)
    · rw [value, M_eq, split_half]
      have short : p ≤ 53 := bits
      refine same_cell ((Nat.pow_le_pow_right (by norm_num) (by omega : p + 1 ≤ 54)).trans (by omega))
        (by omega) (by omega) ?_ q
      simp only [b]
      split_ifs with none
      · rw [restZero.mp none]
        omega
      · have some_ : 0 < rest := Nat.pos_of_ne_zero (mt restZero.mpr none)
        exact iff_of_false (Nat.add_pos_right _ some_).ne' (by norm_num)
    · rw [value]
      have bound : (((high.toNat * 2 ^ 31 + low.toNat / 2) * 2 ^ 65 + b * 2 ^ 64 : ℕ) : ℚ) ≤ 2 ^ (200 : ℤ) := by
        have : (high.toNat * 2 ^ 31 + low.toNat / 2) * 2 ^ 65 + b * 2 ^ 64 ≤ 2 ^ 200 := by omega
        exact_mod_cast this
      calc _ ≤ (2 : ℚ) ^ (200 : ℤ) * 1 :=
            mul_le_mul bound (zpow_le_one_of_nonpos₀ (by norm_num) qSmall) (by positivity) (by positivity)
        _ = _ := mul_one _
  | false =>
    have sum := sum_value target high (VOp2.minU32.eval 1 (low ||| sticky)) (96 + (e - k)) (95 + (e - k)) (by rw [high96]; omega)
      (by rw [high96]; omega) (by rw [low95]; omega) (by rw [low95]; omega)
    set t := (VOp2.minU32.eval 1 (low ||| sticky)).toNat with tIs
    have bit : t = if (low ||| sticky) = 0 then 0 else 1 := tail
    have tBit : t ≤ 1 := by rw [bit]; split_ifs <;> omega
    have value : (high.toNat : ℚ) * 2 ^ (96 + (e - k) : Word).toInt + (t : ℚ) * 2 ^ (95 + (e - k) : Word).toInt =
        ((high.toNat * 2 ^ 96 + t * 2 ^ 95 : ℕ) : ℚ) * 2 ^ q := by
      rw [high96, low95, show ((96 : ℕ) : ℤ) - 32 * j - k.toNat = (96 : ℕ) + q by simp only [q]; push_cast; ring,
        show ((95 : ℕ) : ℤ) - 32 * j - k.toNat = (95 : ℕ) + q by simp only [q]; push_cast; ring, zpow_add₀ two_ne_zero,
        zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast]
      push_cast
      ring
    have positive : (0 : ℚ) < ((high.toNat * 2 ^ 96 + t * 2 ^ 95 : ℕ) : ℚ) * 2 ^ q := by
      have : 0 < high.toNat * 2 ^ 96 + t * 2 ^ 95 := by omega
      exact mul_pos (Nat.cast_pos.mpr this) (zpow_pos (by norm_num) _)
    refine ⟨_, by rw [value]; exact positive, sum, fun p emin bits => ?_, fun _ => ?_, ?_⟩
    · rw [value, M_eq, split_top]
      have short : p ≤ 24 := bits
      refine same_cell ((Nat.pow_le_pow_right (by norm_num) (by omega : p + 1 ≤ 25)).trans (by omega))
        (by omega) (by omega) ?_ q
      have none : (low ||| sticky) = 0 ↔ low.toNat = 0 ∧ rest = 0 := by
        rw [← restZero, ← BitVec.toNat_inj, mixed]
        change _ = 0 ↔ _
        split_ifs with h
        · exact (and_iff_left h).symm
        · exact iff_of_false (by simp) fun both => h both.2
      rw [bit]
      split_ifs with h
      · obtain ⟨lowZero, restIs⟩ := none.mp h
        simp [lowZero, restIs]
      · refine iff_of_false (fun zero => h (none.mpr ?_)) (by norm_num)
        rw [Nat.add_eq_zero_iff, Nat.mul_eq_zero] at zero
        exact ⟨zero.1.resolve_right (by norm_num), zero.2⟩
    · rw [value]
      have exact : F64.Exactly (((high.toNat * 2 ^ 96 + t * 2 ^ 95 : ℕ) : ℚ) * 2 ^ q) := by
        have form : ((high.toNat * 2 ^ 96 + t * 2 ^ 95 : ℕ) : ℚ) * 2 ^ q = ((high.toNat * 2 + t : ℤ) : ℚ) * 2 ^ (95 + q) := by
          rw [zpow_add₀ two_ne_zero, show ((95 : ℤ)) = ((95 : ℕ) : ℤ) from rfl, zpow_natCast]
          push_cast
          ring
        rw [form]
        exact F64.exactly_scaled _ _ (by rw [abs_of_nonneg (by omega)]; omega) (by omega) (by omega)
      obtain ⟨s, m, finite, same⟩ := exact false
      have sign : s = false ∧ m = ((high.toNat * 2 ^ 96 + t * 2 ^ 95 : ℕ) : ℚ) * 2 ^ q := by
        rw [F64.rounded, ite_eq_right positive.ne'] at finite
        split_ifs at finite
        have parts := Value.finite.inj finite
        have : s = false := by rw [← parts.1]; simpa using positive.le
        subst this
        exact ⟨rfl, same⟩
      rw [finite, sign.1, sign.2]
    · rw [value]
      have bound : ((high.toNat * 2 ^ 96 + t * 2 ^ 95 : ℕ) : ℚ) ≤ 2 ^ (200 : ℤ) := by
        have : high.toNat * 2 ^ 96 + t * 2 ^ 95 ≤ 2 ^ 200 := by omega
        exact_mod_cast this
      calc _ ≤ (2 : ℚ) ^ (200 : ℤ) * 1 :=
            mul_le_mul bound (zpow_le_one_of_nonpos₀ (by norm_num) qSmall) (by positivity) (by positivity)
        _ = _ := mul_one _

/-- The sign word put into the high word. -/
theorem signed_double (word : Word) (code : Double) (sign : word = 0 ∨ word = 0x80000000) :
    F64.decode ((VOp2.xor.eval word (code.extractLsb' 32 32)) ++ code.extractLsb' 0 32) =
      if word = 0 then F64.decode code else F32.opposite (F64.decode code) := by
  rcases sign with rfl | rfl
  · rw [ite_eq_left rfl]
    congr 1
    change (((0 : Word) ^^^ code.extractLsb' 32 32) ++ code.extractLsb' 0 32 : Double) = code
    rw [show (0 : Word) ^^^ code.extractLsb' 32 32 = code.extractLsb' 32 32 from BitVec.zero_xor]
    exact pair_code code
  · rw [ite_eq_right (by decide), ← double_negate]
    congr 1
    change (((0x80000000 : Word) ^^^ code.extractLsb' 32 32) ++ code.extractLsb' 0 32 : Double) = code ^^^ 0x8000000000000000
    nth_rw 3 [← pair_code code]
    rw [show (0x8000000000000000 : Double) = (0x80000000 : Word) ++ (0 : Word) by decide, BitVec.xor_append, BitVec.xor_comm]
    congr 1
    exact (BitVec.xor_zero).symm

/-- The steps of `bitShift` and `scaledSum`. -/
def finishSteps (target : Target) (double : Bool) (temp : Nat) : List LaneStep :=
  [.one (.vop1 .ffbhU32 (temp + 21) (.vgpr (temp + 15))) (temp + 21) fun view => Ops.ffbhU32 (view.word (temp + 15)),
    .two (.shift64 .lshl (temp + 14) (.vgpr (temp + 21)) (.vgpr (temp + 14))) (temp + 14)
      fun view => Ops.lshlrevB64 (view.word (temp + 21)) (view.pair (temp + 14)),
    .one (.vop2 .lshrrev (temp + 16) (lit 1) (.vgpr (temp + 13))) (temp + 16) fun view => VOp2.lshrrev.eval 1 (view.word (temp + 13)),
    .one (.vop1 .not (temp + 17) (.vgpr (temp + 21))) (temp + 17) fun view => ~~~view.word (temp + 21),
    .one (.vop2 .lshrrev (temp + 16) (.vgpr (temp + 17)) (.vgpr (temp + 16))) (temp + 16)
      fun view => VOp2.lshrrev.eval (view.word (temp + 17)) (view.word (temp + 16)),
    .one (.vop2 .or (temp + 14) (.vgpr (temp + 14)) (.vgpr (temp + 16))) (temp + 14)
      fun view => view.word (temp + 14) ||| view.word (temp + 16),
    .one (.vop2 .lshlrev (temp + 13) (.vgpr (temp + 21)) (.vgpr (temp + 13))) (temp + 13)
      fun view => VOp2.lshlrev.eval (view.word (temp + 21)) (view.word (temp + 13)),
    .one (.vop2 .or (temp + 13) (.vgpr (temp + 13)) (.vgpr (temp + 12))) (temp + 13)
      fun view => view.word (temp + 13) ||| view.word (temp + 12),
    .one (.vop2 .minU32 (temp + 13) (lit 1) (.vgpr (temp + 13))) (temp + 13) fun view => VOp2.minU32.eval 1 (view.word (temp + 13)),
    .one (.vop2 .subU32 (temp + 18) (.vgpr (temp + 20)) (.vgpr (temp + 21))) (temp + 18)
      fun view => view.word (temp + 20) - view.word (temp + 21),
    .one (.vop2 .or (temp + 14) (.vgpr (temp + 14)) (.vgpr (temp + 13))) (temp + 14)
      fun view => view.word (temp + 14) ||| view.word (temp + 13),
    .one (.vop2 .minU32 (temp + 13) (lit 1) (.vgpr (temp + 14))) (temp + 13) fun view => VOp2.minU32.eval 1 (view.word (temp + 14)),
    .two (.cvtF64Int false (temp + 4) (.vgpr (temp + 15))) (temp + 4) fun view => F64.ofInt false (view.word (temp + 15)),
    .one (.vop2 .addU32 (temp + 19) (lit 96) (.vgpr (temp + 18))) (temp + 19) fun view => 96 + view.word (temp + 18),
    .two (.f64Ldexp target (temp + 4) (doubleRegister (temp + 4)) (.vgpr (temp + 19))) (temp + 4)
      fun view => F64.ldexp target (view.pair (temp + 4)) (view.word (temp + 19)),
    .two (.cvtF64Int false (temp + 6) (.vgpr (if double then temp + 14 else temp + 13))) (temp + 6)
      fun view => F64.ofInt false (view.word (if double then temp + 14 else temp + 13)),
    .one (.vop2 .addU32 (temp + 19) (lit (if double then 64 else 95)) (.vgpr (temp + 18))) (temp + 19)
      fun view => (if double then 64 else 95) + view.word (temp + 18),
    .two (.f64Ldexp target (temp + 6) (doubleRegister (temp + 6)) (.vgpr (temp + 19))) (temp + 6)
      fun view => F64.ldexp target (view.pair (temp + 6)) (view.word (temp + 19)),
    .two (.f64 target .add temp (doubleRegister (temp + 4)) (doubleRegister (temp + 6)) (doubleLiteral 0)) temp
      fun view => F64Op.add.eval target (view.pair (temp + 4)) (view.pair (temp + 6)) 0,
    .one (.vop2 .xor (temp + 1) (.vgpr (temp + 8)) (.vgpr (temp + 1))) (temp + 1)
      fun view => VOp2.xor.eval (view.word (temp + 8)) (view.word (temp + 1))]

theorem finish_run (target : Target) (double : Bool) (temp : Nat) (r : Regs) :
    ∃ r', Run (bitShift temp ++ scaledSum target double temp) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        let code := scaledDouble target double (r.vgpr (temp + 15))[lane] (r.vgpr (temp + 14))[lane] (r.vgpr (temp + 13))[lane]
          (r.vgpr (temp + 12))[lane] (r.vgpr (temp + 20))[lane]
        r'.vsrc64 lane (.vgpr temp) = (VOp2.xor.eval (r.vgpr (temp + 8))[lane] (code.extractLsb' 32 32)) ++ code.extractLsb' 0 32) ∧
      Keeps r r' ((List.range 22).map (temp + ·)) [] := by
  obtain ⟨r', run, active, -, keeps⟩ := lanes_plain (finishSteps target double temp) (by
    simp only [finishSteps, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun _ _ => rfl) rfl r
  have code : (finishSteps target double temp).map LaneStep.instr = bitShift temp ++ scaledSum target double temp := by
    cases double <;> rfl
  refine ⟨r', code ▸ run, fun lane on => ?_, keeps.mono (fun index member => ?_) (by simp [finishSteps, LaneStep.pairs])⟩
  · intro code
    have start (index : Nat) : (viewOf r [] lane).word index = (r.vgpr index)[lane] := rfl
    have view := active lane on
    have value : (viewOf r' [] lane).pair temp = _ := congrArg (fun view => view.pair temp) view
    refine value.trans ?_
    have at_ : ∀ k : Nat, (temp = temp + k) = (k = 0) := fun k => by simp
    cases double <;>
      simp only [finishSteps, runLanes, List.foldl, LaneStep.apply, LaneView.pair, ite_true, ite_false, Nat.add_assoc,
        Nat.reduceAdd, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.add_eq_left, Nat.left_eq_add, OfNat.ofNat_ne_zero, one_ne_zero,
        pair_code, start, Bool.false_eq_true] <;>
      rfl
  · simp only [finishSteps, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, LaneStep.words, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rw [mem_block]
    omega

/-! ### The sign and the magnitude -/

theorem top_bit (word : Word) : (0x80000000 : Word) &&& word = if word.msb then 0x80000000 else 0 := by
  rw [show (0x80000000 : Word) = BitVec.twoPow 32 31 by decide, BitVec.and_comm, BitVec.and_twoPow, BitVec.msb_eq_getLsbD_last]
  rfl

theorem quad_abs (signed_ : Bool) (w₀ w₁ w₂ w₃ : Word) :
    let N := w₃.toNat * 2 ^ 96 + w₂.toNat * 2 ^ 64 + w₁.toNat * 2 ^ 32 + w₀.toNat
    let word := VOp2.and.eval (if signed_ then 0x80000000 else 0) w₃
    let z := satWords signed_ w₀ w₁ w₂ w₃
    word = (if z < 0 then 0x80000000 else 0) ∧ N < 2 ^ 128 ∧
      (if word ≠ 0 then (2 ^ 128 - N) % 2 ^ 128 else N) = z.natAbs := by
  intro N word z
  have b₃ := w₃.isLt
  have b₂ := w₂.isLt
  have b₁ := w₁.isLt
  have b₀ := w₀.isLt
  have joined : (w₃ ++ w₂ ++ w₁ ++ w₀ : BitVec 128).toNat = N := by
    rw [BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b₂,
      ← Nat.shiftLeft_add_eq_or_of_lt b₁, ← Nat.shiftLeft_add_eq_or_of_lt b₀, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    simp only [N]
    ring
  have small : N < 2 ^ 128 := by simp only [N]; omega
  cases signed_ with
  | false =>
    have value : z = (N : ℤ) := by simp only [z, satWords, Bool.false_eq_true, ite_false, joined]
    have clear : word = 0 := by
      change (0 : Word) &&& w₃ = 0
      exact BitVec.zero_and
    have sign : ¬z < 0 := by omega
    rw [clear, ite_eq_right sign, ite_eq_right (by simp), value]
    exact ⟨rfl, small, rfl⟩
  | true =>
    have value : z = if 2 * N < 2 ^ 128 then (N : ℤ) else N - 2 ^ 128 := by
      simp only [z, satWords, ite_true, BitVec.toInt_eq_toNat_cond, joined]
      norm_num
    have high : word = if 2 ^ 31 ≤ w₃.toNat then 0x80000000 else 0 := by
      change (0x80000000 : Word) &&& w₃ = _
      split_ifs with large
      · rw [top_bit, BitVec.msb_eq_decide, ite_eq_left (decide_eq_true large)]
      · rw [top_bit, BitVec.msb_eq_decide, ite_eq_right (by simpa using large)]
    have side : z < 0 ↔ 2 ^ 31 ≤ w₃.toNat := by rw [value]; split_ifs <;> simp only [N] at * <;> omega
    simp only [side]
    refine ⟨high, small, ?_⟩
    rw [high]
    by_cases large : 2 ^ 31 ≤ w₃.toNat
    · rw [ite_eq_left large, ite_eq_left (by decide), value]
      split_ifs <;> simp only [N] at * <;> omega
    · rw [ite_eq_right large, ite_eq_right (by simp), value]
      split_ifs <;> simp only [N] at * <;> omega

/-- The three instructions between the copy and the negation. -/
def signSteps (signed : Bool) (a temp p : Nat) : List LaneStep :=
  [.one (.vop2 .and (temp + 8) (lit (if signed then 0x80000000 else 0)) (.vgpr (a + 3))) (temp + 8)
      fun view => VOp2.and.eval (if signed then 0x80000000 else 0) (view.word (a + 3)),
    .flag (.vcmp (.u32 .ne) p (lit 0) (.vgpr (temp + 8))) p fun view => (VCmp.u32 .ne).eval 0 (view.word (temp + 8)),
    .one (.vop1 .mov (temp + 20) (lit 0)) (temp + 20) fun _ => 0]

theorem quad_magnitude (signed_ : Bool) (a temp p : Nat) (r : Regs) (free : p + 4 ≤ execReg) (left : a + 4 ≤ temp) :
    ∃ r', Run (quadMagnitude signed_ a temp p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        let z := quadInteger signed_ r lane a
        number r' lane (temp + 12) 4 = z.natAbs ∧ (r'.vgpr (temp + 8))[lane] = (if z < 0 then 0x80000000 else 0) ∧
          (r'.vgpr (temp + 20))[lane] = 0 ∧ z.natAbs < 2 ^ 128) ∧
      Keeps r r' ((List.range 22).map (temp + ·)) ((List.range 4).map (p + ·)) := by
  obtain ⟨r₁, run₁, copied, -, keeps₁⟩ := copy_words [.vgpr a, .vgpr (a + 1), .vgpr (a + 2), .vgpr (a + 3)] (temp + 12) r (by
    intro index member
    have place : index = a ∨ index = a + 1 ∨ index = a + 2 ∨ index = a + 3 := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false, VSrc.vgpr.injEq] using member
    simp only [List.length_cons, List.length_nil]
    omega)
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at copied keeps₁
  obtain ⟨r₂, run₂, active, -, keeps₂⟩ := lanes_run [p] ⟨by simp; omega, by simp⟩ (signSteps signed_ a temp p) (by
    simp only [signSteps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LaneStep.pairs, false_imp_iff,
      implies_true, and_true]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) r₁
  obtain ⟨r₃, run₃, negated, keeps₃⟩ := negate_where p (temp + 12) (temp + 16) (p + 2) 4 (by omega) (by omega) (by omega) r₂
  have k₂ : ∀ index, index ≠ temp + 8 → index ≠ temp + 20 → r₂.vgpr index = r₁.vgpr index := fun index no no' =>
    keeps₂.1 index (by simp [signSteps, LaneStep.words, no, no'])
  have outside₃ : ∀ index, index < temp + 12 ∨ temp + 20 ≤ index → r₃.vgpr index = r₂.vgpr index := fun index away =>
    keeps₃.1 index (by simp only [List.mem_append, mem_block]; omega)
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp [signSteps, LaneStep.pairs]; omega)).trans e₁
  refine ⟨r₃, (run₁.append run₂).append run₃, fun lane on => ?_, ((keeps₁.append keeps₂).append keeps₃).mono ?_ ?_⟩
  · intro z
    have top : (r₁.vgpr (a + 3))[lane] = (r.vgpr (a + 3))[lane] := by
      rw [keeps₁.1 (a + 3) (by rw [mem_block]; omega)]
    obtain ⟨sign, small, magnitude⟩ := quad_abs signed_ (r.vgpr a)[lane] (r.vgpr (a + 1))[lane] (r.vgpr (a + 2))[lane]
      (r.vgpr (a + 3))[lane]
    have view := active lane (by rw [e₁]; exact on)
    have start (index : Nat) : (viewOf r₁ [p] lane).word index = (r₁.vgpr index)[lane] := rfl
    have w₈ : (r₂.vgpr (temp + 8))[lane] = _ := congrArg (fun view => view.word (temp + 8)) view
    have w₂₀ : (r₂.vgpr (temp + 20))[lane] = _ := congrArg (fun view => view.word (temp + 20)) view
    have flag : (viewOf r₂ [p] lane).bit p = _ := congrArg (fun view => view.bit p) view
    rw [view_bit] at flag
    simp only [signSteps, runLanes, List.foldl, LaneStep.apply, ite_true, ite_false, Nat.add_left_cancel_iff, Nat.reduceEqDiff,
      start, top] at w₈ w₂₀ flag
    have value : number r₂ lane (temp + 12) 4 = (r.vgpr (a + 3))[lane].toNat * 2 ^ 96 + (r.vgpr (a + 2))[lane].toNat * 2 ^ 64 +
        (r.vgpr (a + 1))[lane].toNat * 2 ^ 32 + (r.vgpr a)[lane].toNat := by
      rw [keeps₂.number lane (temp + 12) 4 (by simp [signSteps, LaneStep.words]), copied lane on]
      change (r.vgpr a)[lane].toNat + 2 ^ 32 * ((r.vgpr (a + 1))[lane].toNat + 2 ^ 32 * ((r.vgpr (a + 2))[lane].toNat +
        2 ^ 32 * ((r.vgpr (a + 3))[lane].toNat + 2 ^ 32 * 0))) = _
      ring
    have turn := negated lane (by rw [e₂]; exact on)
    have compare (x : Word) : (VCmp.u32 .ne).eval 0 x = decide (x ≠ 0) := by
      change (0 != x) = _
      rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
      exact ne_comm
    rw [flag, compare, value] at turn
    simp only [decide_eq_true_eq] at turn
    have below (c : Prop) [Decidable c] (N : Nat) (less : N < 2 ^ 128) : (if c then (2 ^ 128 - N) % 2 ^ 128 else N) < 2 ^ 128 := by
      split_ifs
      · exact Nat.mod_lt _ (Nat.two_pow_pos _)
      · exact less
    refine ⟨turn.trans magnitude, ?_, ?_, ?_⟩
    · rw [outside₃ _ (by omega), w₈]
      exact sign
    · rw [outside₃ _ (by omega), w₂₀]
    · change Int.natAbs (satWords _ _ _ _ _) < _
      rw [← magnitude]
      exact below _ _ small
  · intro index member
    simp only [signSteps, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, LaneStep.words, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, mem_block] at member
    rw [mem_block]
    omega
  · intro index member
    simp only [signSteps, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, LaneStep.pairs, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rw [mem_block]
    omega

/-! ### All of the code -/

theorem scaled_zero (target : Target) (double : Bool) (j : Nat) (few : j ≤ 3) :
    F64.decode (scaledDouble target double 0 0 0 0 (BitVec.ofInt 32 (-32 * j))) = .finite false 0 := by
  have step (c : Word) (low : -100 ≤ (c + (BitVec.ofInt 32 (-32 * j) - Ops.ffbhU32 0)).toInt)
      (high : (c + (BitVec.ofInt 32 (-32 * j) - Ops.ffbhU32 0)).toInt ≤ 100) (low' : -100 ≤ ((96 : Word) + (BitVec.ofInt 32 (-32 * j) - Ops.ffbhU32 0)).toInt)
      (high' : ((96 : Word) + (BitVec.ofInt 32 (-32 * j) - Ops.ffbhU32 0)).toInt ≤ 100) :
      F64.decode (F64Op.add.eval target (F64.ldexp target (F64.ofInt false 0) (96 + (BitVec.ofInt 32 (-32 * j) - Ops.ffbhU32 0)))
        (F64.ldexp target (F64.ofInt false 0) (c + (BitVec.ofInt 32 (-32 * j) - Ops.ffbhU32 0))) 0) = .finite false 0 := by
    rw [sum_value target 0 0 _ _ low' high' low high]
    simp [F64.rounded]
  cases double with
  | true =>
    change F64.decode (F64Op.add.eval target (F64.ldexp target (F64.ofInt false 0) (96 + (BitVec.ofInt 32 (-32 * j) - Ops.ffbhU32 0)))
        (F64.ldexp target (F64.ofInt false 0) (64 + (BitVec.ofInt 32 (-32 * j) - Ops.ffbhU32 0))) 0) = _
    interval_cases j <;> exact step 64 (by decide) (by decide) (by decide) (by decide)
  | false =>
    change F64.decode (F64Op.add.eval target (F64.ldexp target (F64.ofInt false 0) (96 + (BitVec.ofInt 32 (-32 * j) - Ops.ffbhU32 0)))
        (F64.ldexp target (F64.ofInt false 0) (95 + (BitVec.ofInt 32 (-32 * j) - Ops.ffbhU32 0))) 0) = _
    interval_cases j <;> exact step 95 (by decide) (by decide) (by decide) (by decide)

/-- What the pair holds for the integer `z`. -/
def QuadDouble (double : Bool) (z : ℤ) (code : Double) : Prop :=
  (z = 0 → F64.decode code = .finite false 0) ∧
  (z ≠ 0 → ∃ y : ℚ, 0 < y ∧ F64.decode code = (if z < 0 then F32.opposite (F64.rounded y false) else F64.rounded y false) ∧
    (∀ (p : ℕ) (emin : ℤ), p ≤ (if double then 53 else 24) → SameCell p emin |(z : ℚ)| y) ∧
    (double = false → F64.rounded y false = .finite false y) ∧ y ≤ 2 ^ (200 : ℤ))

theorem quad_double (target : Target) (signed_ double : Bool) (a temp p : Nat) (r : Regs) (free : p + 4 ≤ execReg)
    (left : a + 4 ≤ temp) :
    ∃ r', Run (quadToDouble target signed_ double a temp p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → QuadDouble double (quadInteger signed_ r lane a) (r'.vsrc64 lane (.vgpr temp))) ∧
      Keeps r r' ((List.range 22).map (temp + ·)) ((List.range 4).map (p + ·)) := by
  obtain ⟨r₁, run₁, magnitude, keeps₁⟩ := quad_magnitude signed_ a temp p r free left
  obtain ⟨r₂, run₂, shifted, keeps₂⟩ := word_shifts temp p r₁ free
  obtain ⟨r₃, run₃, finish, keeps₃⟩ := finish_run target double temp r₂
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec fun index member => by rw [mem_block] at member; omega
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp; omega)).trans e₁
  have code : quadToDouble target signed_ double a temp p = quadMagnitude signed_ a temp p ++
      (wordShift temp p ++ wordShift temp p ++ wordShift temp p) ++ (bitShift temp ++ scaledSum target double temp) := by
    simp only [quadToDouble, List.append_assoc]
  refine ⟨r₃, code ▸ (run₁.append run₂).append run₃, fun lane on => ?_, ((keeps₁.append keeps₂).append keeps₃).mono ?_ ?_⟩
  · obtain ⟨size, sign, start, small⟩ := magnitude lane on
    obtain ⟨j, few, moved, count, top⟩ := shifted lane (by rw [e₁]; exact on) start (by rw [size]; exact small)
    have result := finish lane (by rw [e₂]; exact on)
    have kept : (r₂.vgpr (temp + 8))[lane] = (r₁.vgpr (temp + 8))[lane] := by
      rw [keeps₂.1 (temp + 8) (by simp)]
    generalize quadInteger signed_ r lane a = z at *
    rw [kept, sign] at result
    simp only at result
    rw [number_four] at moved
    simp only [Nat.add_assoc, Nat.reduceAdd] at moved
    have signs : ((if z < 0 then 0x80000000 else 0 : Word) = 0 ∨ (if z < 0 then 0x80000000 else 0 : Word) = 0x80000000) := by
      split_ifs <;> simp
    have value := signed_double _ (scaledDouble target double (r₂.vgpr (temp + 15))[lane] (r₂.vgpr (temp + 14))[lane]
      (r₂.vgpr (temp + 13))[lane] (r₂.vgpr (temp + 12))[lane] (r₂.vgpr (temp + 20))[lane]) signs
    rw [← result] at value
    rw [size] at moved top
    constructor
    · intro zero
      rw [zero, Int.natAbs_zero, Nat.zero_mul] at moved
      have none (k : Nat) (h : (r₂.vgpr k)[lane].toNat = 0) : (r₂.vgpr k)[lane] = 0 := BitVec.eq_of_toNat_eq h
      rw [none (temp + 15) (by omega), none (temp + 14) (by omega), none (temp + 13) (by omega), none (temp + 12) (by omega),
        count, scaled_zero target double j few, zero] at value
      simpa using value
    · intro nonzero
      obtain ⟨y, positive, same, cells, exact, bound⟩ := scaled_double target double _ _ _ _ _ z.natAbs j
        (top.resolve_right (Int.natAbs_ne_zero.mpr nonzero)) few count (by simpa only [Nat.add_assoc] using moved)
      refine ⟨y, positive, ?_, ?_, exact, bound⟩
      · rw [value, same]
        by_cases negative : z < 0 <;> simp [negative]
      · have cast : ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
        rwa [cast] at cells
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member ⊢
    omega
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member ⊢
    omega

theorem quad_once {z : ℤ} {code : Double} (h : QuadDouble false z code) (result : Element) {value : Word}
    (holds : result.HoldsOnce (F64.decode code) value) : result.HoldsOnce (integerValue z) value := by
  by_cases zero : z = 0
  · rw [h.1 zero] at holds
    rw [zero]
    simpa [integerValue] using holds
  · obtain ⟨y, positive, same, cells, exact, -⟩ := h.2 zero
    have size : (0 : ℚ) < |(z : ℚ)| := abs_pos.mpr (by exact_mod_cast zero)
    have form : F64.decode code = .finite (decide (z < 0)) y := by
      rw [same, exact rfl]
      by_cases negative : z < 0 <;> simp [negative, F32.opposite]
    rw [form] at holds
    exact holds_cell size positive cells _ result holds

theorem quad_rounded {z : ℤ} {code : Double} (h : QuadDouble true z code) :
    F64.number? code = some (F64.format.round (z : ℚ)) := by
  by_cases zero : z = 0
  · rw [F64.number_of (h.1 zero), zero, Int.cast_zero, F64.round_zero]
    simp [F32.signed]
  · obtain ⟨y, positive, same, cells, -, bound⟩ := h.2 zero
    have size : (0 : ℚ) < |(z : ℚ)| := abs_pos.mpr (by exact_mod_cast zero)
    obtain ⟨s, m, finite, number_⟩ := F64.rounded_number (x := y)
      (by rw [abs_of_pos positive]; exact bound.trans (F64.two_le (by norm_num))) false
    have rounds : F64.format.round |(z : ℚ)| = F64.format.round y := by
      rw [F64.format_round, F64.format_round]
      exact round_cell (by norm_num) size positive (cells 53 (-1022) le_rfl)
    by_cases negative : z < 0
    · have below : (z : ℚ) < 0 := by exact_mod_cast negative
      rw [ite_eq_left negative, finite] at same
      rw [F64.number_of (s := !s) (m := m) same]
      have : (z : ℚ) = -|(z : ℚ)| := by rw [abs_of_neg below, neg_neg]
      rw [this, F64.round_neg, rounds, ← number_]
      cases s <;> simp [F32.signed]
    · have above : (0 : ℚ) ≤ z := by exact_mod_cast not_lt.mp negative
      rw [ite_eq_right negative, finite] at same
      rw [F64.number_of same, number_, ← rounds, abs_of_nonneg above]

theorem from_quad_expected : FromQuadExpected := by
  intro target signed_ a temp p r free left
  constructor
  · intro result dst wide apart
    obtain ⟨r₁, run₁, value, keeps₁⟩ := quad_double target signed_ false a temp p r free left
    obtain ⟨r₂, word, run₂, writes, holds, keeps₂⟩ := narrow_once_expected target result dst temp p r₁ wide free (by omega)
    have exec : r₁.exec = r.exec := keeps₁.sameExec fun index member => by rw [mem_block] at member; omega
    refine ⟨r₂, word, run₁.append run₂, fun lane => ?_, fun lane on => ?_, (keeps₁.append keeps₂).mono ?_ ?_⟩
    · rw [writes lane, exec, keeps₁.1 dst fun member => by rw [mem_block] at member; omega]
    · exact quad_once (value lane on) result (holds lane (by rw [exec]; exact on))
    · intro index member
      simp only [List.mem_append, List.mem_cons, mem_block] at member ⊢
      omega
    · intro index member
      simpa only [List.mem_append, or_self] using member
  · obtain ⟨r₁, run₁, value, keeps₁⟩ := quad_double target signed_ true a temp p r free left
    exact ⟨r₁, run₁, fun lane on => quad_rounded (value lane on), keeps₁⟩

end AMDGPU.Lowering.Rows
