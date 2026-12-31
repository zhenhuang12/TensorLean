import AMDGPU.Semantics.FloatCodeIdioms
import AMDGPU.Semantics.FloatCodeIdiomsFieldSpec
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Proofs of the code idioms over any ordered field. -/

namespace AMDGPU.F32.AnyField

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

theorem mantissaOf_lt (n : ℕ) : mantissaOf n < 2 ^ 23 := Nat.mod_lt _ (by positivity)

omit [FloorRing 𝕜] in
theorem pow2_pos (k : ℤ) : (0 : 𝕜) < 2 ^ k := zpow_pos (by norm_num) k

omit [FloorRing 𝕜] in
theorem normal_pos (n : ℕ) (k : ℤ) : (0 : 𝕜) < (2 ^ 23 + (mantissaOf n : 𝕜)) * 2 ^ k :=
  mul_pos (by positivity) (pow2_pos k)

/-! Normal values: their binade from the exponent field -/

theorem abs_normal {n : ℕ} {y : 𝕜} (h : codeValue 𝕜 n = some y) (h1 : 1 ≤ exponentOf n) :
    |y| = (2 ^ 23 + mantissaOf n) * 2 ^ ((exponentOf n : ℤ) - 150) := by
  unfold codeValue at h
  split_ifs at h with h255 h0 hs <;> simp only [Option.some.injEq] at h <;> try omega
  all_goals
    subst h
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : 𝕜) < 2 ^ 23 + mantissaOf n),
      abs_of_pos (pow2_pos (𝕜 := 𝕜) ((exponentOf n : ℤ) - 150))]
    simp

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
theorem exponentOf_le {n : ℕ} {y : 𝕜} (h : codeValue 𝕜 n = some y) : exponentOf n ≤ 254 := by
  unfold codeValue at h
  have : exponentOf n < 256 := Nat.mod_lt _ (by positivity)
  split_ifs at h <;> omega

/-- A value at least `2^-126` has a normal code. -/
theorem normal_of_le {n : ℕ} {y : 𝕜} (h : codeValue 𝕜 n = some y) (hy : (2 : 𝕜) ^ (-126 : ℤ) ≤ |y|) :
    1 ≤ exponentOf n := by
  by_contra h0
  have h0 : exponentOf n = 0 := by omega
  unfold codeValue at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true h0), Option.some.injEq] at h
  subst h
  have hm : (mantissaOf n : 𝕜) < 2 ^ 23 := by exact_mod_cast mantissaOf_lt n
  have : |(if n / 2 ^ 31 = 1 then -1 else 1 : 𝕜) * mantissaOf n * 2 ^ (-149 : ℤ)| < 2 ^ (-126 : ℤ) := by
    rw [abs_mul, abs_mul, abs_of_pos (pow2_pos (𝕜 := 𝕜) (-149))]
    have hs : |(if n / 2 ^ 31 = 1 then -1 else 1 : 𝕜)| = 1 := by split_ifs <;> simp
    rw [hs, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
      show (2 : 𝕜) ^ (-126 : ℤ) = 2 ^ 23 * 2 ^ (-149 : ℤ) by
        rw [show (2 : 𝕜) ^ 23 = 2 ^ (23 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num]
    gcongr
  linarith

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
theorem two_cast_zpow (k : ℤ) : ((2 : ℕ) : 𝕜) ^ k = 2 ^ k := by norm_num

omit [FloorRing 𝕜] in
theorem zpow_split (e : ℤ) (k : ℕ) : (2 : 𝕜) ^ (e - 150 + (k : ℤ)) = 2 ^ k * 2 ^ (e - 150) := by
  rw [show (2 : 𝕜) ^ k = 2 ^ (k : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; ring_nf

/-- `⌊log₂|y|⌋` of a normal value is its exponent field less the bias. -/
theorem log_normal {n : ℕ} {y : 𝕜} (h : codeValue 𝕜 n = some y) (h1 : 1 ≤ exponentOf n) :
    Int.log 2 |y| = (exponentOf n : ℤ) - 127 := by
  rw [abs_normal h h1]
  have hpos := normal_pos (𝕜 := 𝕜) n ((exponentOf n : ℤ) - 150)
  have hm : (mantissaOf n : 𝕜) < 2 ^ 23 := by exact_mod_cast mantissaOf_lt n
  apply le_antisymm
  · rw [← Int.lt_add_one_iff, ← Int.lt_zpow_iff_log_lt (by norm_num) hpos]
    rw [two_cast_zpow, show (exponentOf n : ℤ) - 127 + 1 = (exponentOf n : ℤ) - 150 + (24 : ℕ) by push_cast; ring, zpow_split]
    exact mul_lt_mul_of_pos_right (by linarith) (pow2_pos _)
  · rw [← Int.zpow_le_iff_le_log (by norm_num) hpos]
    rw [two_cast_zpow, show (exponentOf n : ℤ) - 127 = (exponentOf n : ℤ) - 150 + (23 : ℕ) by push_cast; ring, zpow_split]
    exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (mantissaOf n) : (0 : 𝕜) ≤ mantissaOf n)]) (pow2_pos _).le

/-- `⌈log₂|y|⌉` of a normal value: its exponent less the bias, one more unless it is a power of two. -/
theorem clog_normal {n : ℕ} {y : 𝕜} (h : codeValue 𝕜 n = some y) (h1 : 1 ≤ exponentOf n) :
    Int.clog 2 |y| = (exponentOf n : ℤ) - 127 + (if mantissaOf n = 0 then 0 else 1) := by
  rw [abs_normal h h1]
  have hpos := normal_pos (𝕜 := 𝕜) n ((exponentOf n : ℤ) - 150)
  have hm : (mantissaOf n : 𝕜) < 2 ^ 23 := by exact_mod_cast mantissaOf_lt n
  split_ifs with h0
  · rw [h0, Nat.cast_zero, add_zero, ← zpow_split, ← two_cast_zpow, Int.clog_zpow (by norm_num)]
    ring
  · have hm1 : (1 : 𝕜) ≤ mantissaOf n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    apply le_antisymm
    · rw [← Int.le_zpow_iff_clog_le (by norm_num) hpos]
      rw [two_cast_zpow, show (exponentOf n : ℤ) - 127 + 1 = (exponentOf n : ℤ) - 150 + (24 : ℕ) by push_cast; ring, zpow_split]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow2_pos _).le
    · rw [show (exponentOf n : ℤ) - 127 + 1 = ((exponentOf n : ℤ) - 127) + 1 by ring, Int.add_one_le_iff,
        ← Int.zpow_lt_iff_lt_clog (by norm_num) hpos]
      rw [two_cast_zpow, show (exponentOf n : ℤ) - 127 = (exponentOf n : ℤ) - 150 + (23 : ℕ) by push_cast; ring, zpow_split]
      exact mul_lt_mul_of_pos_right (by linarith) (pow2_pos _)

omit [FloorRing 𝕜] in
/-- The code of a power of two: its exponent field alone. -/
theorem decode_pow2 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 254) :
    codeValue 𝕜 (e * 2 ^ 23) = some ((2 : 𝕜) ^ ((e : ℤ) - 127)) := by
  have he : exponentOf (e * 2 ^ 23) = e := by unfold exponentOf; omega
  have hm : mantissaOf (e * 2 ^ 23) = 0 := by unfold mantissaOf; omega
  unfold codeValue
  rw [he, hm, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  simp only [one_mul, Nat.cast_zero, add_zero, Option.some.injEq]
  rw [show (e : ℤ) - 127 = (e : ℤ) - 150 + (23 : ℕ) by push_cast; ring, zpow_split]

/-! The exponent field kept: `n & 0x7F800000` -/

theorem and_expMask (n : ℕ) : n &&& 0x7F800000 = exponentOf n * 2 ^ 23 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (0x7F800000 : ℕ) = (2 ^ 8 - 1) * 2 ^ 23 by norm_num]
  simp only [exponentOf, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : 23 ≤ i
  · have : i - 23 + 23 = i := by omega
    simp [h, this, Bool.and_comm]
  · simp [h]

/-- `n & 0x7F800000` is the code of `2^⌊log₂|y|⌋` for a normal `y`. -/
theorem expFloor {n : ℕ} {y : 𝕜} (h : codeValue 𝕜 n = some y) (hy : (2 : 𝕜) ^ (-126 : ℤ) ≤ |y|) :
    codeValue 𝕜 (n &&& 0x7F800000) = some ((2 : 𝕜) ^ Int.log 2 |y|) := by
  have h1 := normal_of_le h hy
  rw [and_expMask, decode_pow2 h1 (exponentOf_le h), log_normal h h1]

/-- Below the normals, `n & 0x7F800000` is 0. -/
theorem expFloor_subnormal {n : ℕ} {y : 𝕜} (h : codeValue 𝕜 n = some y) (hy : |y| < (2 : 𝕜) ^ (-126 : ℤ)) :
    n &&& 0x7F800000 = 0 := by
  rw [and_expMask]
  by_contra hne
  have h1 : 1 ≤ exponentOf n := by
    rcases Nat.eq_zero_or_pos (exponentOf n) with h0 | h0
    · rw [h0, zero_mul] at hne; exact absurd rfl hne
    · exact h0
  have := log_normal h h1
  have hpos : (0 : 𝕜) < |y| := by
    rw [abs_normal h h1]; exact normal_pos n _
  have := (Int.zpow_le_iff_le_log (b := 2) (x := -126) (by norm_num) hpos).2 (by rw [log_normal h h1]; omega)
  push_cast at this
  linarith

/-! Rounded up first: `(n + 0x7FFFFF) & 0x7F800000`, the scale of an MXFP block -/

/-- `(n + 0x7FFFFF) & 0x7F800000`, the sum wrapping at 32 bits, is the code of `2^⌈log₂|y|⌉` for a
normal `y` at most `2^127`. -/
theorem expCeil {n : ℕ} {y : 𝕜} (h : codeValue 𝕜 n = some y)
    (hy : (2 : 𝕜) ^ (-126 : ℤ) ≤ |y|) (hy' : |y| ≤ (2 : 𝕜) ^ (127 : ℤ)) :
    codeValue 𝕜 ((n + 0x7FFFFF) % 2 ^ 32 &&& 0x7F800000) = some ((2 : 𝕜) ^ Int.clog 2 |y|) := by
  have h1 := normal_of_le h hy
  have h2 := exponentOf_le h
  -- at most 2^127: below the top binade, or 2^127 itself
  have htop : exponentOf n = 254 → mantissaOf n = 0 := by
    intro h254
    by_contra hm0
    have hm1 : (1 : 𝕜) ≤ mantissaOf n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
    rw [abs_normal h h1, h254] at hy'
    have : (2 : 𝕜) ^ (127 : ℤ) < (2 ^ 23 + (mantissaOf n : 𝕜)) * 2 ^ (((254 : ℕ) : ℤ) - 150) := by
      rw [show (127 : ℤ) = ((254 : ℕ) : ℤ) - 150 + (23 : ℕ) by norm_num, zpow_split]
      exact mul_lt_mul_of_pos_right (by linarith) (pow2_pos _)
    linarith
  set k : ℕ := if mantissaOf n = 0 then 0 else 1 with hk
  have hfield : exponentOf ((n + 0x7FFFFF) % 2 ^ 32) = exponentOf n + k := by
    unfold exponentOf mantissaOf at *
    split_ifs at hk <;> omega
  have hk1 : exponentOf n + k ≤ 254 := by
    unfold mantissaOf at *
    split_ifs at hk <;> omega
  rw [and_expMask, hfield, decode_pow2 (by omega) hk1, clog_normal h h1]
  push_cast
  split_ifs at hk with hm0 <;> simp only [hk, hm0, ite_true, ite_false, Option.some.injEq] <;> push_cast <;> ring_nf

/-! Shifted down: the biased exponent as an integer -/

/-- `(n >> 23) & 255` is the exponent field. -/
theorem shr_and_exponentOf (n : ℕ) : n / 2 ^ 23 &&& 255 = exponentOf n := by
  rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- The exponent field of a normal value is `⌊log₂|y|⌋ + 127`. -/
theorem biasedExp {n : ℕ} {y : 𝕜} (h : codeValue 𝕜 n = some y) (hy : (2 : 𝕜) ^ (-126 : ℤ) ≤ |y|) :
    (exponentOf n : ℤ) = Int.log 2 |y| + 127 := by
  rw [log_normal h (normal_of_le h hy)]; ring

/-! libdevice `logf`'s reduction: `k = (n - 0x3F2AAAAB) & 0xFF800000`, `m = n - k` -/

/-- `(n - 0x3F2AAAAB) & 0xFF800000`, the difference wrapping at 32 bits, is `K · 2^23` wrapped. -/
theorem logRed_and (n : ℕ) (hn : n < 2 ^ 31) :
    ((n + 2 ^ 32 - reductionStart) % 2 ^ 32 &&& 0xFF800000 : ℕ) = ((binadesOf n * 2 ^ 23) % 2 ^ 32).toNat := by
  rw [show (0xFF800000 : ℕ) = (2 ^ 9 - 1) * 2 ^ 23 by norm_num]
  have hand : ∀ t : ℕ, t &&& (2 ^ 9 - 1) * 2 ^ 23 = t / 2 ^ 23 % 2 ^ 9 * 2 ^ 23 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases h : 23 ≤ i
    · have : i - 23 + 23 = i := by omega
      simp [h, this, Bool.and_comm]
    · simp [h]
  rw [hand]
  unfold binadesOf
  simp only [reductionStart]
  omega

/-- The reduced code `n - K · 2^23` lies in `[0x3F2AAAAB, 0x3F2AAAAB + 2^23)`: values in `[c, 2c)`. -/
theorem logRed_range (n : ℕ) :
    reductionStart ≤ (n : ℤ) - binadesOf n * 2 ^ 23 ∧ (n : ℤ) - binadesOf n * 2 ^ 23 < reductionStart + 2 ^ 23 := by
  unfold binadesOf; simp only [reductionStart]; omega

/-- For a positive normal `y`, the reduced code is that of `y · 2^-K`. -/
theorem logRed_value {n : ℕ} {y : 𝕜} (hn : n < 2 ^ 31) (h : codeValue 𝕜 n = some y)
    (hy : (2 : 𝕜) ^ (-126 : ℤ) ≤ |y|) :
    codeValue 𝕜 ((n : ℤ) - binadesOf n * 2 ^ 23).toNat = some (y * 2 ^ (-binadesOf n)) := by
  have h1 := normal_of_le h hy
  have h2 := exponentOf_le h
  obtain ⟨lo, hi⟩ := logRed_range n
  simp only [reductionStart] at lo hi
  set K := binadesOf n
  set m := ((n : ℤ) - K * 2 ^ 23).toNat with hm
  have hmz : (m : ℤ) = (n : ℤ) - K * 2 ^ 23 := by rw [hm]; omega
  -- the reduction moves the exponent only
  have hmant : mantissaOf m = mantissaOf n := by unfold mantissaOf; omega
  have hexp : (exponentOf m : ℤ) = exponentOf n - K := by unfold exponentOf at *; omega
  have hm1 : 1 ≤ exponentOf m := by unfold exponentOf; omega
  have hm2 : exponentOf m ≤ 254 := by unfold exponentOf; omega
  have hsign : m / 2 ^ 31 = 0 := by omega
  have hsn : n / 2 ^ 31 = 0 := by omega
  unfold codeValue at h ⊢
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at h ⊢
  rw [Option.some.injEq] at h ⊢
  subst h
  rw [hsign, hsn, hmant, hexp]
  simp only [zero_ne_one, ite_false, one_mul]
  rw [mul_assoc, ← zpow_add₀ (by norm_num)]
  ring_nf

omit [FloorRing 𝕜] in
theorem code_value_expected : CodeValueExpected 𝕜 := by
  intro bits
  rw [number?_eq_decode]
  unfold codeValue decodeF32
  change (if expField bits.toNat = 255 then _ else if expField bits.toNat = 0 then _ else _) = _
  have fields : exponentOf bits.toNat = expField bits.toNat ∧ mantissaOf bits.toNat = mantField bits.toNat := ⟨rfl, rfl⟩
  rw [fields.1, fields.2]
  split_ifs <;> simp only [Option.map_none, Option.map_some] <;> push_cast <;> first | rfl | norm_num

theorem fields_expected : FieldsExpected 𝕜 := fun _ _ value =>
  ⟨exponentOf_le value, normal_of_le value, fun normal =>
    ⟨abs_normal value normal, log_normal value normal, clog_normal value normal⟩⟩

theorem powers_expected : PowersExpected 𝕜 :=
  ⟨fun _ => decode_pow2, fun _ _ value => ⟨fun large => ⟨expFloor value large, biasedExp value large⟩,
    expFloor_subnormal value, expCeil value⟩⟩

theorem reduction_expected : ReductionExpected 𝕜 := fun _ _ small value large => logRed_value small value large

theorem all_expected : AllExpected 𝕜 :=
  ⟨code_value_expected, fields_expected, powers_expected, reduction_expected, natural_code_expected⟩

/-- The reals, the field of the PTX error analysis. -/
theorem real_expected : AllExpected Real := all_expected

end AMDGPU.F32.AnyField
