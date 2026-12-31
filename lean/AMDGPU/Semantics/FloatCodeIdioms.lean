import AMDGPU.Semantics.FloatCode
import AMDGPU.Semantics.FloatCodeIdiomsSpec

namespace AMDGPU.F32

/-! The facts are proved on codes as natural numbers, where field arithmetic is linear. -/

/-- The exponent field of a 32-bit code. -/
def expField (n : ℕ) : ℕ := n / 2 ^ 23 % 2 ^ 8
/-- The mantissa field of a 32-bit code. -/
def mantField (n : ℕ) : ℕ := n % 2 ^ 23

/-- The value of an f32 code, by its fields; `none` for infinities and NaN. -/
def decodeF32 (n : ℕ) : Option ℚ :=
  let sign : ℚ := if n / 2 ^ 31 = 1 then -1 else 1
  if expField n = 255 then none
  else if expField n = 0 then some (sign * mantField n * 2 ^ (-149 : ℤ))
  else some (sign * (2 ^ 23 + mantField n) * 2 ^ ((expField n : ℤ) - 150))

theorem mantField_lt (n : ℕ) : mantField n < 2 ^ 23 := Nat.mod_lt _ (by positivity)

theorem pow2_pos (k : ℤ) : (0 : ℚ) < 2 ^ k := zpow_pos (by norm_num) k

theorem normal_pos (n : ℕ) (k : ℤ) : (0 : ℚ) < (2 ^ 23 + (mantField n : ℚ)) * 2 ^ k :=
  mul_pos (by positivity) (pow2_pos k)

/-! Normal values: their binade from the exponent field -/

theorem abs_normal {n : ℕ} {y : ℚ} (h : decodeF32 n = some y) (h1 : 1 ≤ expField n) :
    |y| = (2 ^ 23 + mantField n) * 2 ^ ((expField n : ℤ) - 150) := by
  unfold decodeF32 at h
  split_ifs at h with h255 h0 hs <;> simp only [Option.some.injEq] at h <;> try omega
  all_goals
    subst h
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ 23 + mantField n),
      abs_of_pos (pow2_pos ((expField n : ℤ) - 150))]
    simp

theorem expField_le {n : ℕ} {y : ℚ} (h : decodeF32 n = some y) : expField n ≤ 254 := by
  unfold decodeF32 at h
  have : expField n < 256 := Nat.mod_lt _ (by positivity)
  split_ifs at h <;> omega

/-- A value at least `2^-126` has a normal code. -/
theorem normal_of_le {n : ℕ} {y : ℚ} (h : decodeF32 n = some y) (hy : (2 : ℚ) ^ (-126 : ℤ) ≤ |y|) :
    1 ≤ expField n := by
  by_contra h0
  have h0 : expField n = 0 := by omega
  unfold decodeF32 at h
  rw [ite_eq_right (by omega), ite_eq_left h0, Option.some.injEq] at h
  subst h
  have hm : (mantField n : ℚ) < 2 ^ 23 := by exact_mod_cast mantField_lt n
  have : |(if n / 2 ^ 31 = 1 then -1 else 1 : ℚ) * mantField n * 2 ^ (-149 : ℤ)| < 2 ^ (-126 : ℤ) := by
    rw [abs_mul, abs_mul, abs_of_pos (pow2_pos (-149))]
    have hs : |(if n / 2 ^ 31 = 1 then -1 else 1 : ℚ)| = 1 := by split_ifs <;> simp
    rw [hs, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
      show (2 : ℚ) ^ (-126 : ℤ) = 2 ^ 23 * 2 ^ (-149 : ℤ) by
        rw [show (2 : ℚ) ^ 23 = 2 ^ (23 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num]
    gcongr
  linarith

theorem two_cast_zpow (k : ℤ) : ((2 : ℕ) : ℚ) ^ k = 2 ^ k := by norm_num

theorem zpow_split (e : ℤ) (k : ℕ) : (2 : ℚ) ^ (e - 150 + (k : ℤ)) = 2 ^ k * 2 ^ (e - 150) := by
  rw [show (2 : ℚ) ^ k = 2 ^ (k : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; ring_nf

/-- `⌊log₂|y|⌋` of a normal value is its exponent field less the bias. -/
theorem log_normal {n : ℕ} {y : ℚ} (h : decodeF32 n = some y) (h1 : 1 ≤ expField n) :
    Int.log 2 |y| = (expField n : ℤ) - 127 := by
  rw [abs_normal h h1]
  have hpos := normal_pos n ((expField n : ℤ) - 150)
  have hm : (mantField n : ℚ) < 2 ^ 23 := by exact_mod_cast mantField_lt n
  apply le_antisymm
  · rw [← Int.lt_add_one_iff, ← Int.lt_zpow_iff_log_lt (by norm_num) hpos]
    rw [two_cast_zpow, show (expField n : ℤ) - 127 + 1 = (expField n : ℤ) - 150 + (24 : ℕ) by push_cast; ring, zpow_split]
    exact mul_lt_mul_of_pos_right (by linarith) (pow2_pos _)
  · rw [← Int.zpow_le_iff_le_log (by norm_num) hpos]
    rw [two_cast_zpow, show (expField n : ℤ) - 127 = (expField n : ℤ) - 150 + (23 : ℕ) by push_cast; ring, zpow_split]
    exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (mantField n) : (0 : ℚ) ≤ mantField n)]) (pow2_pos _).le

/-- `⌈log₂|y|⌉` of a normal value: its exponent less the bias, one more unless it is a power of two. -/
theorem clog_normal {n : ℕ} {y : ℚ} (h : decodeF32 n = some y) (h1 : 1 ≤ expField n) :
    Int.clog 2 |y| = (expField n : ℤ) - 127 + (if mantField n = 0 then 0 else 1) := by
  rw [abs_normal h h1]
  have hpos := normal_pos n ((expField n : ℤ) - 150)
  have hm : (mantField n : ℚ) < 2 ^ 23 := by exact_mod_cast mantField_lt n
  split_ifs with h0
  · rw [h0, Nat.cast_zero, add_zero, ← zpow_split, ← two_cast_zpow, Int.clog_zpow (by norm_num)]
    ring
  · have hm1 : (1 : ℚ) ≤ mantField n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    apply le_antisymm
    · rw [← Int.le_zpow_iff_clog_le (by norm_num) hpos]
      rw [two_cast_zpow, show (expField n : ℤ) - 127 + 1 = (expField n : ℤ) - 150 + (24 : ℕ) by push_cast; ring, zpow_split]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow2_pos _).le
    · rw [show (expField n : ℤ) - 127 + 1 = ((expField n : ℤ) - 127) + 1 by ring, Int.add_one_le_iff,
        ← Int.zpow_lt_iff_lt_clog (by norm_num) hpos]
      rw [two_cast_zpow, show (expField n : ℤ) - 127 = (expField n : ℤ) - 150 + (23 : ℕ) by push_cast; ring, zpow_split]
      exact mul_lt_mul_of_pos_right (by linarith) (pow2_pos _)

/-- The code of a power of two: its exponent field alone. -/
theorem decode_pow2 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 254) :
    decodeF32 (e * 2 ^ 23) = some ((2 : ℚ) ^ ((e : ℤ) - 127)) := by
  have he : expField (e * 2 ^ 23) = e := by unfold expField; omega
  have hm : mantField (e * 2 ^ 23) = 0 := by unfold mantField; omega
  unfold decodeF32
  rw [he, hm, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [one_mul, Nat.cast_zero, add_zero, Option.some.injEq]
  rw [show (e : ℤ) - 127 = (e : ℤ) - 150 + (23 : ℕ) by push_cast; ring, zpow_split]

/-! The exponent field kept: `n & 0x7F800000` -/

theorem and_expMask (n : ℕ) : n &&& 0x7F800000 = expField n * 2 ^ 23 :=
  FloatCode.and_field n 23 8

/-- `n & 0x7F800000` is the code of `2^⌊log₂|y|⌋` for a normal `y`. -/
theorem expFloor {n : ℕ} {y : ℚ} (h : decodeF32 n = some y) (hy : (2 : ℚ) ^ (-126 : ℤ) ≤ |y|) :
    decodeF32 (n &&& 0x7F800000) = some ((2 : ℚ) ^ Int.log 2 |y|) := by
  have h1 := normal_of_le h hy
  rw [and_expMask, decode_pow2 h1 (expField_le h), log_normal h h1]

/-- Below the normals, `n & 0x7F800000` is 0. -/
theorem expFloor_subnormal {n : ℕ} {y : ℚ} (h : decodeF32 n = some y) (hy : |y| < (2 : ℚ) ^ (-126 : ℤ)) :
    n &&& 0x7F800000 = 0 := by
  rw [and_expMask]
  by_contra hne
  have h1 : 1 ≤ expField n := by
    rcases Nat.eq_zero_or_pos (expField n) with h0 | h0
    · rw [h0, zero_mul] at hne; exact absurd rfl hne
    · exact h0
  have := log_normal h h1
  have hpos : (0 : ℚ) < |y| := by
    rw [abs_normal h h1]; exact normal_pos n _
  have := (Int.zpow_le_iff_le_log (b := 2) (x := -126) (by norm_num) hpos).2 (by rw [log_normal h h1]; omega)
  push_cast at this
  linarith

/-! Rounded up first: `(n + 0x7FFFFF) & 0x7F800000`, the scale of an MXFP block -/

/-- `(n + 0x7FFFFF) & 0x7F800000`, the sum wrapping at 32 bits, is the code of `2^⌈log₂|y|⌉` for a
normal `y` at most `2^127`. -/
theorem expCeil {n : ℕ} {y : ℚ} (h : decodeF32 n = some y)
    (hy : (2 : ℚ) ^ (-126 : ℤ) ≤ |y|) (hy' : |y| ≤ (2 : ℚ) ^ (127 : ℤ)) :
    decodeF32 ((n + 0x7FFFFF) % 2 ^ 32 &&& 0x7F800000) = some ((2 : ℚ) ^ Int.clog 2 |y|) := by
  have h1 := normal_of_le h hy
  have h2 := expField_le h
  -- at most 2^127: below the top binade, or 2^127 itself
  have htop : expField n = 254 → mantField n = 0 := by
    intro h254
    by_contra hm0
    have hm1 : (1 : ℚ) ≤ mantField n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
    rw [abs_normal h h1, h254] at hy'
    have : (2 : ℚ) ^ (127 : ℤ) < (2 ^ 23 + (mantField n : ℚ)) * 2 ^ (((254 : ℕ) : ℤ) - 150) := by
      rw [show (127 : ℤ) = ((254 : ℕ) : ℤ) - 150 + (23 : ℕ) by norm_num, zpow_split]
      exact mul_lt_mul_of_pos_right (by linarith) (pow2_pos _)
    linarith
  set k : ℕ := if mantField n = 0 then 0 else 1 with hk
  have hfield : expField ((n + 0x7FFFFF) % 2 ^ 32) = expField n + k := by
    unfold expField mantField at *
    split_ifs at hk <;> omega
  have hk1 : expField n + k ≤ 254 := by
    unfold mantField at *
    split_ifs at hk <;> omega
  rw [and_expMask, hfield, decode_pow2 (by omega) hk1, clog_normal h h1]
  push_cast
  split_ifs at hk with hm0 <;> simp only [hk, hm0, ite_true, ite_false, Option.some.injEq] <;> push_cast <;> ring_nf

/-! Shifted down: the biased exponent as an integer -/

/-- `(n >> 23) & 255` is the exponent field. -/
theorem shr_and_expField (n : ℕ) : n / 2 ^ 23 &&& 255 = expField n := by
  rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- The exponent field of a normal value is `⌊log₂|y|⌋ + 127`. -/
theorem biasedExp {n : ℕ} {y : ℚ} (h : decodeF32 n = some y) (hy : (2 : ℚ) ^ (-126 : ℤ) ≤ |y|) :
    (expField n : ℤ) = Int.log 2 |y| + 127 := by
  rw [log_normal h (normal_of_le h hy)]; ring

/-! The reduction of a logarithm: `k = (n - 0x3F2AAAAB) & 0xFF800000`, `m = n - k` -/

/-- The code of the reduction's lower end, `c ≈ 2/3`. -/
abbrev logRedBase : ℕ := 0x3F2AAAAB

/-- The reduction's exponent of a code: `⌊(n - 0x3F2AAAAB) / 2^23⌋`. -/
def logRedExp (n : ℕ) : ℤ := ((n : ℤ) - logRedBase) / 2 ^ 23

/-- `(n - 0x3F2AAAAB) & 0xFF800000`, the difference wrapping at 32 bits, is `K · 2^23` wrapped. -/
theorem logRed_and (n : ℕ) (hn : n < 2 ^ 31) :
    ((n + 2 ^ 32 - logRedBase) % 2 ^ 32 &&& 0xFF800000 : ℕ) = ((logRedExp n * 2 ^ 23) % 2 ^ 32).toNat := by
  have mask (t : ℕ) : t &&& 0xFF800000 = t / 2 ^ 23 % 2 ^ 9 * 2 ^ 23 := FloatCode.and_field t 23 9
  rw [mask]
  unfold logRedExp
  simp only [logRedBase]
  omega

/-- The reduced code `n - K · 2^23` lies in `[0x3F2AAAAB, 0x3F2AAAAB + 2^23)`: values in `[c, 2c)`. -/
theorem logRed_range (n : ℕ) :
    logRedBase ≤ (n : ℤ) - logRedExp n * 2 ^ 23 ∧ (n : ℤ) - logRedExp n * 2 ^ 23 < logRedBase + 2 ^ 23 := by
  unfold logRedExp; simp only [logRedBase]; omega

/-- For a positive normal `y`, the reduced code is that of `y · 2^-K`. -/
theorem logRed_value {n : ℕ} {y : ℚ} (hn : n < 2 ^ 31) (h : decodeF32 n = some y)
    (hy : (2 : ℚ) ^ (-126 : ℤ) ≤ |y|) :
    decodeF32 ((n : ℤ) - logRedExp n * 2 ^ 23).toNat = some (y * 2 ^ (-logRedExp n)) := by
  have h1 := normal_of_le h hy
  have h2 := expField_le h
  obtain ⟨lo, hi⟩ := logRed_range n
  simp only [logRedBase] at lo hi
  set K := logRedExp n
  set m := ((n : ℤ) - K * 2 ^ 23).toNat with hm
  have hmz : (m : ℤ) = (n : ℤ) - K * 2 ^ 23 := by rw [hm]; omega
  -- the reduction moves the exponent only
  have hmant : mantField m = mantField n := by unfold mantField; omega
  have hexp : (expField m : ℤ) = expField n - K := by unfold expField at *; omega
  have hm1 : 1 ≤ expField m := by unfold expField; omega
  have hm2 : expField m ≤ 254 := by unfold expField; omega
  have hsign : m / 2 ^ 31 = 0 := by omega
  have hsn : n / 2 ^ 31 = 0 := by omega
  unfold decodeF32 at h ⊢
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h ⊢
  rw [Option.some.injEq] at h ⊢
  subst h
  rw [hsign, hsn, hmant, hexp]
  simp only [zero_ne_one, ite_false, one_mul]
  rw [mul_assoc, ← zpow_add₀ (by norm_num)]
  ring_nf

/-! ### Registers -/

theorem number?_eq_decode (bits : Word) : number? bits = decodeF32 bits.toNat := by
  have sign : bits.getLsbD 31 = decide (bits.toNat / 2 ^ 31 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have := bits.isLt
    congr 1
    apply propext
    omega
  have exponent : (bits.extractLsb' 23 8).toNat = expField bits.toNat := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    rfl
  have mantissa : (bits.extractLsb' 0 23).toNat = mantField bits.toNat := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    rfl
  simp only [number?, decode, decodeF32, sign, exponent, mantissa]
  split_ifs <;> simp_all [signed] <;> first | (left; ring) | ring

theorem exponent_mask_expected : ExponentMaskExpected := by
  intro bits
  have code : (VOp2.and.eval 0x7f800000 bits).toNat = bits.toNat &&& 0x7F800000 := by
    rw [VOp2.eval, BitVec.toNat_and, Nat.and_comm]
    rfl
  rw [code, and_expMask]
  rfl

theorem exponent_shift_expected : ExponentShiftExpected := by
  intro bits
  have code : (VOp2.and.eval 255 (VOp2.lshrrev.eval 23 bits)).toNat =
      bits.toNat / 2 ^ 23 &&& 255 := by
    simp only [VOp2.eval]
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.and_comm, Nat.shiftRight_eq_div_pow]
    rfl
  rw [code, shr_and_expField]
  rfl

theorem reduction_offset_expected : ReductionOffsetExpected := by
  intro bits
  have mask (t : ℕ) : t &&& 0xFF800000 = t / 2 ^ 23 % 2 ^ 9 * 2 ^ 23 := FloatCode.and_field t 23 9
  have base : reductionBase.toNat = 0x3F2AAAAB := rfl
  have maskValue : (0xff800000 : Word).toNat = 0xFF800000 := rfl
  rw [reductionOffset, VOp2.eval, BitVec.toNat_and, BitVec.toNat_sub, Nat.and_comm, maskValue, mask,
    reductionExponent, base]
  have := bits.isLt
  omega

theorem reduction_range_expected : ReductionRangeExpected := by
  intro bits
  have offset := reduction_offset_expected bits
  have base : reductionBase.toNat = 0x3F2AAAAB := rfl
  have reduced : ((bits - reductionOffset bits).toNat : ℤ) =
      bits.toNat - reductionExponent bits * 2 ^ 23 := by
    rw [BitVec.toNat_sub]
    simp only [reductionExponent, base] at *
    have := bits.isLt
    have := (reductionOffset bits).isLt
    omega
  refine ⟨reduced, ?_⟩
  simp only [reductionExponent, base] at *
  omega

theorem natural_code_expected : NaturalCodeExpected := fun n =>
  ⟨and_expMask n, shr_and_expField n, logRed_and n, logRed_range n⟩

theorem exponent_floor_expected : ExponentFloorExpected := by
  intro bits y h
  rw [number?_eq_decode] at h
  have code : (VOp2.and.eval 0x7f800000 bits).toNat = bits.toNat &&& 0x7F800000 := by
    rw [VOp2.eval, BitVec.toNat_and, Nat.and_comm]
    rfl
  constructor
  · intro normal
    rw [number?_eq_decode, code]
    exact expFloor h normal
  · intro small
    apply BitVec.eq_of_toNat_eq
    rw [code]
    exact expFloor_subnormal h small

theorem exponent_ceil_expected : ExponentCeilExpected := by
  intro bits y h normal top
  rw [number?_eq_decode] at h
  have code : (VOp2.and.eval 0x7f800000 (VOp2.addU32.eval 0x7fffff bits)).toNat =
      (bits.toNat + 0x7FFFFF) % 2 ^ 32 &&& 0x7F800000 := by
    simp only [VOp2.eval]
    rw [BitVec.toNat_and, BitVec.toNat_add, Nat.and_comm, Nat.add_comm]
    rfl
  rw [number?_eq_decode, code]
  exact expCeil h normal top

theorem biased_exponent_expected : BiasedExponentExpected := by
  intro bits y h normal
  rw [number?_eq_decode] at h
  have code : (VOp2.and.eval 255 (VOp2.lshrrev.eval 23 bits)).toNat =
      bits.toNat / 2 ^ 23 &&& 255 := by
    simp only [VOp2.eval]
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.and_comm, Nat.shiftRight_eq_div_pow]
    rfl
  rw [code, shr_and_expField]
  exact biasedExp h normal

theorem power_of_two_expected : PowerOfTwoExpected := by
  intro exponent low high
  have code : (VOp2.lshlrev.eval 23 exponent).toNat = exponent.toNat * 2 ^ 23 := by
    simp only [VOp2.eval]
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change exponent.toNat * 2 ^ 23 % 2 ^ 32 = _
    omega
  rw [number?_eq_decode, code]
  exact decode_pow2 low high

theorem log_reduction_expected : LogReductionExpected := by
  intro bits y h normal
  have pos : 0 < y := lt_of_lt_of_le (by positivity) normal
  have normal' : (2 : ℚ) ^ (-126 : ℤ) ≤ |y| := by rwa [abs_of_pos pos]
  rw [number?_eq_decode] at h
  have positive : bits.toNat < 2 ^ 31 := by
    by_contra negative
    have sign : bits.toNat / 2 ^ 31 = 1 := by have := bits.isLt; omega
    have normalField := normal_of_le h normal'
    unfold decodeF32 at h
    split_ifs at h <;> try omega
    have value := Option.some.inj h
    have := normal_pos bits.toNat ((expField bits.toNat : ℤ) - 150)
    linarith
  have offset : (reductionOffset bits).toNat =
      ((logRedExp bits.toNat * 2 ^ 23) % 2 ^ 32).toNat := by
    rw [← logRed_and bits.toNat positive, reductionOffset, VOp2.eval, BitVec.toNat_and,
      BitVec.toNat_sub, Nat.and_comm]
    have base : reductionBase.toNat = 0x3F2AAAAB := rfl
    have mask : (0xff800000 : Word).toNat = 0xFF800000 := rfl
    rw [base, mask, logRedBase,
      show 2 ^ 32 - 0x3F2AAAAB + bits.toNat = bits.toNat + 2 ^ 32 - 0x3F2AAAAB by omega]
  have range := logRed_range bits.toNat
  simp only [logRedBase] at range
  have kRange : -128 ≤ logRedExp bits.toNat ∧ logRedExp bits.toNat < 256 := by
    unfold logRedExp
    simp only [logRedBase]
    omega
  have reduced : (bits - reductionOffset bits).toNat =
      ((bits.toNat : ℤ) - logRedExp bits.toNat * 2 ^ 23).toNat := by
    rw [BitVec.toNat_sub, offset]
    omega
  have value := logRed_value positive h normal'
  refine ⟨logRedExp bits.toNat, ?_, ?_, ?_⟩
  · rw [BitVec.toInt_eq_toNat_cond, offset]
    split_ifs <;> omega
  · rw [number?_eq_decode, reduced]
    exact value
  · set m := ((bits.toNat : ℤ) - logRedExp bits.toNat * 2 ^ 23).toNat with hm
    have low : 0x3F2AAAAB ≤ m := by omega
    have high : m < 0x3F2AAAAB + 2 ^ 23 := by omega
    refine ⟨(2 ^ 23 + 2796203) * 2 ^ (-24 : ℤ), by decide +kernel, ?_⟩
    -- Codes of one sign are ordered as their values: the exponent field is 126 or 127.
    have fields : (expField m = 126 ∧ 2796203 ≤ mantField m) ∨
        (expField m = 127 ∧ mantField m < 2796203) := by
      unfold expField mantField
      omega
    have sign : ¬ m / 2 ^ 31 = 1 := by omega
    have mantissa : (mantField m : ℚ) < 8388608 := by exact_mod_cast mantField_lt m
    unfold decodeF32 at value
    rcases fields with ⟨e, f⟩ | ⟨e, f⟩
    · rw [e, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right sign] at value
      rw [← Option.some.inj value]
      have : (2796203 : ℚ) ≤ mantField m := by exact_mod_cast f
      norm_num
      constructor <;> linarith
    · rw [e, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right sign] at value
      rw [← Option.some.inj value]
      have : (mantField m : ℚ) < 2796203 := by exact_mod_cast f
      have := (Nat.cast_nonneg (mantField m) : (0 : ℚ) ≤ _)
      norm_num
      constructor <;> linarith

end AMDGPU.F32
