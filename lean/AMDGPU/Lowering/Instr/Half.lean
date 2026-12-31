import AMDGPU.Lowering.Instr.ConversionRows
import AMDGPU.Lowering.Instr.HalfSpec

/-! Proofs for binary16: rounding from binary32, exact widening to it, and the rows built on both. -/

namespace AMDGPU.F16

open Spec.Numerics Rounding

private def signBit (negative : Bool) : Half := if negative then 0x8000 else 0

theorem decode_fields (negative : Bool) (exponent fraction : ℕ)
    (he : exponent < 32) (hf : fraction < 2 ^ 10) :
    decode (signBit negative ||| BitVec.ofNat 16 (exponent * 2 ^ 10 + fraction)) =
      if exponent = 31 then if fraction = 0 then .inf negative else .nan
      else if exponent = 0 then .finite negative (fraction * (2 : ℚ) ^ (-24 : ℤ))
      else .finite negative ((fraction + 2 ^ 10) * (2 : ℚ) ^ ((exponent : ℤ) - 25)) := by
  have sign : (signBit negative ||| BitVec.ofNat 16 (exponent * 2 ^ 10 + fraction)).getLsbD 15 = negative := by
    rw [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (by omega), Bool.and_false]
    cases negative <;> simp [signBit]
  have high : ((signBit negative ||| BitVec.ofNat 16 (exponent * 2 ^ 10 + fraction)).extractLsb' 10 5).toNat =
      exponent := by
    have clear : (signBit negative).extractLsb' 10 5 = 0#5 := by cases negative <;> decide
    rw [BitVec.extractLsb'_or, clear, BitVec.zero_or, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega
  have low : ((signBit negative ||| BitVec.ofNat 16 (exponent * 2 ^ 10 + fraction)).extractLsb' 0 10).toNat =
      fraction := by
    have clear : (signBit negative).extractLsb' 0 10 = 0#10 := by cases negative <;> decide
    rw [BitVec.extractLsb'_or, clear, BitVec.zero_or, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega
  simp only [decode, sign, high, low]

theorem maxFinite_eq : (FloatFormat.fp16.maxFinite : ℚ) = 65504 := by
  norm_num [FloatFormat.maxFinite, FloatFormat.fp16, FloatFormat.emax]

theorem decode_encode_overflow (negative : Bool) {magnitude : ℚ}
    (large : FloatFormat.fp16.maxFinite < magnitude) :
    decode (encode negative magnitude) = .inf negative := by
  have code : encode negative magnitude = signBit negative ||| BitVec.ofNat 16 (31 * 2 ^ 10 + 0) := by
    simp only [encode, ite_eq_left large, signBit]
    rfl
  rw [code, decode_fields negative 31 0 (by norm_num) (by norm_num)]
  rfl

theorem decode_encode_zero (negative : Bool) : decode (encode negative 0) = .finite negative 0 := by
  cases negative <;> decide +kernel

theorem decode_encode (negative : Bool) (n : ℕ) (k : ℤ) (short : n ≤ 2 ^ 11) (grid : -14 ≤ k)
    (range : (n : ℚ) * 2 ^ (k - 10) ≤ FloatFormat.fp16.maxFinite) :
    decode (encode negative (n * 2 ^ (k - 10))) = .finite negative (n * 2 ^ (k - 10)) := by
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · rw [Nat.cast_zero, zero_mul]
    exact decode_encode_zero negative
  generalize value : (n : ℚ) * 2 ^ (k - 10) = q at range
  have qPos : 0 < q := by rw [← value]; positivity
  set e := max (Int.log 2 q) (-14) with exponent
  have top : e ≤ 15 := by
    have : q < 2 ^ (16 : ℤ) := lt_of_le_of_lt range (by rw [maxFinite_eq]; norm_num)
    have := (lt_two_zpow_iff qPos _).mp this
    omega
  obtain ⟨m, mShort, significand, subnormal⟩ :=
    normalize (mbits := 10) (emin := -14) qPos short grid value.symm
  rw [← exponent] at subnormal
  replace significand : q = m * 2 ^ (e - 10) := significand
  have quotient : (q / 2 ^ (e - 10)).floor.toNat = m := by
    rw [significand, mul_div_cancel_right₀ _ (two_zpow_pos _).ne']
    exact F32.floor_natCast m
  rcases lt_or_ge m (2 ^ 10) with small | large
  · have bottom := subnormal small
    have code : encode negative q = signBit negative ||| BitVec.ofNat 16 (0 * 2 ^ 10 + m) := by
      simp only [encode, ite_eq_right (not_lt.mpr range), signBit, ← exponent, quotient, ite_eq_left small]
      simp
    rw [code, decode_fields negative 0 m (by norm_num) small, significand, bottom]
    norm_num
  · have code : encode negative q =
        signBit negative ||| BitVec.ofNat 16 ((e + 15).toNat * 2 ^ 10 + (m - 2 ^ 10)) := by
      simp only [encode, ite_eq_right (not_lt.mpr range), signBit, ← exponent, quotient, ite_eq_right (not_lt.mpr large)]
      rw [show (e + 14).toNat * 2 ^ 10 + m = (e + 15).toNat * 2 ^ 10 + (m - 2 ^ 10) by omega]
    rw [code, decode_fields negative _ _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      significand, Nat.cast_sub large, Int.toNat_of_nonneg (by omega)]
    congr 1
    push_cast
    rw [show e + 15 - 25 = e - 10 by ring]
    ring

theorem decode_rounded (negative : Bool) (magnitude : ℚ) (nonneg : 0 ≤ magnitude) :
    decode (encode negative (FloatFormat.fp16.round magnitude)) = rounded negative magnitude := by
  unfold rounded
  split_ifs with large
  · exact decode_encode_overflow negative large
  · obtain ⟨n, short, value⟩ := abs_roundTo_grid 11 (-14) magnitude
    have grid : FloatFormat.fp16.round magnitude = n * 2 ^ (max (Int.log 2 |magnitude|) (-14) - 10) := by
      exact (abs_of_nonneg (roundTo_nonneg (p := 11) (emin := -14) nonneg)).symm.trans value
    rw [grid] at large ⊢
    exact decode_encode _ n _ short (le_max_right _ _) (not_lt.mp large)

theorem decode_nan (bits : {bits : Half // Half.isNaN16 bits}) : decode bits.val = .nan := by
  obtain ⟨bits, nan⟩ := bits
  revert nan
  revert bits
  decide +kernel

theorem magnitude_nonneg {bits : Word} {negative : Bool} {magnitude : ℚ}
    (value : F32.decode bits = .finite negative magnitude) : 0 ≤ magnitude := by
  simp only [F32.decode] at value
  split_ifs at value <;> cases value <;> positivity

/-- `f32_to_f16`: rounded once to nearest even, infinity above the largest number, and NaN to NaN. -/
theorem decode_ofF32 (target : Target) (bits : Word) :
    decode (ofF32 target bits) = match F32.decode bits with
      | .nan => .nan
      | .inf negative => .inf negative
      | .finite negative magnitude => rounded negative magnitude := by
  unfold ofF32
  split
  · rename_i h
    simp only [h, decode_nan]
  · rename_i negative h
    simp only [h]
    exact decode_encode_overflow negative (by rw [maxFinite_eq]; norm_num)
  · rename_i negative magnitude h
    simp only [h]
    exact decode_rounded negative magnitude (magnitude_nonneg h)

/-- A number with a short significand on the grid of binary32 has a code there. -/
theorem decode_exact_grid (negative : Bool) (n : ℕ) (k : ℤ) (short : n < 2 ^ 24) (low : -126 ≤ k) (high : k ≤ 127) :
    F32.decode (F32.ofExact (F32.signed negative (n * 2 ^ (k - 23))) negative) =
      .finite negative (n * 2 ^ (k - 23)) := by
  rw [F32.decode_ofExact]
  unfold F32.rounded
  rw [Lowering.Rows.round_grid n k short.le low negative]
  have fits := Lowering.Rows.grid_finite n k short low high negative
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · cases negative <;> simp [F32.signed]
  · have pos : (0 : ℚ) < n * 2 ^ (k - 23) := by positivity
    generalize (n : ℚ) * 2 ^ (k - 23) = q at pos fits
    cases negative with
    | false =>
      simp only [F32.signed, Bool.false_eq_true, ite_false] at fits ⊢
      rw [ite_eq_right pos.ne', ite_eq_left fits, abs_of_pos pos, decide_eq_false (not_lt.mpr pos.le)]
    | true =>
      simp only [F32.signed, ite_true] at fits ⊢
      rw [ite_eq_right (neg_ne_zero.mpr pos.ne'), ite_eq_left fits, abs_neg, abs_of_pos pos,
        decide_eq_true (neg_lt_zero.mpr pos)]

/-- `f16_to_f32` keeps every value. -/
theorem decode_toF32 (target : Target) (bits : Word) :
    F32.decode (toF32 target bits) = decode (bits.extractLsb' 0 16) := by
  unfold toF32
  rw [F32.decode_withNaN]
  generalize bits.extractLsb' 0 16 = half
  have exponent := (half.extractLsb' 10 5).isLt
  have fraction := (half.extractLsb' 0 10).isLt
  unfold decode
  dsimp only
  split_ifs with top inf small
  · exact F32.decode_encode_inf _
  · exact F32.decode_canonicalNaN
  · have value := decode_exact_grid (half.getLsbD 15) (half.extractLsb' 0 10).toNat (-1) (by omega) (by omega)
      (by omega)
    norm_num at value ⊢
    exact value
  · have value := decode_exact_grid (half.getLsbD 15) ((half.extractLsb' 0 10).toNat + 2 ^ 10)
      ((half.extractLsb' 10 5).toNat - 2) (by omega) (by omega) (by omega)
    rw [show ((half.extractLsb' 10 5).toNat : ℤ) - 2 - 23 = (half.extractLsb' 10 5).toNat - 25 by ring] at value
    push_cast at value
    exact value

end AMDGPU.F16

/-! ### Rows -/

namespace AMDGPU.Lowering.Rows

open F32 (decode)

theorem widen_half_expected : WidenHalfExpected := fun target _ _ _ =>
  float_result (fun _ => rfl) fun _ => F16.decode_toF32 target _

/-- `V_CVT_F16_F32` rounds once, also for infinities and NaN. -/
theorem decode_narrow (target : Target) (bits : Word) :
    F16.decode (F16.ofF32 target bits) = F16.roundValue (decode bits) := by
  rw [F16.decode_ofF32]
  cases decode bits <;> rfl

theorem extended_bit (code : Half) (i : Nat) : ((0 : Half) ++ code : Word).getLsbD i = code.getLsbD i := by
  refine (BitVec.getLsbD_append (x := (0 : Half)) (y := code) (i := i)).trans ?_
  split
  · rfl
  · rename_i outside
    exact (BitVec.getLsbD_zero ..).trans (BitVec.getLsbD_of_ge _ _ (not_lt.mp outside)).symm

theorem half_low (code : Half) : half ((0 : Half) ++ code) false = code := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [half, BitVec.getLsbD_extractLsb', extended_bit]
  simp [inside]

theorem half_high (code : Half) : half ((0 : Half) ++ code) true = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [half, BitVec.getLsbD_extractLsb', extended_bit]
  simp [inside]

theorem narrow_half_expected : NarrowHalfExpected := fun target _ _ _ =>
  float_result (fun _ => rfl) fun lane => by
    change F16.decode (half ((0 : Half) ++ F16.ofF32 target _) false) = _ ∧ half ((0 : Half) ++ F16.ofF32 target _) true = 0
    rw [half_low, half_high]
    exact ⟨decode_narrow target _, rfl⟩

/-- Two codes in one register. -/
theorem packed_halves (high low : Half) :
    half (VOp2.or.eval (VOp2.lshlrev.eval 16 ((0 : Half) ++ high)) ((0 : Half) ++ low)) true = high ∧
      half (VOp2.or.eval (VOp2.lshlrev.eval 16 ((0 : Half) ++ high)) ((0 : Half) ++ low)) false = low := by
  change half ((((0 : Half) ++ high : Word) <<< 16) ||| ((0 : Half) ++ low)) true = high ∧
    half ((((0 : Half) ++ high : Word) <<< 16) ||| ((0 : Half) ++ low)) false = low
  constructor <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i inside
    have below : 16 + i < 32 := by omega
    rw [half, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, extended_bit, extended_bit]
    simp [inside, below]

theorem fma_half_expected : FmaHalfExpected := by
  intro target dst temp a b c r bSafe cSafe cSafe'
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r) (instr := .fop1 target .cvtF32F16 temp ⟨a, false⟩)
    (value := fun lane => F16.toF32 target (r.vsrc lane a)) fun _ => rfl
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
    (instr := .fop1 target .cvtF32F16 (temp + 1) ⟨b, false⟩)
    (value := fun lane => F16.toF32 target (r₁.vsrc lane b)) fun _ => rfl
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂)
    (instr := .fop3 target .fma dst ⟨.vgpr temp, false⟩ ⟨.vgpr (temp + 1), false⟩ ⟨c, false⟩)
    (value := fun lane => F32.fma target (r₂.vgpr temp)[lane] (r₂.vgpr (temp + 1))[lane] (r₂.vsrc lane c)) fun _ => rfl
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have second : ∀ lane : Fin 64, r₁.vsrc lane b = r.vsrc lane b := fun lane =>
    keeps₁.sameSource b (fun index here outside => bSafe (by rw [here, List.mem_singleton.mp outside])) (by simp) lane
  have third : ∀ lane : Fin 64, r₂.vsrc lane c = r.vsrc lane c := fun lane =>
    (keeps₂.sameSource c (fun index here outside => cSafe' (by rw [here, List.mem_singleton.mp outside]))
      (by simp) lane).trans (keeps₁.sameSource c
      (fun index here outside => cSafe (by rw [here, List.mem_singleton.mp outside])) (by simp) lane)
  have all : Keeps r r₃ (dst :: [temp, temp + 1]) [] := by
    refine ((keeps₁.append keeps₂).append keeps₃).mono ?_ (by simp)
    intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    tauto
  refine ⟨r₃, fun lane => F32.fma target (F16.toF32 target (r.vsrc lane a)) (F16.toF32 target (r.vsrc lane b))
    (r.vsrc lane c), (run₁.append run₂).append run₃, fun lane => ?_, fun lane => ?_, all⟩
  · cases active : r.exec[lane] with
    | true =>
      simp only [ite_true]
      rw [writes₃.active lane (by rw [e₂]; exact active), third, keeps₂.1 temp (by simp),
        writes₁.active lane active, writes₂.active lane (by rw [e₁]; exact active), second]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [writes₃.inactive keeps₃ lane (by rw [e₂]; exact active), writes₂.inactive keeps₂ lane (by rw [e₁]; exact active),
        writes₁.inactive keeps₁ lane active]
  · beta_reduce
    rw [F32.fma_expected, F16.decode_toF32, F16.decode_toF32]
    rfl

theorem pack_half_expected : PackHalfExpected := by
  intro target dst temp a b r bSafe
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r) (instr := .fop1 target .cvtF16F32 temp ⟨a, false⟩)
    (value := fun lane => (0 : Half) ++ F16.ofF32 target (r.vsrc lane a)) fun _ => rfl
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
    (instr := .fop1 target .cvtF16F32 (temp + 1) ⟨b, false⟩)
    (value := fun lane => (0 : Half) ++ F16.ofF32 target (r₁.vsrc lane b)) fun _ => rfl
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂)
    (instr := .vop2 .lshlrev temp (.scalar (.lit 16)) (.vgpr temp))
    (value := fun lane => VOp2.lshlrev.eval 16 (r₂.vgpr temp)[lane]) fun _ => rfl
  obtain ⟨r₄, run₄, writes₄, keeps₄⟩ := vector_step (r := r₃)
    (instr := .vop2 .or dst (.vgpr temp) (.vgpr (temp + 1)))
    (value := fun lane => VOp2.or.eval (r₃.vgpr temp)[lane] (r₃.vgpr (temp + 1))[lane]) fun _ => rfl
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  have second : ∀ lane : Fin 64, r₁.vsrc lane b = r.vsrc lane b := fun lane =>
    keeps₁.sameSource b (fun index here outside => bSafe (by rw [here, List.mem_singleton.mp outside])) (by simp) lane
  have all : Keeps r r₄ (dst :: [temp, temp + 1]) [] := by
    refine (((keeps₁.append keeps₂).append keeps₃).append keeps₄).mono ?_ (by simp)
    intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    tauto
  refine ⟨r₄, fun lane => VOp2.or.eval (VOp2.lshlrev.eval 16 ((0 : Half) ++ F16.ofF32 target (r.vsrc lane a)))
    ((0 : Half) ++ F16.ofF32 target (r.vsrc lane b)), ((run₁.append run₂).append run₃).append run₄,
    fun lane => ?_, fun lane => ?_, all⟩
  · cases active : r.exec[lane] with
    | true =>
      simp only [ite_true]
      rw [writes₄.active lane (by rw [e₃]; exact active), writes₃.active lane (by rw [e₂]; exact active),
        keeps₃.1 (temp + 1) (by simp), keeps₂.1 temp (by simp),
        writes₁.active lane active, writes₂.active lane (by rw [e₁]; exact active), second]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [writes₄.inactive keeps₄ lane (by rw [e₃]; exact active), writes₃.inactive keeps₃ lane (by rw [e₂]; exact active),
        writes₂.inactive keeps₂ lane (by rw [e₁]; exact active), writes₁.inactive keeps₁ lane active]
  · beta_reduce
    rw [(packed_halves _ _).1, (packed_halves _ _).2]
    exact ⟨decode_narrow target _, decode_narrow target _⟩

theorem compare_half_expected : CompareHalfExpected := by
  intro target compare unordered a b
  unfold FloatCompare.result
  rw [F16.decode_toF32, F16.decode_toF32]
  rfl

end AMDGPU.Lowering.Rows
