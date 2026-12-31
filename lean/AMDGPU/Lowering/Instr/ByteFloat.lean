import AMDGPU.Lowering.Instr.ByteFloatSpec
import AMDGPU.Lowering.Instr.UnaryRows
import AMDGPU.Reconstruct.Numerics.StandardModel
import AMDGPU.Semantics.FloatCode

/-! Proofs for the conversions of FP8 and E5M2 codes. -/

namespace AMDGPU.Lowering.Rows

open F32 (decode order)
open Spec.Numerics (FloatFormat)

theorem byte_maxFinite (target : Target) : (target.fp8.maxFinite : ℚ) = match target with | .gfx950 => 448 | .gfx942 => 240 := by
  cases target <;> norm_num [Target.fp8, FloatFormat.e4m3fn, FloatFormat.e4m3fnuz, FloatFormat.maxFinite, FloatFormat.emax]

theorem largest_byte (target : Target) :
    order (decode (largestByte target)) = some (onLine (target.fp8.maxFinite)) ∧
      order (decode (largestByte target ^^^ 0x80000000)) =
        some (onLine (-target.fp8.maxFinite)) := by
  rw [byte_maxFinite]
  cases target <;> constructor <;> simp only [largestByte, F32.decode] <;> norm_num [F32.order, F32.signed]

theorem clamp_byte (target : Target) (dst : Nat) (a : VSrc) (r : Regs) :
    ∃ r', Run (clampByte target dst a) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ∀ p, order (decode (r.vsrc lane a)) = some p →
        order (decode (r'.vgpr dst)[lane]) =
          some (onLine (-target.fp8.maxFinite) ⊔ (onLine (target.fp8.maxFinite) ⊓ p))) ∧
      Keeps r r' [dst] [] := by
  obtain ⟨high, low⟩ := largest_byte target
  obtain ⟨r₁, value₁, run₁, writes₁, result₁, keeps₁⟩ := float_binary_expected target .min dst a (.scalar (.lit (largestByte target))) r
  obtain ⟨r₂, value₂, run₂, writes₂, result₂, keeps₂⟩ := float_binary_expected target .max dst (.vgpr dst)
    (.scalar (.lit (largestByte target ^^^ 0x80000000))) r₁
  refine ⟨r₂, run₁.append run₂, fun lane on p value => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
  have on₁ : r₁.exec[lane] = true := by rw [keeps₁.sameExec (by simp)]; exact on
  have first := result₁ lane p _ value high
  rw [← writes₁.active lane on] at first
  rw [writes₂.active lane on₁, result₂ lane _ _ first low, sup_comm, inf_comm]

theorem byte_back (target : Target) (code : BitVec (FloatCode.width target.fp8)) :
    ((code.setWidth 8).setWidth (FloatCode.width target.fp8)) = code := by
  cases target <;> exact (BitVec.setWidth_eq _).trans (BitVec.setWidth_eq _)

/-- The conversion of a number in the finite range. -/
theorem byte_rounded (target : Target) (word : Word) (exact : ℚ) (small : |exact| ≤ target.fp8.maxFinite)
    (value : order (decode word) = some (onLine exact)) :
    order (FloatCode.decode target.fp8 ((Fp8.ofF32 target false none word).setWidth _)) =
      some (onLine (target.fp8.round exact)) := by
  obtain ⟨s, m, finite, same⟩ : ∃ s m, decode word = .finite s m ∧ F32.signed s m = exact := by
    cases found : decode word with
    | nan => rw [found] at value; cases value
    | inf s => rw [found] at value; cases s <;> simp [order, onLine, ← WithBot.coe_top] at value
    | finite s m =>
      rw [found] at value
      refine ⟨s, m, rfl, ?_⟩
      simpa [order, onLine] using value
  have nonneg := F16.magnitude_nonneg finite
  have magnitude : |exact| = m := by rw [← same]; cases s <;> simp [F32.signed, abs_of_nonneg nonneg]
  have rounded : target.fp8.round m = |target.fp8.round exact| := by
    rw [← magnitude]
    exact (Rounding.abs_roundTo _ _ _).symm
  have range : |target.fp8.round exact| ≤ target.fp8.maxFinite :=
    Reconstruct.Numerics.abs_round_le_maxFinite target.fp8 (by cases target <;> decide) (by cases target <;> decide) exact
      (lt_of_le_of_lt small (lt_add_of_pos_right (target.fp8.maxFinite : ℚ) (by positivity)))
  have code : Fp8.ofF32 target false none word = Fp8.encode target s |target.fp8.round exact| := by
    simp only [Fp8.ofF32, Option.elim_none, finite, neg_zero, zpow_zero, mul_one, rounded]
    rw [ite_eq_left range]
  have found := FloatCode.rounded_has_code_expected target.fp8 (by cases target <;> decide) (by cases target <;> decide) s exact range
  rw [code, Fp8.encode, byte_back, found]
  have sign : target.fp8.round exact = F32.signed s |target.fp8.round exact| := by
    rw [← rounded, ← same]
    cases s
    · rfl
    · exact Rounding.roundTo_neg _ _ _
  change some _ = some _
  congr 3
  by_cases zero : target.fp8.round exact = 0
  · simp [zero, F32.signed]
  · conv_rhs => rw [sign]
    simp [zero]

theorem bytes_of (upper : Half) (high low : BitVec 8) :
    (upper ++ (high ++ low : Half) : Word).extractLsb' 8 8 = high ∧ (upper ++ (high ++ low : Half) : Word).extractLsb' 0 8 = low := by
  have outer := fun i => BitVec.getLsbD_append (x := upper) (y := (high ++ low : Half)) (i := i)
  have inner := fun i => BitVec.getLsbD_append (x := high) (y := low) (i := i)
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i small <;>
    rw [BitVec.getLsbD_extractLsb', decide_eq_true small, Bool.true_and]
  · refine (outer _).trans ((ite_eq_left (by omega)).trans ((inner _).trans ((ite_eq_right (by omega)).trans ?_)))
    rw [Nat.add_sub_cancel_left]
  · refine (outer _).trans ((ite_eq_left (by omega)).trans ((inner _).trans ((ite_eq_left (by omega)).trans ?_)))
    rw [Nat.zero_add]

theorem pack_bytes_expected : PackBytesExpected := by
  intro target dst temp a b r aSafe apart
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := clamp_byte target temp b r
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := clamp_byte target (temp + 1) a r₁
  let bytes (lane : Fin 64) : Half := Fp8.ofF32 target false none (r₂.vgpr (temp + 1))[lane] ++ Fp8.ofF32 target false none (r₂.vgpr temp)[lane]
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂) (instr := .packFp8 target false false dst temp (temp + 1) none)
    (value := fun lane => (r₂.vgpr dst)[lane].extractLsb' 16 16 ++ bytes lane) fun _ => rfl
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have saturates : ∀ (operand word : Word), (∀ p, order (decode operand) = some p → order (decode word) =
      some (onLine (-target.fp8.maxFinite) ⊔ (onLine (target.fp8.maxFinite) ⊓ p))) →
      SaturatesTo target (decode operand) (Fp8.ofF32 target false none word) := fun operand word clamped p value => by
    have positive : (0 : ℚ) ≤ target.fp8.maxFinite := by rw [byte_maxFinite]; cases target <;> norm_num
    obtain ⟨exact, bound, same⟩ : ∃ exact : ℚ, |exact| ≤ target.fp8.maxFinite ∧
        onLine exact =
          onLine (-target.fp8.maxFinite) ⊔ (onLine (target.fp8.maxFinite) ⊓ p) := by
      generalize (target.fp8.maxFinite : ℚ) = largest at positive
      induction p using WithBot.recBotCoe with
      | bot => exact ⟨-largest, by rw [abs_neg, abs_of_nonneg positive], by simp⟩
      | coe p =>
        induction p using WithTop.recTopCoe with
        | top => exact ⟨largest, by rw [abs_of_nonneg positive], by
            rw [WithBot.coe_top, inf_top_eq]
            exact (sup_eq_right.mpr (by exact_mod_cast (by linarith : -largest ≤ largest))).symm⟩
        | coe p =>
          refine ⟨-largest ⊔ (largest ⊓ p), ?_, by norm_cast⟩
          rw [abs_le]
          exact ⟨le_sup_left, sup_le (by linarith) inf_le_left⟩
    exact ⟨exact, same, byte_rounded target word exact bound (by rw [clamped p value, same])⟩
  refine ⟨r₃, fun lane => (r₂.vgpr dst)[lane].extractLsb' 16 16 ++ bytes lane, run₁.append (run₂.append run₃), fun lane => ?_,
    fun lane on => ?_, ((keeps₁.append keeps₂).append keeps₃).mono ?_ (by simp)⟩
  · rw [writes₃ lane, e₂, (keeps₁.append keeps₂).1 dst (by simp; omega)]
  · obtain ⟨upper, lower⟩ := bytes_of ((r₂.vgpr dst)[lane].extractLsb' 16 16)
      (Fp8.ofF32 target false none (r₂.vgpr (temp + 1))[lane]) (Fp8.ofF32 target false none (r₂.vgpr temp)[lane])
    beta_reduce
    rw [upper, lower]
    constructor
    · refine saturates _ _ fun p value => value₂ lane (by rw [e₁]; exact on) p ?_
      rw [keeps₁.sameSource a (fun index same member => aSafe (by rw [same, List.mem_singleton.mp member])) (by simp)]
      exact value
    · refine saturates _ _ fun p value => ?_
      rw [keeps₂.1 temp (by simp)]
      exact value₁ lane on p value
  · intro index member
    simp only [List.mem_append, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    tauto

/-! ### To binary16 -/

/-- Every FP8 number has a binary16 code. -/
theorem byte_exact (target : Target) (code : BitVec 8) :
    F16.roundValue (decode (Fp8.toF32 target none code)) = FloatCode.decode target.fp8 (code.setWidth _) := by
  rw [Fp8.toF32, F32.decode_withNaN]
  revert code
  cases target <;> decide +kernel

theorem unpack_bytes_expected : UnpackBytesExpected := by
  intro target dst temp a r apart
  obtain ⟨r₁, run₁, low₁, high₁, keeps₁⟩ := two_step (r := r) (instr := .unpackFp8 target false temp a none)
    (low := fun lane => Fp8.toF32 target none ((r.vgpr a)[lane].extractLsb' 0 8))
    (high := fun lane => Fp8.toF32 target none ((r.vgpr a)[lane].extractLsb' 8 8)) fun _ => rfl
  obtain ⟨r₂, value, run₂, writes₂, result₂, keeps₂⟩ := pack_half_expected target dst (temp + 2) (.vgpr (temp + 1)) (.vgpr temp) r₁
    (by simp)
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  refine ⟨r₂, value, run₁.append run₂, fun lane => ?_, fun lane on high => ?_, (keeps₁.append keeps₂).mono ?_ (by simp)⟩
  · rw [writes₂ lane, e₁, keeps₁.1 dst (by simp; omega)]
  · obtain ⟨upper, lower⟩ := result₂ lane
    cases high with
    | true =>
      refine upper.trans ?_
      change F16.roundValue (decode (r₁.vgpr (temp + 1))[lane]) = _
      rw [high₁.active lane on]
      exact byte_exact target _
    | false =>
      refine lower.trans ?_
      change F16.roundValue (decode (r₁.vgpr temp)[lane]) = _
      rw [low₁.active lane on]
      exact byte_exact target _
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member ⊢
    rcases member with (h | h) | h | h | h
    · exact .inr ⟨0, by omega, h.symm⟩
    · exact .inr ⟨1, by omega, h.symm⟩
    · exact .inl h
    · exact .inr ⟨2, by omega, h.symm⟩
    · exact .inr ⟨3, by omega, h.symm⟩

theorem short_float : ∀ byte : BitVec 8, F16.decode ((byte ++ (0 : BitVec 8) : BitVec 16)) =
    FloatCode.decode FloatFormat.e5m2 (byte.setWidth _) := by
  decide +kernel

/-- Both bytes of a half, each above a zero byte. -/
theorem spread_bytes (a : Word) : (((0xff &&& a) <<< 8) ||| ((0xff00 &&& a) <<< 16) : Word) =
    ((a.extractLsb' 8 8 ++ (0 : BitVec 8) : Half) ++ (a.extractLsb' 0 8 ++ (0 : BitVec 8) : Half) : Word) := by
  have low : ∀ i < 32, (0xff : Word).getLsbD i = decide (i < 8) := by decide
  have middle : ∀ i < 32, (0xff00 : Word).getLsbD i = decide (8 ≤ i ∧ i < 16) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i small
  have outer := BitVec.getLsbD_append (x := (a.extractLsb' 8 8 ++ (0 : BitVec 8) : Half))
    (y := (a.extractLsb' 0 8 ++ (0 : BitVec 8) : Half)) (i := i)
  have upper := BitVec.getLsbD_append (x := a.extractLsb' 8 8) (y := (0 : BitVec 8)) (i := i - 16)
  have lower := BitVec.getLsbD_append (x := a.extractLsb' 0 8) (y := (0 : BitVec 8)) (i := i)
  refine Eq.trans ?_ outer.symm
  have zero : ∀ i, (0 : BitVec 8).getLsbD i = false := fun i => by simp
  rw [upper, lower, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_and,
    low (i - 8) (by omega), middle (i - 16) (by omega), BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', zero, zero]
  rcases (by omega : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i ∧ i < 24 ∨ 24 ≤ i) with h | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · simp only [h, show i < 16 by omega, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, ite_true]
  · simp only [small, h', show ¬i < 8 by omega, show i - 8 < 8 by omega, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and, ite_true, ite_false, Nat.zero_add]
  · simp only [show ¬i < 8 by omega, show ¬i < 16 by omega, show i - 16 < 8 by omega, show ¬i - 8 < 8 by omega,
      show ¬(8 ≤ i - 16 ∧ i - 16 < 16) by omega, decide_true, decide_false, Bool.false_and, Bool.and_false, Bool.or_false,
      ite_true, ite_false]
  · simp only [small, show ¬i < 8 by omega, show ¬i < 16 by omega, show ¬i - 16 < 8 by omega, show ¬i - 8 < 8 by omega,
      show 8 ≤ i - 16 ∧ i - 16 < 16 by omega, show i - 16 - 8 < 8 by omega, show 8 + (i - 16 - 8) = i - 16 by omega, decide_true,
      decide_false, and_self, Bool.not_false, Bool.false_and, Bool.and_false, Bool.false_or, Bool.true_and, ite_false]

theorem spread_half (a : Word) : ((unpackShortFloats.eval [a] []).1.getD 0 0) = spreadBytes (BitVec.ofNat 16 (a.toNat % 2 ^ 16)) := by
  have byte : ∀ start, start + 8 ≤ 16 → (BitVec.ofNat 16 (a.toNat % 2 ^ 16)).extractLsb' start 8 = a.extractLsb' start 8 :=
    fun start inside => by
      have source : BitVec.ofNat 16 (a.toNat % 2 ^ 16) = a.extractLsb' 0 16 := by
        apply BitVec.eq_of_toNat_eq
        simp
      rw [source]
      apply BitVec.eq_of_getLsbD_eq
      intro i small
      simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, small, show start + i < 16 by omega, decide_true, Bool.true_and]
  rw [spreadBytes, byte 8 (by omega), byte 0 (by omega), ← spread_bytes]
  simp only [unpackShortFloats]
  evaluate
  rfl

theorem unpack_short_floats_expected : UnpackShortFloatsExpected := by
  constructor
  · refine implements_word (result := fun operands => some ([(spreadBytes (BitVec.ofNat 16 (operands.getD 0 0))).toNat], []))
      (by decide) rfl (by decide) rfl fun sources count => ?_
    rcases sources with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · cases count
    · have read : (values [.w16] [a]).getD 0 0 = a.toNat % 2 ^ 16 := rfl
      rw [read, ← spread_half]
      rfl
    · simp [regCount, RegWidth.regs] at count
  · intro byte
    refine (short_float byte).trans (congrArg _ ?_)
    exact BitVec.setWidth_eq _

end AMDGPU.Lowering.Rows
