import AMDGPU.Lowering.Instr.OcpBytesSpec
import AMDGPU.Lowering.Instr.ByteFloat
import AMDGPU.Lowering.Instr.OpsProof
import AMDGPU.Lowering.Instr.RoundOnce

/-! Proofs for the conversions of the OCP formats. -/

namespace AMDGPU.Lowering.Rows

open F32 (decode order signed)
open Spec.Numerics (FloatFormat roundTo roundEven)
open Rounding

/-! ### Half a number in the format with the larger bias -/

/-- The FNUZ format with the fields of the OCP one. -/
def OcpFormat.shifted : OcpFormat → FloatFormat
  | .e4m3 => .e4m3fnuz
  | .e5m2 => e5m2fnuz

theorem round_half (p : ℕ) (emin : ℤ) (x : ℚ) : roundTo p (emin - 1) (x / 2) = roundTo p emin x / 2 := by
  rcases eq_or_ne x 0 with rfl | nonzero
  · simp [roundTo_zero]
  have size : 0 < |x| := abs_pos.mpr nonzero
  have log : Int.log 2 |x / 2| = Int.log 2 |x| - 1 := by
    rw [abs_div, abs_of_pos (show (0 : ℚ) < 2 by norm_num)]
    have half : 0 < |x| / 2 := by positivity
    have step (k : ℤ) : (2 : ℚ) ^ k ≤ |x| / 2 ↔ (2 : ℚ) ^ (k + 1) ≤ |x| := by
      rw [zpow_add_one₀ two_ne_zero, le_div_iff₀ (by norm_num)]
    apply le_antisymm
    · have := (step _).mp ((two_zpow_le_iff half _).mpr le_rfl)
      have := (two_zpow_le_iff size _).mp this
      omega
    · refine (two_zpow_le_iff half _).mp ((step _).mpr ?_)
      rw [sub_add_cancel]
      exact (two_zpow_le_iff size _).mpr le_rfl
  have spacing : Spec.Numerics.ulp p (emin - 1) (x / 2) = Spec.Numerics.ulp p emin x / 2 := by
    rw [Spec.Numerics.ulp, Spec.Numerics.ulp, log, div_eq_mul_inv, ← zpow_sub_one₀ two_ne_zero]
    congr 1
    omega
  have pos := ulp_pos p emin x
  rw [roundTo, roundTo, spacing, div_div_div_cancel_right₀ two_ne_zero]
  ring

theorem round_tiny {p : ℕ} {emin : ℤ} {x : ℚ} (nonneg : 0 ≤ x) (small : x ≤ 2 ^ (-100 : ℤ)) (range : -98 ≤ emin - (p - 1)) :
    roundTo p emin x = 0 := by
  have large : (2 : ℚ) ^ (-98 : ℤ) ≤ Spec.Numerics.ulp p emin x := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have pos := ulp_pos p emin x
  have quotient : x / Spec.Numerics.ulp p emin x ≤ 1 / 4 := by
    rw [div_le_iff₀ pos]
    have : (2 : ℚ) ^ (-98 : ℤ) = 4 * 2 ^ (-100 : ℤ) := by norm_num
    linarith
  have zero : roundEven (x / Spec.Numerics.ulp p emin x) = 0 := by
    apply roundEven_unique
    · rw [Int.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      linarith
    · intro tie
      rw [Int.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at tie
      linarith
  rw [roundTo, zero, Int.cast_zero, mul_zero]

theorem ocp_facts (kind : OcpFormat) :
    kind.shifted.p = kind.format.p ∧ kind.shifted.emin = kind.format.emin - 1 ∧ kind.format.p ≤ 4 ∧ -14 ≤ kind.format.emin ∧
      kind.format.emin ≤ kind.format.emax ∧ (kind.format.nonFinite = .fn → 1 ≤ kind.format.mbits) ∧
      kind.format.nonFinite ≠ .fnuz ∧ (kind.format.maxFinite : ℚ) / 2 ≤ kind.shifted.maxFinite ∧
      (0 : ℚ) ≤ kind.format.maxFinite ∧ (kind.format.maxFinite : ℚ) ≤ 57344 := by
  cases kind <;> refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
    norm_num [OcpFormat.format, OcpFormat.shifted, e5m2fnuz, FloatFormat.e4m3fn, FloatFormat.e4m3fnuz, FloatFormat.e5m2,
      FloatFormat.maxFinite, FloatFormat.emax]

/-- The number that gfx942 converts, after its rounding. -/
theorem half_rounds (kind : OcpFormat) {word : Word} {s : Bool} {m : ℚ} (value : decode word = .finite s m)
    (small : m ≤ kind.format.maxFinite) :
    ∃ h : ℚ, decode (F32.mul .gfx942 word 0x3f000000) = .finite s h ∧ kind.shifted.round h = kind.format.round m / 2 := by
  obtain ⟨width, least, short, low, -, -, -, -, -, top⟩ := ocp_facts kind
  have nonneg := (F32.finite_nonneg value).1
  have product := F32.mul_expected .gfx942 word 0x3f000000
  have half : decode 0x3f000000 = .finite false (1 / 2) := by
    simp only [F32.decode]; norm_num
  have size (x : ℚ) : |signed s x| = |x| := by cases s <;> simp [signed]
  have exact : signed s m * signed false (1 / 2) = signed s (m / 2) := by cases s <;> simp [signed] <;> ring
  rw [value, half, F32.mulExpected] at product
  simp only [Bool.xor_false, exact] at product
  have fits : F32.NoOverflow (signed s (m / 2)) := by
    unfold F32.NoOverflow
    rw [size, abs_of_nonneg (by positivity), F32.maxFinite_eq]
    refine lt_of_le_of_lt (show m / 2 ≤ 57344 by linarith) ?_
    norm_num
  have result : decode (F32.mul .gfx942 word 0x3f000000) = .finite s |FloatFormat.fp32.round (signed s (m / 2))| := by
    rw [product, F32.rounded]
    split_ifs with zero
    · rw [zero]
      change _ = Value.finite s |roundTo 24 (-126) 0|
      rw [roundTo_zero, abs_zero]
    · congr 1
      have positive : 0 < m := lt_of_le_of_ne nonneg fun same => zero (by rw [← same]; cases s <;> simp [signed])
      have least : 0 ≤ m / 2 := by positivity
      cases s <;> simp [signed, positive, positive.le, least]
  refine ⟨_, result, ?_⟩
  have split : kind.shifted.round (m / 2) = kind.format.round m / 2 := by
    change roundTo kind.shifted.p kind.shifted.emin _ = roundTo kind.format.p kind.format.emin _ / 2
    rw [width, least]
    exact round_half _ _ _
  rcases le_or_gt (2 ^ (-125 : ℤ)) m with normal | tiny
  · obtain ⟨t, n, k, count, grid, -, same⟩ := number_grid word (signed s m) (by rw [F32.number?, value])
    have magnitude : m = n * 2 ^ (k - 23) := by
      have := congrArg abs same
      rw [size, abs_of_nonneg nonneg] at this
      rw [this]
      have least : (0 : ℚ) ≤ n * 2 ^ (k - 23) := by positivity
      cases t <;> simp only [signed, ite_true, ite_false, Bool.false_eq_true, abs_neg, abs_of_nonneg least]
    have high : -125 ≤ k := by
      by_contra below
      have : (n : ℚ) < 2 ^ 24 := by exact_mod_cast count
      have : m < 2 ^ 24 * 2 ^ (-149 : ℤ) := by
        rw [magnitude, show k - 23 = -149 by omega]
        exact mul_lt_mul_of_pos_right this (by positivity)
      have power : (2 : ℚ) ^ 24 * 2 ^ (-149 : ℤ) = 2 ^ (-125 : ℤ) := by norm_num
      linarith
    have moved : m / 2 = n * 2 ^ (k - 1 - 23) := by
      rw [magnitude, mul_div_assoc, div_eq_mul_inv, ← zpow_sub_one₀ two_ne_zero]
      congr 2; ring
    have kept := round_grid n (k - 1) count.le (by omega) s
    rw [← moved] at kept
    rw [kept, size, abs_of_nonneg (by positivity), split]
  · have rounded : |FloatFormat.fp32.round (signed s (m / 2))| ≤ 2 ^ (-100 : ℤ) := by
      change |roundTo 24 (-126) _| ≤ _
      rw [abs_roundTo, size, abs_of_nonneg (by positivity)]
      rcases nonneg.eq_or_lt with zero | positive
      · rw [← zero, zero_div, roundTo_zero]; positivity
      · have side := (F32.round_side (p := 24) (emin := -126) (by norm_num) 1 (-100) (by norm_num) (by norm_num)
          (show 0 < m / 2 by positivity)).2
        rw [Nat.cast_one, one_mul] at side
        refine side ?_
        have below : (2 : ℚ) ^ (-125 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        exact (half_le_self nonneg).trans (tiny.le.trans below)
    have left : kind.shifted.round |FloatFormat.fp32.round (signed s (m / 2))| = 0 := by
      change roundTo _ _ _ = 0
      exact round_tiny (abs_nonneg _) rounded (by rw [width, least]; omega)
    have right : kind.format.round m = 0 := by
      change roundTo _ _ _ = 0
      refine round_tiny nonneg (tiny.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) (by omega)
    rw [left, right, zero_div]

/-! ### The conversion of one number -/

/-- What the instruction makes of a word. -/
def ocpByte (target : Target) : OcpFormat → Word → BitVec 8
  | .e4m3 => Fp8.ofF32 target false none
  | .e5m2 => Fp8.bf8OfF32 target false

def ocpHalved (target : Target) (word : Word) : Word :=
  match target with
  | .gfx950 => word
  | .gfx942 => F32.mul .gfx942 word 0x3f000000

/-- `shifted_code` for one code, up to the sign of a zero. -/
def halfAgrees (kind : OcpFormat) (code : BitVec 8) : Bool :=
  match FloatCode.decode kind.format (code.setWidth _) with
  | .finite s m => decide (FloatCode.decode kind.format (((FloatCode.encode kind.shifted s (m / 2)).setWidth 8).setWidth _) =
      .finite (s && decide (m ≠ 0)) m)
  | _ => true

/-- The code of a finite OCP number is the FNUZ code of its half. -/
theorem shifted_code (kind : OcpFormat) (code : BitVec 8) :
    match FloatCode.decode kind.format (code.setWidth _) with
    | .finite s m => order (FloatCode.decode kind.format
        (((FloatCode.encode kind.shifted s (m / 2)).setWidth 8).setWidth _)) = some (onLine (signed s m))
    | _ => True := by
  have table : ∀ code : BitVec 8, halfAgrees kind code = true := by cases kind <;> decide +kernel
  have here := table code
  unfold halfAgrees at here
  cases value : FloatCode.decode kind.format (code.setWidth _) with
  | nan => trivial
  | inf => trivial
  | finite s m =>
    rw [value] at here
    simp only [decide_eq_true_eq] at here
    simp only [here]
    by_cases zero : m = 0
    · subst zero; cases s <;> simp [order, signed, onLine]
    · simp [order, zero, onLine]

theorem ocp_rounded (target : Target) (kind : OcpFormat) (word : Word) (exact : ℚ) (small : |exact| ≤ kind.format.maxFinite)
    (value : order (decode word) = some (onLine exact)) :
    order (FloatCode.decode kind.format ((ocpByte target kind (ocpHalved target word)).setWidth _)) =
      some (onLine (kind.format.round exact)) := by
  obtain ⟨s, m, finite, same⟩ : ∃ s m, decode word = .finite s m ∧ signed s m = exact := by
    cases found : decode word with
    | nan => rw [found] at value; cases value
    | inf s => rw [found] at value; cases s <;> simp [order, onLine, ← WithBot.coe_top] at value
    | finite s m =>
      rw [found] at value
      refine ⟨s, m, rfl, ?_⟩
      simpa [order, onLine] using value
  obtain ⟨-, -, -, -, span, fraction, signedZero, halfRange, -, -⟩ := ocp_facts kind
  have nonneg := (F32.finite_nonneg finite).1
  have magnitude : |exact| = m := by rw [← same]; cases s <;> simp [signed, abs_of_nonneg nonneg]
  have rounded : kind.format.round m = |kind.format.round exact| := by
    rw [← magnitude]
    exact (abs_roundTo _ _ _).symm
  have range : |kind.format.round exact| ≤ kind.format.maxFinite :=
    Reconstruct.Numerics.abs_round_le_maxFinite kind.format span fraction exact
      (lt_of_le_of_lt small (lt_add_of_pos_right (kind.format.maxFinite : ℚ) (by positivity)))
  have found := FloatCode.rounded_has_code_expected kind.format span fraction s exact range
  have sign : kind.format.round exact = signed s |kind.format.round exact| := by
    rw [← rounded, ← same]
    cases s
    · rfl
    · exact roundTo_neg _ _ _
  simp only [ne_eq, signedZero, not_false_eq_true, or_true, decide_true, Bool.and_true] at found
  have eight : ∀ code : BitVec (FloatCode.width kind.format), ((code.setWidth 8).setWidth (FloatCode.width kind.format)) = code := by
    cases kind <;> exact fun code => (BitVec.setWidth_eq _).trans (BitVec.setWidth_eq _)
  cases target with
  | gfx950 =>
    have code : ocpByte .gfx950 kind word = (FloatCode.encode kind.format s |kind.format.round exact|).setWidth 8 := by
      cases kind with
      | e4m3 =>
        change |FloatFormat.e4m3fn.round exact| ≤ FloatFormat.e4m3fn.maxFinite at range
        change FloatFormat.e4m3fn.round m = |FloatFormat.e4m3fn.round exact| at rounded
        simp only [ocpByte, Fp8.ofF32, Option.elim_none, finite, neg_zero, zpow_zero, mul_one, Target.fp8, rounded]
        rw [if_pos range]
        rfl
      | e5m2 =>
        change |FloatFormat.e5m2.round exact| ≤ FloatFormat.e5m2.maxFinite at range
        change FloatFormat.e5m2.round m = |FloatFormat.e5m2.round exact| at rounded
        simp only [ocpByte, Fp8.bf8OfF32, finite, Target.bf8, rounded]
        rw [if_pos range]
        rfl
    change order (FloatCode.decode kind.format ((ocpByte .gfx950 kind word).setWidth _)) = _
    rw [code, eight, found]
    exact congrArg (fun x => some (onLine x)) sign.symm
  | gfx942 =>
    obtain ⟨h, halved, half⟩ := half_rounds kind finite (magnitude ▸ small)
    have most : kind.shifted.round h ≤ kind.shifted.maxFinite := by
      rw [half, rounded]
      linarith
    have code : ocpByte .gfx942 kind (ocpHalved .gfx942 word) =
        (FloatCode.encode kind.shifted s (|kind.format.round exact| / 2)).setWidth 8 := by
      rw [← rounded, ← half]
      cases kind with
      | e4m3 =>
        change FloatFormat.e4m3fnuz.round h ≤ FloatFormat.e4m3fnuz.maxFinite at most
        simp only [ocpByte, ocpHalved, Fp8.ofF32, Option.elim_none, halved, neg_zero, zpow_zero, mul_one, Target.fp8]
        rw [if_pos most]
        rfl
      | e5m2 =>
        change e5m2fnuz.round h ≤ e5m2fnuz.maxFinite at most
        simp only [ocpByte, ocpHalved, Fp8.bf8OfF32, halved]
        exact if_pos most
    have entry := shifted_code kind ((FloatCode.encode kind.format s |kind.format.round exact|).setWidth 8)
    rw [eight, found] at entry
    rw [code]
    exact entry.trans (congrArg (fun x => some (onLine x)) sign.symm)

/-! ### The rows -/

theorem largest_ocp (kind : OcpFormat) :
    order (decode kind.largest) = some (onLine kind.format.maxFinite) ∧
      order (decode (kind.largest ^^^ 0x80000000)) = some (onLine (-kind.format.maxFinite)) := by
  cases kind <;> constructor <;> simp only [OcpFormat.largest, F32.decode] <;>
    norm_num [order, signed, OcpFormat.format, FloatFormat.e4m3fn, FloatFormat.e5m2, FloatFormat.maxFinite, FloatFormat.emax]

theorem clamped_line {largest : ℚ} (positive : 0 ≤ largest) (p : WithBot (WithTop ℚ)) :
    ∃ exact : ℚ, |exact| ≤ largest ∧ onLine exact = onLine (-largest) ⊔ (onLine largest ⊓ p) := by
  have ordered : -largest ≤ largest := by linarith
  have le {x y : ℚ} (below : x ≤ y) : onLine x ≤ onLine y := WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr below)
  induction p using WithBot.recBotCoe with
  | bot => exact ⟨-largest, by rw [abs_neg, abs_of_nonneg positive], by rw [inf_bot_eq, sup_bot_eq]⟩
  | coe p =>
    induction p using WithTop.recTopCoe with
    | top => exact ⟨largest, by rw [abs_of_nonneg positive], by rw [WithBot.coe_top, inf_top_eq, sup_eq_right.mpr (le ordered)]⟩
    | coe p =>
      change ∃ exact : ℚ, |exact| ≤ largest ∧ onLine exact = onLine (-largest) ⊔ (onLine largest ⊓ onLine p)
      rcases le_total largest p with above | below
      · exact ⟨largest, by rw [abs_of_nonneg positive], by rw [inf_eq_left.mpr (le above), sup_eq_right.mpr (le ordered)]⟩
      rw [inf_eq_right.mpr (le below)]
      rcases le_total (-largest) p with inside | under
      · exact ⟨p, abs_le.mpr ⟨inside, below⟩, by rw [sup_eq_right.mpr (le inside)]⟩
      · exact ⟨-largest, by rw [abs_neg, abs_of_nonneg positive], by rw [sup_eq_left.mpr (le under)]⟩

/-- The operand clamped and, on gfx942, halved. -/
theorem clamp_ocp (target : Target) (kind : OcpFormat) (dst : Nat) (a : VSrc) (r : Regs) :
    ∃ r', Run (clampOcp target kind dst a ++ halveOcp target dst) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        SaturatesIn kind.format (decode (r.vsrc lane a)) (ocpByte target kind (r'.vgpr dst)[lane])) ∧ Keeps r r' [dst] [] := by
  obtain ⟨high, low⟩ := largest_ocp kind
  obtain ⟨r₁, value₁, run₁, writes₁, result₁, keeps₁⟩ := float_binary_expected target .min dst a (.scalar (.lit kind.largest)) r
  obtain ⟨r₂, value₂, run₂, writes₂, result₂, keeps₂⟩ := float_binary_expected target .max dst (.vgpr dst)
    (.scalar (.lit (kind.largest ^^^ 0x80000000))) r₁
  have on₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have on₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans on₁
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ : ∃ r₃, Run (halveOcp target dst) r₂ r₃ ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r₃.vgpr dst)[lane] = ocpHalved target (r₂.vgpr dst)[lane]) ∧ Keeps r₂ r₃ [dst] [] := by
    cases target with
    | gfx950 => exact ⟨r₂, .nil _, fun _ _ => rfl, (Keeps.refl _).mono (by simp) (by simp)⟩
    | gfx942 =>
      obtain ⟨r₃, run, writes, keeps⟩ := vector_step (r := r₂)
        (instr := .fop2 .gfx942 .mul dst ⟨.vgpr dst, false⟩ ⟨.scalar (.lit 0x3f000000), false⟩)
        (value := fun lane => F32.mul .gfx942 (r₂.vgpr dst)[lane] 0x3f000000) fun _ => rfl
      exact ⟨r₃, run, fun lane on => writes.active lane (by rw [on₂]; exact on), keeps⟩
  refine ⟨r₃, (run₁.append run₂).append run₃, fun lane on p value => ?_,
    ((keeps₁.append keeps₂).append keeps₃).mono (by simp) (by simp)⟩
  have first := result₁ lane p _ value high
  rw [← writes₁.active lane on] at first
  have clamped := result₂ lane _ _ first low
  rw [← writes₂.active lane (by rw [on₁]; exact on), sup_comm, inf_comm] at clamped
  have positive := (ocp_facts kind).2.2.2.2.2.2.2.2.1
  obtain ⟨exact, bound, same⟩ : ∃ exact : ℚ, |exact| ≤ kind.format.maxFinite ∧
      onLine exact = onLine (-kind.format.maxFinite) ⊔ (onLine kind.format.maxFinite ⊓ p) := clamped_line positive p
  refine ⟨exact, same, ?_⟩
  rw [value₃ lane on]
  exact ocp_rounded target kind _ exact bound (by rw [clamped, same])

theorem pack_ocp_expected : PackOcpExpected := by
  intro target kind dst temp a b r aSafe apart
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := clamp_ocp target kind temp b r
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := clamp_ocp target kind (temp + 1) a r₁
  let bytes (lane : Fin 64) : Half := ocpByte target kind (r₂.vgpr (temp + 1))[lane] ++ ocpByte target kind (r₂.vgpr temp)[lane]
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂) (instr := packOcpBytes target kind dst temp)
    (value := fun lane => (r₂.vgpr dst)[lane].extractLsb' 16 16 ++ bytes lane) (by cases kind <;> exact fun _ => rfl)
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  refine ⟨r₃, fun lane => (r₂.vgpr dst)[lane].extractLsb' 16 16 ++ bytes lane, ?_, fun lane => ?_,
    fun lane on => ?_, ((keeps₁.append keeps₂).append keeps₃).mono ?_ (by simp)⟩
  · have run := run₁.append (run₂.append run₃)
    rw [packOcp]
    simpa only [List.append_assoc] using run
  · rw [writes₃ lane, e₂, (keeps₁.append keeps₂).1 dst (by simp; omega)]
  · obtain ⟨upper, lower⟩ := bytes_of ((r₂.vgpr dst)[lane].extractLsb' 16 16)
      (ocpByte target kind (r₂.vgpr (temp + 1))[lane]) (ocpByte target kind (r₂.vgpr temp)[lane])
    beta_reduce
    rw [upper, lower]
    refine ⟨?_, ?_, ?_⟩
    · have here := value₂ lane (by rw [e₁]; exact on)
      rwa [keeps₁.sameSource a (fun index same member => aSafe (by rw [same, List.mem_singleton.mp member])) (by simp)] at here
    · rw [keeps₂.1 temp (by simp)]
      exact value₁ lane on
    · rw [(keeps₁.append keeps₂).1 dst (by simp; omega)]
      apply BitVec.eq_of_getLsbD_eq
      intro i small
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [small]
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    tauto

/-! ### To binary16 -/

/-- The fields of a code as those of a binary16 code. -/
def ocpFields (byte : BitVec 8) : Half :=
  ((0x3f80 : Half) &&& ((byte ++ (0 : BitVec 8) : Half) >>> 1)) ||| ((0x8000 : Half) &&& (byte ++ (0 : BitVec 8) : Half))

theorem ocp_field_value : ∀ byte : BitVec 8, FloatCode.decode .e4m3fn byte ≠ .nan →
    F16.decode (F16.ofValue (F32.exactMul (F16.decode (ocpFields byte)) (F16.decode 0x5c00))) = FloatCode.decode .e4m3fn byte := by
  have table : ∀ byte : BitVec 8, (decide (FloatCode.decode .e4m3fn byte = .nan) || decide (F16.decode (F16.ofValue
      (F32.exactMul (F16.decode (ocpFields byte)) (F16.decode 0x5c00))) = FloatCode.decode .e4m3fn byte)) = true := by
    decide +kernel
  intro byte number
  simpa only [Bool.or_eq_true, decide_eq_true_eq, number, false_or] using table byte

theorem half_product (target : Target) (a b c : Half) :
    F16.decode (F16Op.mul.eval target a b c) = F16.decode (F16.ofValue (F32.exactMul (F16.decode a) (F16.decode b))) := by
  simp only [F16Op.eval]
  split_ifs with nan
  · exact (F16.decode_nan _).trans (decide_eq_true_eq.mp nan).symm
  · rfl

/-- The word that the integer instructions leave. -/
theorem ocp_word (a : Word) (high : Bool) :
    let spread : Word := ((0xff &&& a) <<< 8) ||| ((0xff00 &&& a) <<< 16)
    half (((0x3f803f80 : Word) &&& spread >>> 1) ||| ((0x80008000 : Word) &&& spread)) high =
      ocpFields (a.extractLsb' (if high then 8 else 0) 8) := by
  intro spread
  have whole : spread = _ := spread_bytes a
  rw [whole]
  obtain ⟨upper, high_byte⟩ : ∃ byte, a.extractLsb' 8 8 = byte := ⟨_, rfl⟩
  obtain ⟨lower, low_byte⟩ : ∃ byte, a.extractLsb' 0 8 = byte := ⟨_, rfl⟩
  rw [high_byte, low_byte]
  have masks : ∀ i < 16, (0x3f803f80 : Word).getLsbD i = (0x3f80 : Half).getLsbD i ∧
      (0x3f803f80 : Word).getLsbD (16 + i) = (0x3f80 : Half).getLsbD i ∧ (0x80008000 : Word).getLsbD i = (0x8000 : Half).getLsbD i ∧
      (0x80008000 : Word).getLsbD (16 + i) = (0x8000 : Half).getLsbD i := by decide
  have last : (0x3f80 : Half).getLsbD 15 = false := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i small
  have bits (j : Nat) := BitVec.getLsbD_append (x := (upper ++ (0 : BitVec 8) : Half)) (y := (lower ++ (0 : BitVec 8) : Half)) (i := j)
  obtain ⟨m₁, m₂, m₃, m₄⟩ := masks i small
  have next : (0x3f80 : Half).getLsbD i = true → i + 1 < 16 := fun set => by
    by_contra top
    rw [show i = 15 by omega, last] at set
    cases set
  rw [half, ocpFields, BitVec.getLsbD_extractLsb', decide_eq_true small, Bool.true_and]
  cases high
  · simp only [Bool.false_eq_true, ite_false, low_byte, Nat.zero_add, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      m₁, m₃]
    rw [(bits i).trans (ite_eq_left small)]
    cases set : (0x3f80 : Half).getLsbD i
    · simp only [Bool.false_and]
    · rw [(bits (1 + i)).trans (ite_eq_left (by have := next set; omega))]
  · simp only [ite_true, high_byte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, m₂, m₄]
    rw [(bits (16 + i)).trans (ite_eq_right (by omega)), Nat.add_sub_cancel_left]
    cases set : (0x3f80 : Half).getLsbD i
    · simp only [Bool.false_and]
    · rw [(bits (1 + (16 + i))).trans (ite_eq_right (by omega)), show 1 + (16 + i) - 16 = 1 + i by omega]

theorem unpack_ocp_expected : UnpackOcpExpected := by
  intro target dst temp a r away
  let lit (word : Word) : VSrc := .scalar (.lit word)
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r) (instr := .vop2 .and temp (lit 0xff00) a)
    (value := fun lane => 0xff00 &&& r.vsrc lane a) fun _ => rfl
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁) (instr := .vop2 .lshlrev temp (lit 16) (.vgpr temp))
    (value := fun lane => (r₁.vgpr temp)[lane] <<< 16) fun _ => rfl
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂) (instr := .vop2 .and (temp + 1) (lit 0xff) a)
    (value := fun lane => 0xff &&& r₂.vsrc lane a) fun _ => rfl
  let both (register : Nat) : HalfSrc × HalfSrc := (⟨.vgpr register, false, false⟩, ⟨.vgpr register, true, false⟩)
  let steps : List LaneStep := [
    .one (.vop3 .lshlOr temp (.vgpr (temp + 1)) (lit 8) (.vgpr temp)) temp fun view => view.word (temp + 1) <<< 8 ||| view.word temp,
    .one (.vop2 .lshrrev (temp + 1) (lit 1) (.vgpr temp)) (temp + 1) fun view => view.word temp >>> 1,
    .one (.vop2 .and (temp + 1) (lit 0x3f803f80) (.vgpr (temp + 1))) (temp + 1) fun view => 0x3f803f80 &&& view.word (temp + 1),
    .one (.vop2 .and temp (lit 0x80008000) (.vgpr temp)) temp fun view => 0x80008000 &&& view.word temp,
    .one (.vop2 .or temp (.vgpr (temp + 1)) (.vgpr temp)) temp fun view => view.word (temp + 1) ||| view.word temp,
    .one (.vop1 .mov (temp + 1) (lit 0x5c005c00)) (temp + 1) fun _ => 0x5c005c00,
    .one (.pkF16 target .mul dst (both temp) (both (temp + 1)) (⟨lit 0, false, false⟩, ⟨lit 0, false, false⟩)) dst fun view =>
      F16Op.mul.eval target (half (view.word temp) true) (half (view.word (temp + 1)) true) 0 ++
        F16Op.mul.eval target (half (view.word temp) false) (half (view.word (temp + 1)) false) 0]
  obtain ⟨r₄, run₄⟩ := lanes_plain steps (by
    simp only [steps, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun _ _ => rfl) rfl r₃
  have before := (keeps₁.append keeps₂).append keeps₃
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := before.sameExec (by simp)
  have value : ∀ lane : Fin 64, r.exec[lane] = true →
      let spread : Word := ((0xff &&& r.vsrc lane a) <<< 8) ||| ((0xff00 &&& r.vsrc lane a) <<< 16)
      let fields : Word := ((0x3f803f80 : Word) &&& spread >>> 1) ||| ((0x80008000 : Word) &&& spread)
      (r₄.vgpr dst)[lane] = F16Op.mul.eval target (half fields true) 0x5c00 0 ++ F16Op.mul.eval target (half fields false) 0x5c00 0 :=
    fun lane on => by
      have source : r₂.vsrc lane a = r.vsrc lane a :=
        (keeps₁.append keeps₂).sameSource a (fun index same member => away (by simp_all)) (by simp) lane
      have first : (r₃.vgpr temp)[lane] = (0xff00 &&& r.vsrc lane a) <<< 16 := by
        rw [keeps₃.1 temp (by simp), writes₂.active lane (by rw [e₁]; exact on), writes₁.active lane on]
      have second : (r₃.vgpr (temp + 1))[lane] = 0xff &&& r.vsrc lane a := by
        rw [writes₃.active lane (by rw [e₂]; exact on), source]
      refine (congrArg (fun view => view.word dst) (run₄.2.1 lane (by rw [e₃]; exact on))).trans ?_
      simp only [steps, runLanes, List.foldl, LaneStep.apply, ite_true, ite_false, Nat.left_eq_add, Nat.add_eq_left, one_ne_zero]
      change (F16Op.mul.eval target (half (_ &&& (((r₃.vgpr (temp + 1))[lane] <<< 8 ||| (r₃.vgpr temp)[lane]) >>> 1) |||
        _ &&& ((r₃.vgpr (temp + 1))[lane] <<< 8 ||| (r₃.vgpr temp)[lane])) true) _ _ ++ _ : Word) = _
      simp only [viewOf, first, second]
      rfl
  refine ⟨r₄, fun lane => (r₄.vgpr dst)[lane], ?_, fun lane => ?_, fun lane on high => ?_, (before.append run₄.2.2.2).mono ?_ ?_⟩
  · exact (run₁.append run₂).append (run₃.append run₄.1)
  · cases on : r.exec[lane] with
    | true => rfl
    | false =>
      have kept := run₄.2.2.1 lane (by rw [e₃]; exact on) dst
      simp only [Bool.false_eq_true, ite_false]
      rw [kept]
      have third := writes₃ lane
      by_cases one : dst = temp + 1
      · subst one
        rw [third, e₂, on]
        simp only [Bool.false_eq_true, ite_false]
        rw [(keeps₁.append keeps₂).1 (temp + 1) (by simp)]
      · rw [keeps₃.1 dst (by simpa using one)]
        by_cases two : dst = temp
        · subst two
          have w₂ := writes₂ lane
          have w₁ := writes₁ lane
          rw [e₁, on] at w₂
          rw [on] at w₁
          exact w₂.trans w₁
        · rw [(keeps₁.append keeps₂).1 dst (by simpa using two)]
  · intro code number
    have word := value lane on
    have fields := ocp_word (r.vsrc lane a) high
    beta_reduce
    rw [word]
    have product : ∀ x y : Half, half (x ++ y) high = if high then x else y := fun x y => by
      cases high
      · exact Ops.halves_low x y
      · exact Ops.halves_high x y
    rw [product]
    cases high <;> simp only [Bool.false_eq_true, ite_false, ite_true] at fields ⊢ <;> rw [fields, half_product] <;>
      exact ocp_field_value _ number
  · intro index member
    simp only [steps, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, LaneStep.words,
      List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    tauto
  · simp [steps, LaneStep.pairs]

end AMDGPU.Lowering.Rows
