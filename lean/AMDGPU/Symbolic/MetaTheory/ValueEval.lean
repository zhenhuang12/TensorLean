import AMDGPU.Symbolic.MetaTheory.Representable
import AMDGPU.Symbolic.MetaTheory.TermEval
import AMDGPU.Symbolic.Rounding
import AMDGPU.Symbolic.ValueEval
import Mathlib.Tactic.IntervalCases

/-!
How the exact reading of a term relates to its bits. An operation that rounds does so once, from its
exact result on the values of its operands. Where nothing rounds, the exact value is the value of
the bits.
-/

namespace AMDGPU.Symbolic

theorem signed_abs (x : ℚ) : F32.signed (decide (x < 0)) |x| = x := by
  unfold F32.signed
  by_cases negative : x < 0
  · simp [negative, abs_of_neg negative]
  · simp [negative, abs_of_nonneg (not_lt.mp negative)]

/-- The sum before rounding. An exact zero is negative if both operands are. -/
def exactAdd : Value → Value → Value
  | .nan, _ | _, .nan => .nan
  | .inf a, .inf b => if a = b then .inf a else .nan
  | .inf a, _ | _, .inf a => .inf a
  | .finite a x, .finite b y =>
    let sum := F32.signed a x + F32.signed b y
    if sum = 0 then .finite (a && b) 0 else .finite (sum < 0) |sum|

theorem addValue_eq (a b : Value) : F32.addValue a b = F32.ofValue (exactAdd a b) := by
  cases a <;> cases b <;> simp only [F32.addValue, exactAdd, F32.ofValue]
  · split <;> rfl
  · rename_i a x b y
    by_cases zero : F32.signed a x + F32.signed b y = 0
    · rw [zero, ite_eq_left rfl]
      have : F32.signed (a && b) 0 = 0 := by unfold F32.signed; split <;> simp
      simp only [this]
    · rw [ite_eq_right zero]
      dsimp only
      rw [signed_abs]
      unfold F32.ofExact
      rw [ite_eq_right zero, ite_eq_right zero]

theorem signed_zero (negative : Bool) : F32.signed negative 0 = 0 := by cases negative <;> rfl

theorem signed_neg_iff {negative : Bool} {x : ℚ} (nonneg : 0 ≤ x) (nonzero : x ≠ 0) :
    F32.signed negative x < 0 ↔ negative = true := by
  have : 0 < x := lt_of_le_of_ne nonneg (Ne.symm nonzero)
  cases negative <;> simp [F32.signed, this, this.le]

/-- The magnitude of a decoded value is not negative. -/
def Nonneg : Value → Prop
  | .finite _ x => 0 ≤ x
  | _ => True

theorem decode_nonneg (bits : Word) : Nonneg (F32.decode bits) := by
  unfold F32.decode
  dsimp only
  split
  · split <;> trivial
  · split <;> simp only [Nonneg] <;> positivity

theorem ofValue_exactAdd (a b : Value) :
    Exact.ofValue (exactAdd a b) = (Exact.ofValue a).add (Exact.ofValue b) := by
  cases a <;> cases b <;> simp only [exactAdd, Exact.ofValue, Exact.add]
  · rename_i a b
    by_cases h : a = b <;> simp [h]
  · rename_i a x b y
    by_cases zero : F32.signed a x + F32.signed b y = 0
    · rw [ite_eq_left zero]
      simp only [signed_zero]
      rw [← Rat.cast_add, zero]
    · rw [ite_eq_right zero]
      dsimp only
      rw [signed_abs, Rat.cast_add]

theorem signed_mul (a b : Bool) (x y : ℚ) :
    F32.signed (a ^^ b) (x * y) = F32.signed a x * F32.signed b y := by
  cases a <;> cases b <;> simp [F32.signed]

theorem ofValue_exactMul {a b : Value} (ha : Nonneg a) (hb : Nonneg b) :
    Exact.ofValue (F32.exactMul a b) = (Exact.ofValue a).mul (Exact.ofValue b) := by
  have times (negative sign : Bool) (x : ℚ) (nonneg : 0 ≤ x) :
      Exact.ofValue (if x = 0 then .nan else .inf (negative ^^ sign)) =
        Exact.infTimes negative (F32.signed sign x : ℚ) := by
    unfold Exact.infTimes
    by_cases zero : x = 0
    · subst zero
      simp [signed_zero, Exact.ofValue]
    · have signed : ((F32.signed sign x : ℚ) : ℝ) ≠ 0 := by
        cases sign <;> simpa [F32.signed] using zero
      have negative' : decide (((F32.signed sign x : ℚ) : ℝ) < 0) = sign := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff, Rat.cast_lt_zero]
        exact signed_neg_iff nonneg zero
      simp only [if_neg zero, if_neg signed, negative', Exact.ofValue]
  cases a <;> cases b <;> simp only [F32.exactMul, Exact.mul, Exact.ofValue]
  · exact times _ _ _ hb
  · exact times _ _ _ ha
  · rw [signed_mul, Rat.cast_mul]

/-- Addition rounds the exact sum. -/
theorem add_rounds (target : Target) (a b : Word) :
    RoundsTo ((Exact.ofBits a).add (.ofBits b)) (F32.add target a b) :=
  ⟨_, ofValue_exactAdd _ _, by rw [F32.decode_add, addValue_eq]⟩

/-- Multiplication rounds the exact product. -/
theorem mul_rounds (target : Target) (a b : Word) :
    RoundsTo ((Exact.ofBits a).mul (.ofBits b)) (F32.mul target a b) :=
  ⟨_, ofValue_exactMul (decode_nonneg a) (decode_nonneg b), F32.decode_mul target a b⟩

/-- A fused multiply-add rounds the exact result once. -/
theorem fma_rounds (target : Target) (a b c : Word) :
    RoundsTo (((Exact.ofBits a).mul (.ofBits b)).add (.ofBits c)) (F32.fma target a b c) :=
  ⟨exactAdd (F32.exactMul (F32.decode a) (F32.decode b)) (F32.decode c),
    by rw [ofValue_exactAdd, ofValue_exactMul (decode_nonneg a) (decode_nonneg b)]; rfl,
    by rw [F32.decode_fma, addValue_eq]⟩

/-- `V_LDEXP_F32` rounds the exact multiple once. -/
theorem ldexp_rounds (target : Target) (a power : Word) :
    RoundsTo ((Exact.ofBits a).scale power.toInt) (F32.ldexp target a power) := by
  unfold RoundsTo F32.ldexp Exact.ofBits
  rw [F32.decode_withNaN]
  unfold F32.scale
  cases h : F32.decode a with
  | nan => exact ⟨.nan, rfl, rfl⟩
  | inf negative =>
    refine ⟨.inf negative, rfl, ?_⟩
    dsimp only
    rw [h]
    cases negative <;> decide +kernel
  | finite negative magnitude =>
    refine ⟨.finite negative (magnitude * 2 ^ power.toInt), ?_, ?_⟩
    · cases negative <;> simp [Exact.ofValue, Exact.scale, F32.signed]
    · have : F32.signed negative (magnitude * 2 ^ power.toInt) =
          F32.signed negative magnitude * 2 ^ power.toInt := by
        cases negative <;> simp [F32.signed]
      simp only [F32.ofValue, this]

/-- `V_DIV_SCALE_F32` rounds its exact reading once, for every operand and device. -/
theorem divScale_rounds (target : Target) (a d n : Word) :
    RoundsTo (.divScale a (F32.divScale target a d n).1 (.ofBits a)) (F32.divScale target a d n).1 := by
  generalize (F32.divScale target a d n).1 = result
  unfold Exact.divScale
  split
  · rename_i same; rw [same]; exact holds_itself a
  · split
    · rename_i scaled
      obtain ⟨value, exact, decoded⟩ := ldexp_rounds .gfx950 a 64
      refine ⟨value, exact, ?_⟩
      rw [← decoded, scaled, F32.ldexp, F32.decode_withNaN]
      rfl
    · exact holds_itself result

/-- `V_DIV_FMAS_F32` without scaling rounds the exact sum once, unless the result is denormal. -/
theorem divFmas_rounds (target : Target) (a b c : Word)
    (normal : F32.isDenormal (F32.fma target a b c) = false) :
    RoundsTo (((Exact.ofBits a).mul (.ofBits b)).add (.ofBits c)) (F32.divFmas target false a b c) := by
  obtain ⟨value, exact, decoded⟩ := fma_rounds target a b c
  refine ⟨value, exact, ?_⟩
  simp only [F32.divFmas, normal, Bool.or_self, Bool.false_eq_true, ite_false]
  rw [F32.decode_withNaN, decoded]

/-- `V_DIV_FIXUP_F32` gives its exact reading, where the denominator is not zero and the quotient is not
far below the binary32 range. A NaN from the steps before is left to the device. -/
theorem divFixup_exact (target : Target) (value d n : Word) (nonzero : Exact.ofBits d ≠ .finite 0)
    (exponents : F32.exponent d ≤ F32.exponent n + 150) {v : ℝ} (number : Exact.ofBits value = .finite v) :
    Exact.ofBits (F32.divFixup target value d n) =
      .fixup (.ofBits value) (.ofBits d) (.ofBits n) := by
  obtain ⟨special, regular⟩ := F32.div_fixup_expected target value d n
  have holdsN := decode_nonneg n
  have holdsD := decode_nonneg d
  have holdsV := decode_nonneg value
  rw [number]
  unfold Exact.ofBits at nonzero number ⊢
  have zero {s : Bool} {x : ℚ} : ((F32.signed s x : ℚ) : ℝ) = 0 ↔ x = 0 := by
    cases s <;> simp [F32.signed]
  have sign {s : Bool} {x : ℚ} (nonneg : 0 ≤ x) (ne : x ≠ 0) :
      decide (((F32.signed s x : ℚ) : ℝ) < 0) = s := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Rat.cast_lt_zero]
    exact signed_neg_iff nonneg ne
  cases dn : F32.decode n with
  | nan =>
    rw [special .nan (by rw [dn]; rfl)]
    cases F32.decode d <;> rfl
  | inf a =>
    cases dd : F32.decode d with
    | nan => rw [special .nan (by rw [dn, dd]; rfl)]; rfl
    | inf b => rw [special .nan (by rw [dn, dd]; rfl)]; rfl
    | finite b y =>
      rw [dd] at nonzero holdsD
      have ne : y ≠ 0 := fun eq => nonzero (by simp only [Exact.ofValue, eq, signed_zero, Rat.cast_zero])
      rw [special (.inf (a ^^ b)) (by rw [dn, dd]; rfl)]
      simp only [Exact.ofValue, Exact.fixup, Exact.div, zero, ne, ite_false, sign holdsD ne]
  | finite a x =>
    rw [dn] at holdsN
    cases dd : F32.decode d with
    | nan => rw [special .nan (by rw [dn, dd]; rfl)]; rfl
    | inf b =>
      rw [special (.finite (a ^^ b) 0) (by rw [dn, dd]; rfl)]
      simp only [Exact.ofValue, Exact.fixup, Exact.div, signed_zero, Rat.cast_zero]
    | finite b y =>
      rw [dd] at nonzero holdsD
      have ne : y ≠ 0 := fun eq => nonzero (by simp only [Exact.ofValue, eq, signed_zero, Rat.cast_zero])
      by_cases none : x = 0
      · rw [special (.finite (a ^^ b) 0) (by rw [dn, dd]; simp [F32.specialQuotient, ne, none])]
        simp only [Exact.ofValue, Exact.fixup, Exact.div, signed_zero, Rat.cast_zero, zero, none, ne,
          true_or, ite_true, ite_false, zero_div]
      · cases dv : F32.decode value with
        | nan => rw [dv] at number; cases number
        | inf => rw [dv] at number; cases number
        | finite s m =>
          rw [dv] at number holdsV
          replace holdsV : 0 ≤ m := holdsV
          cases number
          rw [regular a b x y dn dd none ne exponents s m dv]
          simp only [Exact.ofValue, Exact.fixup, zero, none, ne, or_self, ite_false, sign holdsN none,
            sign holdsD ne]
          have size : |((F32.signed s m : ℚ) : ℝ)| = m := by
            rw [← Rat.cast_abs, abs_signed holdsV]
          rw [size]
          cases a <;> cases b <;> simp [F32.signed]

/-- The conversions from integers round the integer once. -/
theorem ofInt_rounds (value : ℤ) : RoundsTo (.finite value) (F32.ofInt value) := by
  refine ⟨.finite (decide ((value : ℚ) < 0)) |(value : ℚ)|, ?_, ?_⟩
  · simp only [Exact.ofValue, signed_abs, Rat.cast_intCast]
  · simp only [F32.ofValue, signed_abs, F32.ofInt]
    unfold F32.ofExact
    split
    · rename_i zero
      simp [zero]
    · rfl

/-- What a target's approximate operations return for operands that are not denormal, if they are as
accurate as documented. -/
theorem approx_within {target : Target} (accurate : Approximate (device target)) {bits : Word}
    {value : ℚ} (normal : NormalValue bits value) :
    Exact.ofBits bits = .finite value ∧
      (∃ x, Exact.approx .exp (.finite value) = .finite x ∧
        WithinUlp x (ApproxOp.exp.eval target bits)) ∧
      (0 < value → value ≠ 1 → ∃ x, Exact.approx .log (.finite value) = .finite x ∧
        WithinUlp x (ApproxOp.log.eval target bits)) ∧
      (value ≠ 0 → ∃ x, Exact.approx .rcp (.finite value) = .finite x ∧
        WithinUlp x (ApproxOp.rcp.eval target bits)) := by
  refine ⟨?_, ⟨_, rfl, accurate.exp bits value normal⟩, fun positive not_one => ?_, fun nonzero => ?_⟩
  · obtain ⟨negative, magnitude, decoded, _, rfl⟩ := normal
    simp only [Exact.ofBits, decoded, Exact.ofValue]
  · have above : (0 : ℝ) < value := by exact_mod_cast positive
    refine ⟨Real.logb 2 value, ?_, accurate.log bits value normal positive not_one⟩
    simp only [Exact.approx, Exact.log, if_neg above.ne', if_neg above.not_gt]
  · have : (value : ℝ) ≠ 0 := by exact_mod_cast nonzero
    refine ⟨1 / value, ?_, accurate.rcp bits value normal⟩
    simp only [Exact.approx, Exact.div, if_neg this]

theorem neg_exact (target : Target) (a : Word) :
    Exact.ofBits (F32.negate target a) = (Exact.ofBits a).neg := by
  unfold Exact.ofBits F32.negate
  rw [F32.decode_withNaN]
  have exponent : (a ^^^ 0x80000000).extractLsb' 23 8 = a.extractLsb' 23 8 := by
    refine BitVec.eq_of_getLsbD_eq fun i h => ?_
    interval_cases i <;> simp [BitVec.getLsbD_extractLsb']
  have mantissa : (a ^^^ 0x80000000).extractLsb' 0 23 = a.extractLsb' 0 23 := by
    refine BitVec.eq_of_getLsbD_eq fun i h => ?_
    interval_cases i <;> simp [BitVec.getLsbD_extractLsb']
  have sign : (a ^^^ 0x80000000).getLsbD 31 = !a.getLsbD 31 := by simp
  unfold F32.decode
  rw [exponent, mantissa, sign]
  dsimp only
  split
  · split <;> rfl
  · split <;> cases a.getLsbD 31 <;> simp [Exact.ofValue, Exact.neg, F32.signed]

theorem less_exact (a b : Word) :
    F32.less a b = true ↔ (Exact.ofBits a).less (Exact.ofBits b) := by
  unfold F32.less Exact.ofBits
  cases F32.decode a <;> cases F32.decode b <;>
    simp [F32.lessValue, Exact.ofValue, Exact.less]

theorem isZero_exact {a : Word} (zero : F32.isZero a = true) : Exact.ofBits a = .finite 0 := by
  have h : a &&& 0x7fffffff = 0 := beq_iff_eq.mp zero
  have bits (i : Nat) (lt : i < 31) : a.getLsbD i = false := by
    have bit := congrArg (fun w : Word => w.getLsbD i) h
    interval_cases i <;> simpa using bit
  have exponent : a.extractLsb' 23 8 = 0 := BitVec.eq_of_getLsbD_eq fun i lt => by
    simp [BitVec.getLsbD_extractLsb', bits (23 + i) (by omega)]
  have mantissa : a.extractLsb' 0 23 = 0 := BitVec.eq_of_getLsbD_eq fun i lt => by
    simp [BitVec.getLsbD_extractLsb', bits i (by omega)]
  unfold Exact.ofBits F32.decode
  rw [exponent, mantissa]
  simp [Exact.ofValue, F32.signed]

theorem nan_exact (a : Word) : F32.isNaN a = true ↔ Exact.ofBits a = .nan := by
  unfold F32.isNaN Exact.ofBits
  cases F32.decode a <;> simp [Exact.ofValue]

theorem ofBits_defined (a : Word) : Exact.ofBits a ≠ .undefined := by
  unfold Exact.ofBits
  cases F32.decode a <;> simp [Exact.ofValue]

/-- A quieted NaN is a NaN. -/
theorem quiet_nan {a : Word} (nan : F32.isNaN a = true) : Exact.ofBits (F32.quiet a) = .nan := by
  rw [← nan_exact]
  have exponent : (F32.quiet a).extractLsb' 23 8 = a.extractLsb' 23 8 := by
    unfold F32.quiet
    refine BitVec.eq_of_getLsbD_eq fun i h => ?_
    interval_cases i <;> simp [BitVec.getLsbD_extractLsb']
  have mantissa : ((F32.quiet a).extractLsb' 0 23).toNat ≠ 0 := by
    intro zero
    have : (F32.quiet a).extractLsb' 0 23 = 0 := BitVec.eq_of_toNat_eq (by simpa using zero)
    have bit := congrArg (fun w : BitVec 23 => w.getLsbD 22) this
    simp [F32.quiet] at bit
  simp only [F32.isNaN, decide_eq_true_eq] at nan ⊢
  unfold F32.decode at nan ⊢
  dsimp only at nan ⊢
  rw [exponent]
  split at nan
  · rename_i special
    rw [ite_eq_left special, ite_eq_right mantissa]
  · split at nan <;> cases nan

theorem signaling_nan {w : Word} (h : F32.isSignaling w = true) : F32.isNaN w = true := by
  simp only [F32.isSignaling, Bool.and_eq_true] at h; exact h.1

theorem maxValue_exact (a b : Word) :
    Exact.ofBits (F32.maxValue a b) = exactMax (a, .ofBits a) (b, .ofBits b) := by
  have open_ : exactMax (a, .ofBits a) (b, .ofBits b) =
      if F32.isSignaling a || F32.isSignaling b then .nan
      else (Exact.ofBits a).max (Exact.ofBits b) := by
    unfold exactMax
    split
    · exact absurd ‹_› (ofBits_defined a)
    · exact absurd ‹_› (ofBits_defined b)
    · rfl
  rw [open_]
  unfold F32.maxValue
  by_cases sa : F32.isSignaling a = true
  · simp only [sa, ite_true, Bool.true_or, quiet_nan (signaling_nan sa)]
  by_cases sb : F32.isSignaling b = true
  · simp only [sa, sb, ite_true, Bool.or_true, quiet_nan (signaling_nan sb), Bool.false_eq_true, ite_false]
  simp only [sa, sb, Bool.or_self, Bool.false_eq_true, ite_false]
  by_cases na : F32.isNaN a = true
  · rw [ite_eq_left na, (nan_exact a).mp na]
    cases h : Exact.ofBits b <;> first | rfl | exact absurd h (ofBits_defined b)
  rw [ite_eq_right na]
  by_cases nb : F32.isNaN b = true
  · rw [ite_eq_left nb, (nan_exact b).mp nb]
    cases h : Exact.ofBits a <;> first | rfl | exact absurd h (ofBits_defined a)
  rw [ite_eq_right nb]
  have na' := fun h => na ((nan_exact a).mpr h)
  have nb' := fun h => nb ((nan_exact b).mpr h)
  have larger : (Exact.ofBits a).max (Exact.ofBits b) =
      if F32.less a b then Exact.ofBits b else Exact.ofBits a := by
    have := less_exact a b
    unfold Exact.max
    split
    · exact absurd ‹_› (ofBits_defined a)
    · exact absurd ‹_› (ofBits_defined b)
    · exact absurd ‹_› na'
    · exact absurd ‹_› nb'
    · by_cases h : F32.less a b = true
      · rw [ite_eq_left h, ite_eq_left (this.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun l => h (this.mpr l))]
  rw [larger]
  split
  · rename_i zeros
    simp only [Bool.and_eq_true] at zeros
    split <;> split <;> simp only [isZero_exact zeros.1, isZero_exact zeros.2]
  · split <;> rfl

theorem minF32_exact (a b : Word) :
    Exact.ofBits (Lowering.Ops.minF32 true a b) = exactMin (a, .ofBits a) (b, .ofBits b) := by
  have open_ : exactMin (a, .ofBits a) (b, .ofBits b) =
      if F32.isSignaling a || F32.isSignaling b then .nan
      else (Exact.ofBits a).min (Exact.ofBits b) := by
    unfold exactMin
    split
    · exact absurd ‹_› (ofBits_defined a)
    · exact absurd ‹_› (ofBits_defined b)
    · rfl
  rw [open_]
  have value : Lowering.Ops.minF32 true a b = if F32.isSignaling a then F32.quiet a
      else if F32.isSignaling b then F32.quiet b
      else if F32.isNaN a then b
      else if F32.isNaN b then a
      else if a = 0 ∧ b = Lowering.Ops.negativeZero then b
      else if a = Lowering.Ops.negativeZero ∧ b = 0 then a
      else if F32.less a b then a else b := by
    have order : Lowering.Ops.Value.less (F32.decode a) (F32.decode b) = F32.less a b := by
      unfold F32.less
      cases F32.decode a with
      | inf negative => cases negative <;> cases F32.decode b <;> first | rfl | (rename_i n; cases n <;> rfl)
      | _ => cases F32.decode b <;> rfl
    unfold Lowering.Ops.minF32
    rw [order]
    rfl
  rw [value]
  by_cases sa : F32.isSignaling a = true
  · simp only [sa, ite_true, Bool.true_or, quiet_nan (signaling_nan sa)]
  by_cases sb : F32.isSignaling b = true
  · simp only [sa, sb, ite_true, Bool.or_true, quiet_nan (signaling_nan sb), Bool.false_eq_true, ite_false]
  simp only [sa, sb, Bool.or_self, Bool.false_eq_true, ite_false]
  by_cases na : F32.isNaN a = true
  · rw [ite_eq_left na, (nan_exact a).mp na]
    cases h : Exact.ofBits b <;> first | rfl | exact absurd h (ofBits_defined b)
  rw [ite_eq_right na]
  by_cases nb : F32.isNaN b = true
  · rw [ite_eq_left nb, (nan_exact b).mp nb]
    cases h : Exact.ofBits a <;> first | rfl | exact absurd h (ofBits_defined a)
  rw [ite_eq_right nb]
  have na' := fun h => na ((nan_exact a).mpr h)
  have nb' := fun h => nb ((nan_exact b).mpr h)
  have smaller : (Exact.ofBits a).min (Exact.ofBits b) =
      if F32.less a b then Exact.ofBits a else Exact.ofBits b := by
    have := less_exact a b
    unfold Exact.min
    split
    · exact absurd ‹_› (ofBits_defined a)
    · exact absurd ‹_› (ofBits_defined b)
    · exact absurd ‹_› na'
    · exact absurd ‹_› nb'
    · by_cases h : F32.less a b = true
      · rw [ite_eq_left h, ite_eq_left (this.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun l => h (this.mpr l))]
  rw [smaller]
  have positive : Exact.ofBits 0 = .finite 0 := isZero_exact rfl
  have negative : Exact.ofBits Lowering.Ops.negativeZero = .finite 0 := isZero_exact rfl
  split
  · rename_i zeros
    rw [zeros.1, zeros.2, positive, negative, ite_self]
  · split
    · rename_i zeros
      rw [zeros.1, zeros.2, positive, negative, ite_self]
    · split <;> rfl

theorem max_exact (target : Target) (a b : Word) :
    Exact.ofBits (F32.max target a b) = exactMax (a, .ofBits a) (b, .ofBits b) := by
  rw [← maxValue_exact]
  unfold Exact.ofBits F32.max
  rw [F32.decode_withNaN]

theorem max3_exact (target : Target) (a b c : Word) : Exact.ofBits (F32.max3 target a b c) =
    exactMax (F32.maxValue a b, exactMax (a, .ofBits a) (b, .ofBits b)) (c, .ofBits c) := by
  rw [← maxValue_exact, ← maxValue_exact]
  unfold Exact.ofBits F32.max3
  rw [F32.decode_withNaN]

theorem min_exact (target : Target) (a b : Word) :
    Exact.ofBits (FOp2.min.eval target a b) = exactMin (a, .ofBits a) (b, .ofBits b) := by
  rw [← minF32_exact]
  unfold Exact.ofBits
  simp only [FOp2.eval]
  rw [F32.decode_withNaN]

/-- An operand whose exact readings are those of its bits. -/
def Reading.Agrees (reading : Reading) : Prop :=
  ∀ lane, reading.exact lane = .ofBits (reading.bits lane)

theorem join_bit (high low : Half) (i : Nat) :
    (high ++ low : Word).getLsbD i = if i < 16 then low.getLsbD i else high.getLsbD (i - 16) :=
  BitVec.getLsbD_append

theorem pair_bit (high low : Word) (i : Nat) :
    (high ++ low : BitVec 64).getLsbD i = if i < 32 then low.getLsbD i else high.getLsbD (i - 32) :=
  BitVec.getLsbD_append

theorem bytes_bit (high low : BitVec 8) (i : Nat) :
    (high ++ low : Half).getLsbD i = if i < 8 then low.getLsbD i else high.getLsbD (i - 8) :=
  BitVec.getLsbD_append

theorem shl16 (a : Word) : a <<< 16 = F32.ofBf16 (a.extractLsb' 0 16) := by
  unfold F32.ofBf16
  refine BitVec.eq_of_getLsbD_eq fun i h => ?_
  rw [join_bit]
  by_cases low : i < 16
  · simp [low]
  · have : i - 16 < 16 := by omega
    simp [low, this, h, BitVec.getLsbD_eq_getElem (show i - 16 < 32 by omega)]

theorem and_high (a : Word) : a &&& 0xffff0000 = F32.ofBf16 (a.extractLsb' 16 16) := by
  unfold F32.ofBf16
  refine BitVec.eq_of_getLsbD_eq fun i h => ?_
  rw [join_bit]
  interval_cases i <;> simp

theorem ofBf16_high (code : Half) : (F32.ofBf16 code).extractLsb' 16 16 = code := by
  unfold F32.ofBf16
  refine BitVec.eq_of_getLsbD_eq fun i h => ?_
  simp [join_bit, BitVec.getLsbD_extractLsb', h]

/-- Two bytes of a half of a pair of registers. -/
theorem bytes_eq (value : BitVec 64) (start : Nat) :
    value.extractLsb' (start + 8) 8 ++ value.extractLsb' start 8 = value.extractLsb' start 16 := by
  refine BitVec.eq_of_getLsbD_eq fun i h => ?_
  rw [bytes_bit]
  by_cases low : i < 8
  · simp [low, h]
  · have : start + 8 + (i - 8) = start + i := by omega
    have small : i - 8 < 8 := by omega
    simp [low, h, this, small]

theorem pair_low (a b : Word) (start : Nat) (inside : start + 16 ≤ 32) :
    (a ++ b).extractLsb' start 16 = b.extractLsb' start 16 := by
  refine BitVec.eq_of_getLsbD_eq fun i h => ?_
  have : start + i < 32 := by omega
  simp [pair_bit, h, this]

theorem pair_high (a b : Word) (start : Nat) :
    (a ++ b).extractLsb' (32 + start) 16 = a.extractLsb' start 16 := by
  refine BitVec.eq_of_getLsbD_eq fun i h => ?_
  have : ¬32 + start + i < 32 := by omega
  have same : 32 + start + i - 32 = start + i := by omega
  simp [pair_bit, h, this, same]

/-- The half of a register that two bytes of `V_PERM_B32` select. -/
theorem permHalf_eq (a b : Word) (select : Half) (other : Exact) {half : Half}
    (bytes : half = AMDGPU.permByte a b (select.extractLsb' 8 8) ++
      AMDGPU.permByte a b (select.extractLsb' 0 8))
    (rest : other = .ofBits (F32.ofBf16 half)) :
    permHalf (.ofBits a) (.ofBits b) select other = .ofBits (F32.ofBf16 half) := by
  have at_ (value : Half) (start : Nat) (is : select = value)
      (computes : AMDGPU.permByte a b (value.extractLsb' 8 8) ++
        AMDGPU.permByte a b (value.extractLsb' 0 8) =
          (a ++ b).extractLsb' (start + 8) 8 ++ (a ++ b).extractLsb' start 8) :
      half = (a ++ b).extractLsb' start 16 := by
    rw [bytes, is, computes, bytes_eq]
  unfold permHalf
  split
  · rename_i eq
    rw [at_ _ 0 eq rfl, pair_low a b 0 (by decide)]
    rfl
  · split
    · rename_i eq
      rw [at_ _ 16 eq rfl, pair_low a b 16 (by decide)]
      rfl
    · split
      · rename_i eq
        rw [at_ _ (32 + 0) eq rfl, pair_high a b 0]
        rfl
      · split
        · rename_i eq
          rw [at_ _ (32 + 16) eq rfl, pair_high a b 16]
          rfl
        · exact rest

/-- Part of an extracted half. -/
theorem half_part (c : Word) (start first : Nat) (inside : first + 8 ≤ 16) :
    (c.extractLsb' start 16).extractLsb' first 8 = c.extractLsb' (start + first) 8 := by
  refine BitVec.eq_of_getLsbD_eq fun i h => ?_
  have : first + i < 16 := by omega
  simp [h, this, Nat.add_assoc]

theorem join_low (high low : Half) : (high ++ low : Word).extractLsb' 0 16 = low := by
  refine BitVec.eq_of_getLsbD_eq fun i h => ?_
  simp [join_bit, h]

theorem join_high (high low : Half) : (high ++ low : Word).extractLsb' 16 16 = high := by
  refine BitVec.eq_of_getLsbD_eq fun i h => ?_
  simp [join_bit, h]

theorem perm_halves (a b c : Word) : AMDGPU.perm a b c =
    (AMDGPU.permByte a b (c.extractLsb' 24 8) ++ AMDGPU.permByte a b (c.extractLsb' 16 8) : Half) ++
      (AMDGPU.permByte a b (c.extractLsb' 8 8) ++ AMDGPU.permByte a b (c.extractLsb' 0 8) : Half) := by
  unfold AMDGPU.perm
  dsimp only
  exact (BitVec.append_assoc'.trans (BitVec.cast_eq rfl _)).symm

theorem perm_low (a b c : Word) : (AMDGPU.perm a b c).extractLsb' 0 16 =
    AMDGPU.permByte a b ((c.extractLsb' 0 16).extractLsb' 8 8) ++
      AMDGPU.permByte a b ((c.extractLsb' 0 16).extractLsb' 0 8) := by
  rw [half_part _ _ _ (by decide), half_part _ _ _ (by decide)]
  exact (congrArg (BitVec.extractLsb' 0 16) (perm_halves a b c)).trans (join_low _ _)

theorem perm_high (a b c : Word) : (AMDGPU.perm a b c).extractLsb' 16 16 =
    AMDGPU.permByte a b ((c.extractLsb' 16 16).extractLsb' 8 8) ++
      AMDGPU.permByte a b ((c.extractLsb' 16 16).extractLsb' 0 8) := by
  rw [half_part _ _ _ (by decide), half_part _ _ _ (by decide)]
  exact (congrArg (BitVec.extractLsb' 16 16) (perm_halves a b c)).trans (join_high _ _)

/-- A conversion of two values to a pair of bf16 codes converts each of them. Its exact reading keeps
both values. -/
theorem cvtPk_halves (target : Target) (a b : Word) :
    ((VOp2.cvtPkBf16 target).eval a b).extractLsb' 0 16 = F32.toBf16 target a ∧
      ((VOp2.cvtPkBf16 target).eval a b).extractLsb' 16 16 = F32.toBf16 target b :=
  ⟨join_low _ _, join_high _ _⟩

theorem ExactWord.word_eq {bits : Word} {value : Exact} (h : value = .ofBits bits) :
    { ExactWord.ofBits bits with word := value } = ExactWord.ofBits bits := by
  subst h; rfl

theorem LaneOp.exact_of_not_rounds {op : LaneOp} (exact : op.rounds = false) (args : List Word)
    {value : Exact} (h : op.exact (args.map fun bits => (bits, .ofBits bits)) = some value) :
    value = .ofBits (op.eval args) := by
  match op, args with
  | .neg target, [a] => cases h; exact (neg_exact target a).symm
  | .fop2 target .max, [a, b] => cases h; exact (max_exact target a b).symm
  | .fop2 target .min, [a, b] => cases h; exact (min_exact target a b).symm
  | .fop3 target .max3, [a, b, c] => cases h; exact (max3_exact target a b c).symm
  | .fop1 target .floor, [a] => cases h; exact (floor_exact target a).symm
  | .fop1 target .ceil, [a] => cases h; exact (ceil_exact target a).symm
  | .fop1 target .trunc, [a] => cases h; exact (trunc_exact target a).symm
  | .fop1 target .rndne, [a] => cases h; exact (rndne_exact target a).symm
  | .fop1 target .cvtF32F16, [a] => cases h; exact (cvtF32F16_exact target a).symm
  | .fop1 _ .floor, [] | .fop1 _ .floor, _ :: _ :: _ | .fop1 _ .ceil, [] | .fop1 _ .ceil, _ :: _ :: _
  | .fop1 _ .trunc, [] | .fop1 _ .trunc, _ :: _ :: _ | .fop1 _ .rndne, [] | .fop1 _ .rndne, _ :: _ :: _
  | .fop1 _ .cvtF32F16, [] | .fop1 _ .cvtF32F16, _ :: _ :: _
  | .neg _, [] | .neg _, _ :: _ :: _ | .fop2 _ .max, [] | .fop2 _ .max, [_]
  | .fop2 _ .max, _ :: _ :: _ :: _ | .fop2 _ .min, [] | .fop2 _ .min, [_]
  | .fop2 _ .min, _ :: _ :: _ :: _ | .fop3 _ .max3, [] | .fop3 _ .max3, [_] | .fop3 _ .max3, [_, _]
  | .fop3 _ .max3, _ :: _ :: _ :: _ :: _ => cases h
  | .fadd _, _ | .fmul _, _ | .ffma _, _ | .fop2 _ .ldexp, _ | .clamp, _ | .approx .., _
  | .math .., _ | .fop1 _ .cvtF32I32, _ | .fop1 _ .cvtF32U32, _ | .fop2 _ .add, _
  | .fop2 _ .mul, _ | .divScale _, _ | .divFmas _, _ | .divFixup _, _ | .packFp8 .., _
  | .flushed .., _ | .flushScale _, _ | .flushFmas _, _ => cases exact
  | .bin _, _ | .reverse, _ | .eq, _ | .slt, _ | .nonzero, _ | .select, _ | .wide .., _
  | .mad _, _ | .madSigned _, _ | .addCarry .., _ | .firstOne, _ | .narrow _, _ | .vop1 _, _
  | .vop2 _, _ | .vop3 _, _ | .sop2 _, _ | .carry _, _  | .vcmp _, _ | .scmp _, _
  | .divide _, _ | .divScaled _, _ | .fop1 _ .cvtI32F32, _ | .fop1 _ .cvtU32F32, _
  | .fop1 _ .cvtF16F32, _ | .sdwa .., _ | .flushScaled _, _ => cases h

/-- An operation that does not round keeps the agreement of all readings. -/
theorem Op.exact_of_not_rounds {env : Env} {op : Op} (exact : op.rounds = false)
    {args : List Reading} (agree : ∀ arg ∈ args, arg.Agrees) (lane : Fin 64) :
    op.exact env args lane = .ofBits (op.eval env (args.map Reading.bits) lane) := by
  unfold Op.exact
  dsimp only
  split
  · rename_i c a b
    simp only [Op.eval, LaneOp.eval, List.map_cons, List.map_nil]
    split
    · exact agree b (by simp) lane
    · exact agree a (by simp) lane
  · cases exact
  · cases exact
  · rename_i a b
    split
    · rename_i sixteen
      have value : (Op.lanes (.bin .shl)).eval env (List.map Reading.bits [a, b]) lane =
          F32.ofBf16 ((a.bits lane).extractLsb' 0 16) := by
        simp only [Op.eval, LaneOp.eval, BinOp.eval, List.map, sixteen]
        exact shl16 _
      rw [value, agree a (by simp) lane]
      simp only [ExactWord.ofBits, ofBf16_high]
    · rfl
  · rename_i a b
    split
    · rename_i mask
      have value : (Op.lanes (.bin .and)).eval env (List.map Reading.bits [a, b]) lane =
          F32.ofBf16 ((a.bits lane).extractLsb' 16 16) := by
        simp only [Op.eval, LaneOp.eval, BinOp.eval, List.map, mask]
        exact and_high _
      rw [value, agree a (by simp) lane]
      simp only [ExactWord.ofBits, ofBf16_high]
    · rfl
  · rename_i a b c
    rw [agree a (by simp) lane, agree b (by simp) lane]
    change _ = ExactWord.ofBits (AMDGPU.perm (a.bits lane) (b.bits lane) (c.bits lane))
    simp only [Op.eval, LaneOp.eval, VOp3.eval, List.map, ExactWord.ofBits]
    congr 1
    · exact permHalf_eq _ _ _ _ (perm_low _ _ _) rfl
    · exact permHalf_eq _ _ _ _ (perm_high _ _ _) rfl
  · rename_i op _ _ _ _ _ _
    have same : (args.map fun arg => (arg.bits lane, arg.exact lane)) =
        (args.map (·.bits lane)).map fun bits => (bits, .ofBits bits) := by
      rw [List.map_map]
      exact List.map_congr_left fun arg member => by simp [agree arg member lane]
    split
    · rename_i value found
      rw [same] at found
      refine ExactWord.word_eq ((LaneOp.exact_of_not_rounds exact _ found).trans ?_)
      simp only [Op.eval, List.map_map]
      rfl
    · rfl
  · rename_i select low high a
    simp only [Op.eval, List.map_cons, List.map_nil]
    split
    · exact agree a (by simp) _
    · rfl
  · rename_i select a
    simp only [Op.eval, List.map_cons, List.map_nil]
    split
    · exact agree a (by simp) _
    · rfl
  · rename_i low high a; exact agree a (by simp) _
  · rename_i k a; exact agree a (by simp) _
  · rename_i a; exact agree a (by simp) _
  · cases exact
  · cases exact
  · rfl

namespace Graph

theorem exact_of_get (env : Env) {G : Graph} (wf : G.Wf) {id : Id} {node : Node}
    (h : G.get id = some node) : G.exact env id =
      node.op.exact env (node.args.map fun arg => ⟨G.value env arg, G.exact env arg⟩) := by
  rw [Graph.exact, h]
  dsimp only
  congr 1
  exact List.map_congr_left fun arg member => by simp [wf id node h arg member]

/-- The tree of a node has the exact readings of the node. -/
theorem exact_term (env : Env) {G : Graph} (wf : G.Wf) : ∀ depth id,
    (G.term depth id).exact env (G.value env) (G.exact env) = G.exact env id := by
  intro depth
  induction depth with
  | zero => intro id; rfl
  | succ depth ih =>
    intro id
    unfold Graph.term
    split
    all_goals first
      | rfl
      | (rename_i found; rw [exact_of_get env wf found]
         simp only [Term.exact, ih, eval_term env wf, List.map])

/-- The exact readings of a node, given its tree. -/
theorem exact_eq (env : Env) {G : Graph} (wf : G.Wf) {depth : Nat} {id : Id} {term : Term}
    (h : G.term depth id = term) :
    G.exact env id = term.exact env (G.value env) (G.exact env) := by
  rw [← h, exact_term env wf]

theorem exactNodes_get (G : Graph) : ∀ count id, id < count →
    (G.exactNodes count).get (count - 1 - id) = some (G.noRounding id) := by
  intro count
  induction count with
  | zero => intro id lt; omega
  | succ count ih =>
    intro id lt
    by_cases last : id = count
    · subst last
      unfold noRounding
      have zero : id + 1 - 1 - id = 0 := by omega
      rw [zero, Graph.exactNodes, Stack.get_push_zero]
      rfl
    · have next : count + 1 - 1 - id = count - 1 - id + 1 := by omega
      rw [next, Graph.exactNodes, Stack.get_push_succ]
      exact ih id (by omega)

theorem noRounding_eq {G : Graph} (wf : G.Wf) {id : Id} {node : Node} (h : G.get id = some node) :
    G.noRounding id = (!node.op.rounds && node.args.all G.noRounding) := by
  unfold noRounding
  rw [Graph.exactNodes, Stack.get_push_zero, h, Option.getD_some]
  dsimp only
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun arg member => ?_
  rw [G.exactNodes_get id arg (wf id node h arg member)]
  rfl

/-- Where nothing rounds, the exact readings of a node are those of its bits, in every environment
and lane. -/
theorem exact_of_noRounding (env : Env) {G : Graph} (wf : G.Wf) {id : Id}
    (h : G.noRounding id = true) (lane : Fin 64) :
    G.exact env id lane = .ofBits (G.value env id lane) := by
  induction id using Nat.strongRecOn generalizing lane with
  | ind id ih =>
    cases found : G.get id with
    | none => rw [Graph.exact, Graph.value, found]
    | some node =>
      rw [noRounding_eq wf found, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
      rw [exact_of_get env wf found, value_of_get env wf found]
      rw [Op.exact_of_not_rounds h.1 (by
        intro arg member lane
        obtain ⟨a, used, rfl⟩ := List.mem_map.mp member
        exact ih a (wf id node found a used) (h.2 a used) lane), List.map_map]
      rfl

end Graph

end AMDGPU.Symbolic
