import AMDGPU.Lowering.Instr.Ideal
import PtxSem.Semantics.ThreadStep

/-!
The exact results of `AMDGPU.Lowering.Instr.IdealSpec` are those of the PTX semantics. `operand_bits` reads the same numbers from
the same register bits. With the same operands `fma_step` gives the PTX register the exact result of `ElementOp.ideal`, or the
error of the PTX semantics where there is none. The rows in `Ideal.lean` say that the AMDGPU registers hold this result rounded
once.
-/

open PtxSem.Semantics (ExtReal FTy FMods Val Operand Reg Thread CTAShared Launch exec badFloat withSome)
open Spec.Numerics (FloatFormat)

namespace AMDGPU.Lowering.Rows

open AMDGPU.F32 (order)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-! ### Numbers -/

/-- A place on the rational number line in the field of the PTX semantics. -/
def cast (𝕜 : Type) [Field 𝕜] (x : Line) : ExtReal 𝕜 :=
  match (x : Option (Option ℚ)) with
  | some (some x) => (((x : ℚ) : 𝕜) : ExtReal 𝕜)
  | some none => ⊤
  | none => ⊥

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
theorem cast_number (x : ℚ) : cast 𝕜 (.number x) = (((x : ℚ) : 𝕜) : ExtReal 𝕜) := rfl

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
theorem cast_add [CharZero 𝕜] (a b : Line) :
    PtxSem.Semantics.FP.add (cast 𝕜 a) (cast 𝕜 b) = (Line.add a b).map (cast 𝕜) := by
  rcases a with _ | _ | x <;> rcases b with _ | _ | y
  case some.some.some.some =>
    change some (((x : 𝕜) + (y : 𝕜) : 𝕜) : ExtReal 𝕜) = some (cast 𝕜 (.number (x + y)))
    rw [cast_number, Rat.cast_add]
  all_goals rfl

omit [FloorRing 𝕜] in
theorem cast_infinity (x : ℚ) (positive : Bool) :
    (if ((x : ℚ) : 𝕜) = 0 then none else some (PtxSem.Semantics.FP.inf (positive == decide (0 < ((x : ℚ) : 𝕜))))) =
      (if x = 0 then none else some (Line.infinity (positive == decide (0 < x)))).map (cast 𝕜) := by
  simp only [Rat.cast_eq_zero, Rat.cast_pos]
  split_ifs
  · rfl
  · cases (positive == decide (0 < x)) <;> rfl

omit [FloorRing 𝕜] in
theorem cast_mul (a b : Line) : PtxSem.Semantics.FP.mul (cast 𝕜 a) (cast 𝕜 b) = (Line.mul a b).map (cast 𝕜) := by
  rcases a with _ | _ | x <;> rcases b with _ | _ | y
  case some.some.some.some =>
    change some (((x : 𝕜) * (y : 𝕜) : 𝕜) : ExtReal 𝕜) = some (cast 𝕜 (.number (x * y)))
    rw [cast_number, Rat.cast_mul]
  case none.some.some => exact cast_infinity y false
  case some.none.some.some => exact cast_infinity y true
  case some.some.none => exact cast_infinity x false
  case some.some.some.none => exact cast_infinity x true
  all_goals rfl

omit [FloorRing 𝕜] in
theorem cast_fma (a b c : Line) : PtxSem.Semantics.FP.fma (cast 𝕜 a) (cast 𝕜 b) (cast 𝕜 c) = (Line.fma a b c).map (cast 𝕜) := by
  rw [PtxSem.Semantics.FP.fma, cast_mul, Line.fma]
  cases Line.mul a b with
  | none => rfl
  | some product => exact cast_add product c

omit [FloorRing 𝕜] in
theorem cast_sat (a : Line) : PtxSem.Semantics.FP.sat (cast 𝕜 a) = cast 𝕜 a.sat := by
  rcases a with _ | _ | x
  · exact congrArg (fun y : 𝕜 => (y : ExtReal 𝕜)) Rat.cast_zero.symm
  · exact congrArg (fun y : 𝕜 => (y : ExtReal 𝕜)) Rat.cast_one.symm
  · refine congrArg (fun y : 𝕜 => (y : ExtReal 𝕜)) ?_
    rw [Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_one]

/-! ### Operands -/

omit [IsStrictOrderedRing 𝕜] in
/-- The value of a code is its value in the PTX semantics. NaN has none. -/
theorem code_value {F : FloatFormat} (ieee : F.nonFinite = .ieee) (code : BitVec (FloatCode.width F)) :
    (PtxSem.Semantics.FP.ofBits F code.toNat : Option (ExtReal 𝕜)) = (order (FloatCode.decode F code)).map (cast 𝕜) := by
  obtain ⟨s, e, f, he, hf, rfl⟩ := FloatCode.exists_fields F code
  obtain ⟨number, inner⟩ := FloatCode.ofFields_toNat F s he hf
  have full : 2 ^ (F.mbits + F.ebits) = 2 ^ F.ebits * 2 ^ F.mbits := by rw [pow_add, mul_comm]
  have pos : 0 < 2 ^ F.mbits := by positivity
  have least : 1 ≤ 2 ^ F.ebits := Nat.one_le_two_pow
  have small : (FloatCode.ofFields F s e f).toNat < 2 ^ PtxSem.Semantics.FloatBits.width F := (FloatCode.ofFields F s e f).isLt
  have same : (((FloatCode.ofFields F s e f).toNat : ℤ) % 2 ^ PtxSem.Semantics.FloatBits.width F) =
      (FloatCode.ofFields F s e f).toNat := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast small)
  have word : BitVec.ofInt (PtxSem.Semantics.FloatBits.width F) (FloatCode.ofFields F s e f).toNat = FloatCode.ofFields F s e f := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    rfl
  have fields (sign e' f' : ℕ) (he' : e' < 2 ^ F.ebits) (hf' : f' < 2 ^ F.mbits) :
      (sign * 2 ^ (F.mbits + F.ebits) + (e' * 2 ^ F.mbits + f')) % 2 ^ F.mbits = f' ∧
      (sign * 2 ^ (F.mbits + F.ebits) + (e' * 2 ^ F.mbits + f')) / 2 ^ F.mbits % 2 ^ F.ebits = e' ∧
      (sign * 2 ^ (F.mbits + F.ebits) + (e' * 2 ^ F.mbits + f')) / 2 ^ (F.mbits + F.ebits) = sign := by
    have inside : e' * 2 ^ F.mbits + f' < 2 ^ (F.mbits + F.ebits) := by
      rw [full]
      calc e' * 2 ^ F.mbits + f' < (e' + 1) * 2 ^ F.mbits := by rw [add_one_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ he'
    have joined : sign * 2 ^ (F.mbits + F.ebits) + (e' * 2 ^ F.mbits + f') = f' + (e' + sign * 2 ^ F.ebits) * 2 ^ F.mbits := by
      rw [full]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [joined, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf']
    · rw [joined, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hf', zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he']
    · rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt inside, zero_add]
  obtain ⟨fraction, exponent, signed_⟩ := fields (if s then 1 else 0) e f he hf
  obtain ⟨fraction₁, exponent₁, sign₁⟩ := fields 1 (2 ^ F.ebits - 1) 0 (by omega) pos
  obtain ⟨fraction₀, exponent₀, sign₀⟩ := fields 0 (2 ^ F.ebits - 1) 0 (by omega) pos
  have negative : ((FloatCode.ofFields F s e f).toNat : ℤ) = PtxSem.Semantics.FP.negInf F ↔ s = true ∧ e = 2 ^ F.ebits - 1 ∧ f = 0 := by
    have code : PtxSem.Semantics.FP.negInf F = 1 * 2 ^ (F.mbits + F.ebits) + ((2 ^ F.ebits - 1) * 2 ^ F.mbits + 0) := by
      rw [PtxSem.Semantics.FP.negInf, add_comm F.ebits, one_mul, add_zero]
    rw [Nat.cast_inj, number, code]
    constructor
    · intro is
      rw [is] at fraction exponent signed_
      refine ⟨?_, exponent.symm.trans exponent₁, fraction.symm.trans fraction₁⟩
      have := signed_.symm.trans sign₁
      cases s
      · cases this
      · rfl
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  have positive : ((FloatCode.ofFields F s e f).toNat : ℤ) = PtxSem.Semantics.FP.posInf F ↔ s = false ∧ e = 2 ^ F.ebits - 1 ∧ f = 0 := by
    have code : PtxSem.Semantics.FP.posInf F = 0 * 2 ^ (F.mbits + F.ebits) + ((2 ^ F.ebits - 1) * 2 ^ F.mbits + 0) := by
      rw [PtxSem.Semantics.FP.posInf, zero_mul, zero_add, add_zero]
    rw [Nat.cast_inj, number, code]
    constructor
    · intro is
      rw [is] at fraction exponent signed_
      refine ⟨?_, exponent.symm.trans exponent₀, fraction.symm.trans fraction₀⟩
      have := signed_.symm.trans sign₀
      cases s
      · rfl
      · cases this
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  have sign : decide ((if s then 1 else 0) = 1) = s := by cases s <;> rfl
  have finite (code : BitVec (PtxSem.Semantics.FloatBits.width F))
      (is : code.toNat = (if s then 1 else 0) * 2 ^ (F.mbits + F.ebits) + (e * 2 ^ F.mbits + f)) :
      (PtxSem.Semantics.FloatBits.decode F code : Option 𝕜) =
        if e = 2 ^ F.ebits - 1 then none else some ((F32.signed s (FloatCode.magnitudeOf F e f) : ℚ) : 𝕜) := by
    unfold PtxSem.Semantics.FloatBits.decode
    rw [is, fraction, exponent, signed_, sign, ieee]
    simp only [decide_eq_true_eq, FloatCode.magnitudeOf, F32.signed]
    split_ifs <;> first | rfl | (push_cast; congr 1; ring)
  rw [FloatCode.decode_ofFields F s he hf, PtxSem.Semantics.FP.ofBits, same, word, finite _ number]
  simp only [ieee, true_and, negative, positive, FloatCode.valueOf]
  by_cases top : e = 2 ^ F.ebits - 1
  · by_cases zero : f = 0
    · cases s <;> simp [top, zero, order] <;> rfl
    · simp [top, zero, order]
  · simp only [top, false_and, and_false, ite_false, Option.map_some, order]
    rfl

/-- The type of one element. -/
def elementOf : FTy → Element
  | .f32 | .f32x2 => .f32
  | .f16 | .f16x2 => .f16
  | .bf16 | .bf16x2 => .bf16
  | .f64 => .f64

/-- The value of an element in the words that hold a PTX register. -/
def laneValue (t : FTy) (upper : Bool) (low high : Word) : Value :=
  match t with
  | .f32x2 => F32.decode (if upper then high else low)
  | .f16x2 | .bf16x2 => (elementOf t).value (halfWord low upper) 0
  | _ => (elementOf t).value low high

/-- The bits of a PTX register of the type. -/
def registerBits (t : FTy) (low high : Word) : ℕ :=
  match t with
  | .f16 | .bf16 => (half low false).toNat
  | .f32 | .f16x2 | .bf16x2 => low.toNat
  | .f32x2 | .f64 => (high ++ low).toNat

/-- The PTX register and the AMDGPU words hold the same number in an element, or both have none. -/
def SameElement (t : FTy) (upper : Bool) (held : Val 𝕜) (value : Value) : Prop :=
  PtxSem.Semantics.FP.elem t upper held = (order value).map (cast 𝕜)

omit [IsStrictOrderedRing 𝕜] in
/-- Equal bits are the same operand, for all codes, in both elements. -/
theorem operand_bits (t : FTy) (upper : Bool) (low high : Word) :
    SameElement t upper (.int (registerBits t low high) : Val 𝕜) (laneValue t upper low high) := by
  have bf16 (code : Half) :
      (PtxSem.Semantics.FP.ofBits .bf16 code.toNat : Option (ExtReal 𝕜)) = (order (F32.decodeBf16 code)).map (cast 𝕜) := by
    rw [← FloatCode.register_formats_expected.2]; exact code_value (F := .bf16) rfl code
  have f16 (code : Half) :
      (PtxSem.Semantics.FP.ofBits .fp16 code.toNat : Option (ExtReal 𝕜)) = (order (F16.decode code)).map (cast 𝕜) := by
    rw [(Symbolic.decode_fp16 code).trans (Reconstruct.Numerics.codeValue_eq .fp16 code)]; exact code_value (F := .fp16) rfl code
  have f32 (code : Word) :
      (PtxSem.Semantics.FP.ofBits .fp32 code.toNat : Option (ExtReal 𝕜)) = (order (F32.decode code)).map (cast 𝕜) := by
    rw [← FloatCode.register_formats_expected.1]; exact code_value (F := .fp32) rfl code
  have lower : ((low.toNat : ℤ) % 2 ^ 16) = ((half (halfWord low false) false).toNat : ℤ) := by
    simp [half, halfWord, BitVec.extractLsb'_toNat]
  have above : ((low.toNat : ℤ) / 2 ^ 16 % 2 ^ 16) = ((half (halfWord low true) false).toNat : ℤ) := by
    simp [half, halfWord, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have joined : (high ++ low).toNat = high.toNat * 2 ^ 32 + low.toNat := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt low.isLt, Nat.mul_comm]
  have first : (((high ++ low).toNat : ℤ) % 2 ^ 32) = (low.toNat : ℤ) := by
    rw [joined]; have := low.isLt; omega
  have second : (((high ++ low).toNat : ℤ) / 2 ^ 32 % 2 ^ 32) = (high.toNat : ℤ) := by
    rw [joined]; have := low.isLt; have := high.isLt; omega
  cases t with
  | f32 => exact f32 low
  | f16 => exact f16 (half low false)
  | bf16 => exact bf16 (half low false)
  | f64 =>
    refine Eq.trans ?_ (congrArg (fun value => (order value).map (cast 𝕜)) (decode_double (high ++ low)).symm)
    exact code_value (F := .fp64) rfl (high ++ low)
  | f16x2 =>
    cases upper
    · exact (congrArg (PtxSem.Semantics.FP.ofBits .fp16) lower).trans (f16 _)
    · exact (congrArg (PtxSem.Semantics.FP.ofBits .fp16) above).trans (f16 _)
  | bf16x2 =>
    cases upper
    · exact (congrArg (PtxSem.Semantics.FP.ofBits .bf16) lower).trans (bf16 _)
    · exact (congrArg (PtxSem.Semantics.FP.ofBits .bf16) above).trans (bf16 _)
  | f32x2 =>
    cases upper
    · exact (congrArg (PtxSem.Semantics.FP.ofBits .fp32) first).trans (f32 _)
    · exact (congrArg (PtxSem.Semantics.FP.ofBits .fp32) second).trans (f32 _)

omit [IsStrictOrderedRing 𝕜] in
/-- A register that got the exact result of a step holds the number of the AMDGPU words, if that number needed no rounding. So the
result can be an operand of the next step. -/
theorem result_held (t : FTy) (upper : Bool) {first second : Line} {value : Value}
    (is : order value = some (if upper && t.packed then second else first)) :
    SameElement t upper (if t.packed then .pair (.num t.fmt (cast 𝕜 first)) (.num t.fmt (cast 𝕜 second)) else .num t.fmt (cast 𝕜 first) :
      Val 𝕜) value := by
  rw [SameElement, is]
  cases t <;> cases upper <;>
    simp [PtxSem.Semantics.FP.elem, FTy.packed, FTy.fmt, Val.half, PtxSem.Semantics.FP.ofVal]

/-! ### Steps -/

variable [Spec.Transcendental 𝕜]

/-- The result of a PTX float instruction for the exact results of its elements. An element without one is an error. -/
def exactStep (t : FTy) (m : FMods) (dst : Reg (.bits t.width)) (th : Thread 𝕜) (sh : CTAShared 𝕜) (ideal : Bool → Option Line) :
    PtxSem.Semantics.Outcome 𝕜 :=
  withSome (PtxSem.Semantics.FP.exactLanes t fun upper =>
      (ideal upper).map fun exact => cast 𝕜 (if m.sat then exact.sat else exact)) badFloat
    fun result => PtxSem.Semantics.Outcome.next (th.set dst result).next sh

/-- `fma`, for every type and modifier of the syntax. -/
theorem fma_step (L : Launch 𝕜) (tid : Nat) (m : FMods) (t : FTy) (dst : Reg (.bits t.width)) (a b c : Operand (.bits t.width))
    (th : Thread 𝕜) (sh : CTAShared 𝕜) (x y z : Bool → Value)
    (ha : ∀ upper, SameElement t upper (th.eval a) (x upper)) (hb : ∀ upper, SameElement t upper (th.eval b) (y upper))
    (hc : ∀ upper, SameElement t upper (th.eval c) (z upper)) :
    exec L tid (.ffma m t dst a b c) th sh =
      exactStep t m dst th sh fun upper => ElementOp.fma.ideal (x upper) (y upper) (z upper) := by
  have lanes : (fun upper => do
      let result ← PtxSem.Semantics.FP.fma (← PtxSem.Semantics.FP.elem t upper (th.eval a))
        (← PtxSem.Semantics.FP.elem t upper (th.eval b)) (← PtxSem.Semantics.FP.elem t upper (th.eval c))
      pure (if m.sat then PtxSem.Semantics.FP.sat result else result)) =
      fun upper => (ElementOp.fma.ideal (x upper) (y upper) (z upper)).map fun exact =>
        cast 𝕜 (if m.sat then exact.sat else exact) := by
    funext upper
    rw [ha upper, hb upper, hc upper, ElementOp.ideal]
    cases order (x upper) with
    | none => rfl
    | some p =>
      cases order (y upper) with
      | none => rfl
      | some q =>
        cases order (z upper) with
        | none => rfl
        | some s =>
          change (PtxSem.Semantics.FP.fma (cast 𝕜 p) (cast 𝕜 q) (cast 𝕜 s)).bind _ = (Line.fma p q s).map _
          rw [cast_fma]
          cases Line.fma p q s with
          | none => rfl
          | some result => cases sat : m.sat <;> simp [cast_sat]
  exact congrArg (fun lanes => withSome (PtxSem.Semantics.FP.exactLanes t lanes) badFloat fun result =>
    PtxSem.Semantics.Outcome.next (th.set dst result).next sh) lanes

/-- `fma{.sat}.t.s`, which reads the low element of each operand. -/
theorem mixed_step (L : Launch 𝕜) (tid : Nat) (m : FMods) (t s : FTy) (dst : Reg (.bits t.width)) (a b : Operand (.bits s.width))
    (c : Operand (.bits t.width)) (th : Thread 𝕜) (sh : CTAShared 𝕜) (x y z : Value)
    (ha : SameElement s false (th.eval a) x) (hb : SameElement s false (th.eval b) y) (hc : SameElement t false (th.eval c) z) :
    exec L tid (.ffmaMix m t s dst a b c) th sh =
      withSome ((ElementOp.fma.ideal x y z).map fun exact => Val.num t.fmt (cast 𝕜 (if m.sat then exact.sat else exact))) badFloat
        fun result => PtxSem.Semantics.Outcome.next (th.set dst result).next sh := by
  have result : (do
      let result ← PtxSem.Semantics.FP.fma (← PtxSem.Semantics.FP.elem s false (th.eval a))
        (← PtxSem.Semantics.FP.elem s false (th.eval b)) (← PtxSem.Semantics.FP.elem t false (th.eval c))
      pure (Val.num t.fmt (if m.sat then PtxSem.Semantics.FP.sat result else result))) =
      (ElementOp.fma.ideal x y z).map fun exact => Val.num t.fmt (cast 𝕜 (if m.sat then exact.sat else exact)) := by
    rw [ha, hb, hc, ElementOp.ideal]
    cases order x with
    | none => rfl
    | some p =>
      cases order y with
      | none => rfl
      | some q =>
        cases order z with
        | none => rfl
        | some s =>
          change (PtxSem.Semantics.FP.fma (cast 𝕜 p) (cast 𝕜 q) (cast 𝕜 s)).bind _ = (Line.fma p q s).map _
          rw [cast_fma]
          cases Line.fma p q s with
          | none => rfl
          | some result => cases sat : m.sat <;> simp [cast_sat]
  exact congrArg (fun result => withSome result badFloat fun result =>
    PtxSem.Semantics.Outcome.next (th.set dst result).next sh) result

omit [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem cast_max (a b : Line) : cast 𝕜 (a ⊔ b) = max (cast 𝕜 a) (cast 𝕜 b) := by
  have monotone : Monotone (cast 𝕜) := by
    intro x y below
    rcases x with _ | _ | x
    · exact bot_le
    · obtain rfl : y = ⊤ := top_le_iff.mp below
      exact le_rfl
    · rcases y with _ | _ | y
      · exact absurd below (not_le.mpr (WithBot.bot_lt_coe _))
      · exact le_top
      · have : x ≤ y := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp below)
        exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (Rat.cast_le.mpr this))
  exact monotone.map_sup a b

/-- `max` of three operands. The places `p ⊔ q ⊔ s` are those of `FloatMax3Expected`, `DoubleMax3Expected` and `HalfMax3Expected`,
and the instruction is an error if an operand has none. -/
theorem max3_step (L : Launch 𝕜) (tid : Nat) (m : FMods) (t : FTy) (dst : Reg (.bits t.width)) (a b c : Operand (.bits t.width))
    (th : Thread 𝕜) (sh : CTAShared 𝕜) (x y z : Bool → Value)
    (ha : ∀ upper, SameElement t upper (th.eval a) (x upper)) (hb : ∀ upper, SameElement t upper (th.eval b) (y upper))
    (hc : ∀ upper, SameElement t upper (th.eval c) (z upper)) :
    exec L tid (.fmax3 m t dst a b c) th sh = exactStep t {} dst th sh fun upper =>
      (order (x upper)).bind fun p => (order (y upper)).bind fun q => (order (z upper)).bind fun s => some (p ⊔ q ⊔ s) := by
  have lanes : (fun upper => do
      PtxSem.Semantics.FP.bin .max (← PtxSem.Semantics.FP.bin .max (← PtxSem.Semantics.FP.elem t upper (th.eval a))
        (← PtxSem.Semantics.FP.elem t upper (th.eval b))) (← PtxSem.Semantics.FP.elem t upper (th.eval c))) =
      fun upper => ((order (x upper)).bind fun p => (order (y upper)).bind fun q => (order (z upper)).bind fun s =>
        some (p ⊔ q ⊔ s)).map (cast 𝕜) := by
    funext upper
    rw [ha upper, hb upper, hc upper]
    cases order (x upper) with
    | none => rfl
    | some p =>
      cases order (y upper) with
      | none => rfl
      | some q =>
        cases order (z upper) with
        | none => rfl
        | some s =>
          change some (max (max (cast 𝕜 p) (cast 𝕜 q)) (cast 𝕜 s)) = some (cast 𝕜 (p ⊔ q ⊔ s))
          rw [cast_max, cast_max]
  exact congrArg (fun lanes => withSome (PtxSem.Semantics.FP.exactLanes t lanes) badFloat fun result =>
    PtxSem.Semantics.Outcome.next (th.set dst result).next sh) lanes

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
/-- The instruction is an error exactly when an element of the type has no exact result. -/
theorem step_refused (t : FTy) (m : FMods) (dst : Reg (.bits t.width)) (th : Thread 𝕜) (sh : CTAShared 𝕜)
    (ideal : Bool → Option Line) :
    (∃ why, exactStep t m dst th sh ideal = .wrong why) ↔ ideal false = none ∨ t.packed = true ∧ ideal true = none := by
  cases first : ideal false <;> cases second : ideal true <;> cases packed : t.packed <;>
    simp [exactStep, PtxSem.Semantics.FP.exactLanes, withSome, first, second, packed]

end AMDGPU.Lowering.Rows

#print axioms AMDGPU.Lowering.Rows.operand_bits
#print axioms AMDGPU.Lowering.Rows.result_held
#print axioms AMDGPU.Lowering.Rows.fma_step
#print axioms AMDGPU.Lowering.Rows.step_refused
#print axioms AMDGPU.Lowering.Rows.mixed_step
#print axioms AMDGPU.Lowering.Rows.max3_step
#print axioms AMDGPU.Lowering.Rows.ideal_word_expected
#print axioms AMDGPU.Lowering.Rows.ideal_mixed_expected
#print axioms AMDGPU.Lowering.Rows.ideal_double_expected
#print axioms AMDGPU.Lowering.Rows.ideal_pair_expected
#print axioms AMDGPU.Lowering.Rows.ideal_short_expected
#print axioms AMDGPU.Lowering.Rows.ideal_packed_expected
#print axioms AMDGPU.Lowering.Rows.rounded_held_expected
