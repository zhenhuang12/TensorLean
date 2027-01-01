import AMDGPU.Lowering.Instr.ConvertCellSpec
import AMDGPU.Lowering.Instr.ConvertFloatSpec
import AMDGPU.Lowering.Instr.Ideal
import AMDGPU.Lowering.Instr.OcpBytesSpec
import AMDGPU.Lowering.Instr.SyncRow
import PtxSem.Semantics.ThreadStep
import PtxSem.Semantics.WarpStep

/-!
The exact results of `AMDGPU.Lowering.Instr.IdealSpec` are those of the PTX semantics. `operand_bits` reads the same numbers from
the same register bits. With the same operands `fma_step` gives the PTX register the exact result of `ElementOp.ideal`, or the
error of the PTX semantics where there is none. The rows in `Ideal.lean` say that the AMDGPU registers hold this result rounded
once.

`setp`, `cvt`, the packed conversions and `redux.sync` of `.f32` have a theorem `…_step` for the PTX result and a theorem
`…_result`, which takes the relation of the registered AMDGPU statement and gives that result, rounded once where it is a float.

`group_verdict` says that `verdict` is the `.sync` branch of PTX `group`, with its errors and waits. `redux_integer_agrees` and
`redux_float_agrees` put a whole `redux.sync` together.
-/

open PtxSem.Semantics (ExtReal FTy FMods Val Operand Reg Thread CTAShared LaneState Launch Waiting exec badFloat withSome)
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
theorem code_value {F : FloatFormat} (kind : F.nonFinite = .ieee ∨ F.nonFinite = .fn) (code : BitVec (FloatCode.width F)) :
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
  rw [FloatCode.decode_ofFields F s he hf, PtxSem.Semantics.FP.ofBits, same, word]
  rcases kind with ieee | fn
  rotate_left
  · have value (code : BitVec (PtxSem.Semantics.FloatBits.width F))
        (is : code.toNat = (if s then 1 else 0) * 2 ^ (F.mbits + F.ebits) + (e * 2 ^ F.mbits + f)) :
        (PtxSem.Semantics.FloatBits.decode F code : Option 𝕜) =
        if e = 2 ^ F.ebits - 1 ∧ f = 2 ^ F.mbits - 1 then none
        else some ((F32.signed s (FloatCode.magnitudeOf F e f) : ℚ) : 𝕜) := by
      unfold PtxSem.Semantics.FloatBits.decode
      rw [is, fraction, exponent, signed_, sign, fn]
      simp only [decide_eq_true_eq, FloatCode.magnitudeOf, F32.signed]
      split_ifs <;> first | rfl | (push_cast; congr 1; ring)
    rw [value _ number]
    simp only [fn, reduceCtorEq, false_and, ite_false, FloatCode.valueOf]
    split_ifs <;> rfl
  have finite (code : BitVec (PtxSem.Semantics.FloatBits.width F))
      (is : code.toNat = (if s then 1 else 0) * 2 ^ (F.mbits + F.ebits) + (e * 2 ^ F.mbits + f)) :
      (PtxSem.Semantics.FloatBits.decode F code : Option 𝕜) =
        if e = 2 ^ F.ebits - 1 then none else some ((F32.signed s (FloatCode.magnitudeOf F e f) : ℚ) : 𝕜) := by
    unfold PtxSem.Semantics.FloatBits.decode
    rw [is, fraction, exponent, signed_, sign, ieee]
    simp only [decide_eq_true_eq, FloatCode.magnitudeOf, F32.signed]
    split_ifs <;> first | rfl | (push_cast; congr 1; ring)
  rw [finite _ number]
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
    rw [← FloatCode.register_formats_expected.2]; exact code_value (F := .bf16) (.inl rfl) code
  have f16 (code : Half) :
      (PtxSem.Semantics.FP.ofBits .fp16 code.toNat : Option (ExtReal 𝕜)) = (order (F16.decode code)).map (cast 𝕜) := by
    rw [(Symbolic.decode_fp16 code).trans (Reconstruct.Numerics.codeValue_eq .fp16 code)]; exact code_value (F := .fp16) (.inl rfl) code
  have f32 (code : Word) :
      (PtxSem.Semantics.FP.ofBits .fp32 code.toNat : Option (ExtReal 𝕜)) = (order (F32.decode code)).map (cast 𝕜) := by
    rw [← FloatCode.register_formats_expected.1]; exact code_value (F := .fp32) (.inl rfl) code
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
    exact code_value (F := .fp64) (.inl rfl) (high ++ low)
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

/-! ### `setp` -/

omit [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem cast_strictMono : StrictMono (cast 𝕜) := by
  intro x y below
  rcases x with _ | _ | x
  · rcases y with _ | _ | y
    · exact absurd below (lt_irrefl _)
    · exact WithBot.bot_lt_coe _
    · exact WithBot.bot_lt_coe _
  · exact absurd below (not_lt.mpr le_top)
  · rcases y with _ | _ | y
    · exact absurd below (not_lt.mpr bot_le)
    · exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
    · have : x < y := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp below)
      exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (Rat.cast_lt.mpr this))

/-- The comparison of the PTX syntax. -/
def compareOf : PtxSem.Semantics.Cmp → FloatCompare
  | .eq => .eq | .ne => .ne | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge | .num => .num | .nan => .nan

/-- The comparison that `CompareHalfExpected`, `HalfPredicateExpected` and `DoublePredicateExpected` state, and that is
`FloatCompare.result` for `.f32`. -/
def compared (compare : FloatCompare) (unordered : Bool) (x y : Value) : Bool :=
  match order x, order y with
  | some p, some q => compare.holds p q
  | _, _ => unordered

theorem compared_word (compare : FloatCompare) (unordered : Bool) (a b : Word) :
    compare.result unordered a b = compared compare unordered (F32.decode a) (F32.decode b) := rfl

/-- A NaN in the AMDGPU words is a NaN for `setp` too. -/
def SameNan (t : FTy) (upper : Bool) (held : Val 𝕜) (value : Value) : Prop :=
  PtxSem.Semantics.FP.isNaN t upper held = (order value).isNone

omit [IsStrictOrderedRing 𝕜] [Spec.Transcendental 𝕜] in
/-- Equal bits are a NaN on both sides or on none. -/
theorem nan_bits (t : FTy) (upper : Bool) (low high : Word) :
    SameNan t upper (.int (registerBits t low high) : Val 𝕜) (laneValue t upper low high) := by
  have same := operand_bits (𝕜 := 𝕜) t upper low high
  have whole : PtxSem.Semantics.FP.isNaN t upper (.int (registerBits t low high) : Val 𝕜) =
      (PtxSem.Semantics.FP.elem t upper (.int (registerBits t low high) : Val 𝕜)).isNone := by
    cases t <;> rfl
  rw [SameNan, whole, same, Option.isNone_map]

/-- `setp` of every float type with every comparison, also for NaN operands. For a packed type `q` is the result of the upper
element, and else the negation of `p`. -/
theorem setp_step (L : Launch 𝕜) (tid : Nat) (c : PtxSem.Semantics.Cmp) (unordered ftz : Bool) (t : FTy) (p : Reg .pred)
    (q : Option (Reg .pred)) (a b : Operand (.bits t.width)) (th : Thread 𝕜) (sh : CTAShared 𝕜) (x y : Bool → Value)
    (ha : ∀ upper, SameElement t upper (th.eval a) (x upper)) (hb : ∀ upper, SameElement t upper (th.eval b) (y upper))
    (nanA : ∀ upper, SameNan t upper (th.eval a) (x upper)) (nanB : ∀ upper, SameNan t upper (th.eval b) (y upper)) :
    exec L tid (.fsetp c unordered ftz t p q a b) th sh =
      let holds (upper : Bool) := compared (compareOf c) unordered (x upper) (y upper)
      .next ((th.set p (holds false)).setOpt q (if t.packed then holds true else !holds false)).next sh := by
  have element (upper : Bool) : PtxSem.Semantics.FP.setp c unordered t upper (th.eval a) (th.eval b) =
      some (compared (compareOf c) unordered (x upper) (y upper)) := by
    rw [PtxSem.Semantics.FP.setp, ha upper, hb upper, nanA upper, nanB upper, compared]
    cases order (x upper) with
    | none => cases order (y upper) <;> rfl
    | some p =>
      cases order (y upper) with
      | none => rfl
      | some q =>
        have less := (cast_strictMono (𝕜 := 𝕜)).lt_iff_lt (a := p) (b := q)
        have more := (cast_strictMono (𝕜 := 𝕜)).lt_iff_lt (a := q) (b := p)
        have most := (cast_strictMono (𝕜 := 𝕜)).le_iff_le (a := p) (b := q)
        have least := (cast_strictMono (𝕜 := 𝕜)).le_iff_le (a := q) (b := p)
        have equal := (cast_strictMono (𝕜 := 𝕜)).injective.eq_iff (a := p) (b := q)
        cases c <;> simp [PtxSem.Semantics.Cmp.eval, compareOf, FloatCompare.holds, less, more, most, least, equal]
  change withSome (PtxSem.Semantics.FP.setp c unordered t false (th.eval a) (th.eval b)) badFloat _ = _
  rw [element false]
  cases packed : t.packed with
  | false => simp [withSome]
  | true =>
    simp only [withSome, ite_true]
    rw [element true]

/-- `setp` of registers with the same bits. -/
theorem setp_bits (L : Launch 𝕜) (tid : Nat) (c : PtxSem.Semantics.Cmp) (unordered ftz : Bool) (t : FTy) (p : Reg .pred)
    (q : Option (Reg .pred)) (a b : Operand (.bits t.width)) (th : Thread 𝕜) (sh : CTAShared 𝕜) (low high low' high' : Word)
    (ha : th.eval a = .int (registerBits t low high)) (hb : th.eval b = .int (registerBits t low' high')) :
    exec L tid (.fsetp c unordered ftz t p q a b) th sh =
      let holds (upper : Bool) := compared (compareOf c) unordered (laneValue t upper low high) (laneValue t upper low' high')
      .next ((th.set p (holds false)).setOpt q (if t.packed then holds true else !holds false)).next sh :=
  setp_step L tid c unordered ftz t p q a b th sh _ _ (fun upper => ha ▸ operand_bits t upper low high)
    (fun upper => hb ▸ operand_bits t upper low' high') (fun upper => ha ▸ nan_bits t upper low high)
    fun upper => hb ▸ nan_bits t upper low' high'

/-- The mask pairs of the results of `setp p|q`. Without `q`, and where `p` and `q` are one register, a result has no register and goes
to the pair `unused`. -/
def setpMasks (place : Reg .pred → Nat) (unused : Nat) (p : Reg .pred) : Option (Reg .pred) → List Nat
  | none => [place p, unused]
  | some q => [if q = p then unused else place p, place q]

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
/-- The predicates after `setp p|q` with the results `first` and `second` are the bits of the masks that `Implements` writes for the
placement `setpMasks`. PTX writes `q` last, so `second` stays where both are one register. -/
theorem setp_registers (place : Reg .pred → Nat) (unused : Nat) (p : Reg .pred) (q : Option (Reg .pred)) (first second : Bool)
    (th : Thread 𝕜) (mask : Nat → Bool)
    (written : ∀ index low, (setpMasks place unused p q)[index]? = some low → mask low = [first, second].getD index false) :
    (∀ r : Reg .pred, r = p ∨ q = some r → ((th.set p first).setOpt q second).regs.get r = mask (place r)) ∧
      ∀ r : Reg .pred, r ≠ p → q ≠ some r → ((th.set p first).setOpt q second).regs.get r = th.regs.get r := by
  have get (th : Thread 𝕜) (r s : Reg .pred) (value : Bool) :
      (th.set r value).regs.get s = if s.idx = r.idx then value else th.regs.get s := rfl
  have same (r s : Reg .pred) : s.idx = r.idx ↔ s = r := ⟨fun h => by cases r; cases s; cases h; rfl, fun h => h ▸ rfl⟩
  have zero := written 0
  have one := written 1
  cases q with
  | none =>
    simp only [PtxSem.Semantics.Thread.setOpt, get, same]
    refine ⟨fun r which => ?_, fun r other _ => by simp [other]⟩
    obtain rfl : r = p := which.resolve_right (by simp)
    simpa using (zero _ rfl).symm
  | some q =>
    simp only [PtxSem.Semantics.Thread.setOpt, get, same]
    have last : mask (place q) = second := one _ rfl
    refine ⟨fun r which => ?_, fun r notFirst notSecond => ?_⟩
    · by_cases isLast : r = q
      · subst isLast; simp [last]
      · obtain rfl : r = p := which.resolve_right fun h => isLast (Option.some.inj h).symm
        have := zero _ rfl
        rw [ite_eq_right (fun h => isLast h.symm)] at this
        simp [isLast, this]
    · have : r ≠ q := fun h => notSecond (h ▸ rfl)
      simp [this, notFirst]

/-! ### Integer roundings -/

/-- The integer rounding of the PTX syntax. -/
def roundOf : PtxSem.Semantics.IRnd → IntegerRound
  | .rz => .zero | .rn => .nearest | .rm => .down | .rp => .up

/-- Only one integer is that of the mode. -/
theorem takes_unique {mode : IntegerRound} {x : ℚ} {z : ℤ} (takes : mode.Takes x z) : z = mode.round x := by
  have other := round_takes mode x
  generalize mode.round x = w at other
  have near : z < w + 1 → w < z + 1 → z = w := fun _ _ => by omega
  cases mode with
  | down =>
    obtain ⟨_, _⟩ := takes
    obtain ⟨_, _⟩ := other
    exact near (by exact_mod_cast (by linarith : (z : ℚ) < w + 1)) (by exact_mod_cast (by linarith : (w : ℚ) < z + 1))
  | up =>
    obtain ⟨_, _⟩ := takes
    obtain ⟨_, _⟩ := other
    exact near (by exact_mod_cast (by linarith : (z : ℚ) < w + 1)) (by exact_mod_cast (by linarith : (w : ℚ) < z + 1))
  | nearest =>
    obtain ⟨first, tie⟩ := takes
    obtain ⟨second, tie'⟩ := other
    have apart : |(z : ℚ) - w| ≤ 1 := by
      have := abs_sub_le (z : ℚ) x w
      rw [abs_sub_comm (z : ℚ) x] at this
      linarith
    have apart : |z - w| ≤ 1 := by exact_mod_cast apart
    by_contra different
    have exactly : |(z : ℚ) - w| = 1 := by
      have : |z - w| = 1 := le_antisymm apart (Int.one_le_abs (sub_ne_zero.mpr different))
      exact_mod_cast this
    have sum := abs_sub_le (z : ℚ) x w
    rw [abs_sub_comm (z : ℚ) x] at sum
    have even := tie (by linarith)
    have even' := tie' (by linarith)
    rw [abs_le] at apart
    omega
  | zero =>
    obtain ⟨small, large, sign⟩ := takes
    obtain ⟨small', large', sign'⟩ := other
    have size : |z| = |w| := by
      have first : |z| < |w| + 1 := by exact_mod_cast (by push_cast; linarith : ((|z| : ℤ) : ℚ) < ((|w| : ℤ) : ℚ) + 1)
      have second : |w| < |z| + 1 := by exact_mod_cast (by push_cast; linarith : ((|w| : ℤ) : ℚ) < ((|z| : ℤ) : ℚ) + 1)
      omega
    rcases abs_eq_abs.mp size with same | opposite
    · exact same
    · subst opposite
      push_cast at sign small
      have product : x * w = 0 := by linarith
      rcases mul_eq_zero.mp product with zero | zero
      · rw [zero, abs_zero, abs_neg] at small
        have : (w : ℚ) = 0 := abs_eq_zero.mp (le_antisymm small (abs_nonneg _))
        have : w = 0 := by exact_mod_cast this
        omega
      · have : w = 0 := by exact_mod_cast zero
        omega

omit [Spec.Transcendental 𝕜] in
theorem cast_round (r : PtxSem.Semantics.IRnd) (x : ℚ) :
    PtxSem.Semantics.FP.roundInt r ((x : ℚ) : 𝕜) = (roundOf r).round x := by
  have floor : ⌊((x : ℚ) : 𝕜)⌋ = ⌊x⌋ := Rat.floor_cast x
  have ceil : ⌈((x : ℚ) : 𝕜)⌉ = ⌈x⌉ := Rat.ceil_cast x
  cases r with
  | rz =>
    simp only [PtxSem.Semantics.FP.roundInt, roundOf, IntegerRound.round, floor, ceil, Rat.cast_nonneg]
    split_ifs <;> first | rfl | (exfalso; linarith)
  | rm => exact floor
  | rp => exact ceil
  | rn =>
    simp only [PtxSem.Semantics.FP.roundInt, roundOf, IntegerRound.round, Spec.Numerics.roundEven, F32.nearestEven, floor]
    have rest : ((x : ℚ) : 𝕜) - ((⌊x⌋ : ℤ) : 𝕜) = ((x - ⌊x⌋ : ℚ) : 𝕜) := by push_cast; rfl
    have half_ : (1 / 2 : 𝕜) = ((1 / 2 : ℚ) : 𝕜) := by push_cast; rfl
    rw [rest, half_]
    simp only [Rat.cast_lt]
    have third := lt_trichotomy (x - ⌊x⌋) (1 / 2)
    split_ifs <;> first | rfl | (exfalso; simp_all; done) | (exfalso; grind)

/-! ### `cvt` -/

/-- A place rounded to an integer of the mode. An infinity stays. -/
def roundLine (mode : Option IntegerRound) (p : Line) : Line :=
  match mode, (p : Option (Option ℚ)) with
  | some mode, some (some x) => .number (mode.round x)
  | _, _ => p

/-- The exact result of a `cvt` to a float type. -/
def modifyLine (mode : Option IntegerRound) (sat : Bool) (p : Line) : Line :=
  if sat then (roundLine mode p).sat else roundLine mode p

/-- The operand after the modifiers, as `ConvertFloatExpected` and `ConvertToDoubleExpected` state it, is at the exact result. -/
theorem modified_order {mode : Option IntegerRound} {sat : Bool} {operand exact : Value} {p : Line}
    (modified : Modified mode sat operand exact) (is : order operand = some p) : order exact = some (modifyLine mode sat p) := by
  obtain ⟨whole, rounded, clamped⟩ := modified
  have at_ : order whole = some (roundLine mode p) := by
    cases mode with
    | none => rw [show whole = operand from rounded, is]; rfl
    | some mode =>
      cases operand with
      | nan => cases is
      | inf negative =>
        rw [show whole = .inf negative from rounded]
        cases negative <;> cases is <;> rfl
      | finite negative m =>
        obtain ⟨z, s, n, takes, rfl, same⟩ := rounded
        cases is
        rw [Line.order_number, same, takes_unique takes]
        rfl
  cases sat with
  | false => rw [show exact = whole from clamped]; exact at_
  | true =>
    rw [clamped _ at_, clamp_line]
    rfl

omit [Spec.Transcendental 𝕜] in
theorem cast_modify (r : Option PtxSem.Semantics.IRnd) (sat : Bool) (p : Line) :
    (if sat then PtxSem.Semantics.FP.sat (match r with | some r => PtxSem.Semantics.FP.roundF r (cast 𝕜 p) | none => cast 𝕜 p)
      else match r with | some r => PtxSem.Semantics.FP.roundF r (cast 𝕜 p) | none => cast 𝕜 p) =
      cast 𝕜 (modifyLine (r.map roundOf) sat p) := by
  have whole : (match r with | some r => PtxSem.Semantics.FP.roundF r (cast 𝕜 p) | none => cast 𝕜 p) =
      cast 𝕜 (roundLine (r.map roundOf) p) := by
    cases r with
    | none => rcases p with _ | _ | x <;> rfl
    | some r =>
      rcases p with _ | _ | x
      · rfl
      · rfl
      · change (((PtxSem.Semantics.FP.roundInt r ((x : ℚ) : 𝕜) : ℤ) : 𝕜) : ExtReal 𝕜) = cast 𝕜 (.number ((roundOf r).round x))
        rw [cast_round, cast_number, Rat.cast_intCast]
  rw [whole]
  cases sat with
  | false => rfl
  | true => exact cast_sat _

omit [IsStrictOrderedRing 𝕜] [Spec.Transcendental 𝕜] in
/-- A register of any width holds an operand in its low bits. PTX takes them, and they are the operand of the narrower type. -/
theorem narrow_operand (w t : PtxSem.Semantics.Width) (fits : t.bits ≤ w.bits) (z : ℤ) (least : 0 ≤ z) (most : z < 2 ^ w.bits) :
    Val.chop w t (.int z : Val 𝕜) = some (.int (z % 2 ^ t.bits)) := by
  cases w <;> cases t <;> simp [PtxSem.Semantics.Width.bits] at fits most <;>
    simp [Val.chop, PtxSem.Semantics.Width.halves, PtxSem.Semantics.Width.bits, Val.half] <;> omega

/-- `cvt` from a float type to a float type with every modifier. `v` is the operand in the low bits of the register. -/
theorem convert_float_step (L : Launch 𝕜) (tid : Nat) (r : Option PtxSem.Semantics.IRnd) (m : FMods) (t u : FTy)
    (dw sw : PtxSem.Semantics.Width) (dst : Reg (.bits dw)) (a : Operand (.bits sw)) (th : Thread 𝕜) (sh : CTAShared 𝕜)
    (result : t.packed = false) (operand : u.packed = false) {v : Val 𝕜} (low : Val.chop sw u.width (th.eval a) = some v)
    {x : Value} (hx : SameElement u false v x) :
    exec L tid (.cvt r m (.flt t) (.flt u) dw sw dst a) th sh =
      withSome ((order x).map fun p => Val.num t.fmt (cast 𝕜 (modifyLine (r.map roundOf) m.sat p))) badFloat fun exact =>
        withSome ((⟨.f, t.width⟩ : PtxSem.Semantics.ITy).widen dw exact) "cvt of a non-integer into a wider register" fun held =>
          .next (th.set dst held).next sh := by
  have read : PtxSem.Semantics.FP.scalar u v = (order x).map (cast 𝕜) := by
    rw [← hx, PtxSem.Semantics.FP.scalar, PtxSem.Semantics.FP.elem, operand]; rfl
  simp only [exec, PtxSem.Semantics.CTy.width, PtxSem.Semantics.CTy.ity, low, withSome, result, Bool.false_eq_true, ite_false, read]
  cases order x with
  | none => rfl
  | some p =>
    simp only [Option.map_some]
    rw [← cast_modify]
    cases r <;> rfl

/-- The registers of `ConvertFloatExpected` and the other rows with `HoldsOnce` hold the exact result, rounded once. -/
theorem held_rounded {element : Element} (short : element ≠ .f64) {exact : Value} {word : Word} {p : Line}
    (holds : element.HoldsOnce exact word) (is : order exact = some p) : p.RoundedTo element.format (element.value word 0) := by
  have halves (kind : element = .f16 ∨ element = .bf16) : p.RoundedTo element.format (element.value word 0) := by
    refine short_rounded kind holds is ?_
    cases exact with
    | nan => cases is
    | inf negative => exact .inl fun _ _ same => by cases same
    | finite negative m =>
      by_cases nonneg : 0 ≤ m
      · exact .inl fun _ _ same => by cases same; exact nonneg
      · have negative_ : element.format.round m ≤ 0 := by
          have := Line.format_nonneg element.format (x := -m) (by linarith)
          rw [Line.format_neg] at this
          linarith
        have value : element.value word 0 = .finite negative (element.format.round m) := by
          have within : ¬element.format.maxFinite < element.format.round m := not_lt.mpr (negative_.trans (top_nonneg element))
          rcases kind with rfl | rfl
          · exact Eq.trans holds (ite_eq_right within)
          · exact Eq.trans holds (ite_eq_right within)
        have zero : element.format.round m = 0 := le_antisymm negative_ (element_number value).1
        refine .inr ⟨F32.signed negative m, (Option.some.inj is).symm, ?_⟩
        rw [Line.round_signed, zero]
        cases negative <;> simpa [F32.signed] using top_nonneg element
  cases element with
  | f64 => exact absurd rfl short
  | f16 => exact halves (.inl rfl)
  | bf16 => exact halves (.inr rfl)
  | f32 =>
    have rounded := word_rounded (Exact.of exact)
    have same : place (Exact.of exact) = order exact := by
      cases exact with
      | nan => rfl
      | inf negative => cases negative <;> rfl
      | finite => rfl
    rw [same, is] at rounded
    have value : F32.decode word = (Exact.of exact).round F32.rounded := holds
    change p.RoundedTo .fp32 (F32.decode word)
    rw [value]
    exact rounded

/-- The register after `ConvertFloatExpected` is the PTX result rounded once. A NaN operand, an error in PTX, gives a NaN
without `.sat`. -/
theorem convert_float_result {result : Element} (short : result ≠ .f64) {mode : Option IntegerRound} {sat : Bool} {x : Value}
    {word : Word} (holds : ∃ exact, Modified mode sat x exact ∧ result.HoldsOnce exact word) :
    (∀ p, order x = some p → (modifyLine mode sat p).RoundedTo result.format (result.value word 0)) ∧
      (x = .nan → sat = false → result.value word 0 = .nan) := by
  obtain ⟨exact, modified, holds⟩ := holds
  refine ⟨fun p is => held_rounded short holds (modified_order modified is), ?_⟩
  rintro rfl rfl
  obtain ⟨whole, rounded, rfl⟩ := modified
  obtain rfl : exact = .nan := by cases mode <;> exact rounded
  cases result with
  | f64 => exact absurd rfl short
  | _ => exact holds

/-- The integer that a `cvt` gives for a place: that of the mode, clamped to the type. -/
def integerOf (mode : IntegerRound) (low high : ℤ) (p : Line) : ℤ :=
  match (p : Option (Option ℚ)) with
  | some (some x) => max low (min high (mode.round x))
  | some none => high
  | none => low

/-- `cvt` from a float type to an integer type. Without a rounding mode PTX has an error. -/
theorem convert_integer_step (L : Launch 𝕜) (tid : Nat) (r : PtxSem.Semantics.IRnd) (m : FMods) (signed : Bool)
    (w : PtxSem.Semantics.Width) (u : FTy) (dw sw : PtxSem.Semantics.Width) (dst : Reg (.bits dw)) (a : Operand (.bits sw))
    (th : Thread 𝕜) (sh : CTAShared 𝕜) (operand : u.packed = false) {v : Val 𝕜}
    (low : Val.chop sw u.width (th.eval a) = some v) {x : Value} (hx : SameElement u false v x) :
    exec L tid (.cvt (some r) m (.int signed w) (.flt u) dw sw dst a) th sh =
      withSome ((order x).map fun p => (Val.int (integerOf (roundOf r) (integerLow signed w.bits) (integerHigh signed w.bits) p %
        2 ^ w.bits) : Val 𝕜)) badFloat fun exact =>
        withSome ((⟨if signed then .s else .u, w⟩ : PtxSem.Semantics.ITy).widen dw exact) "cvt of a non-integer into a wider register"
          fun held => .next (th.set dst held).next sh := by
  have read : PtxSem.Semantics.FP.scalar u v = (order x).map (cast 𝕜) := by
    rw [← hx, PtxSem.Semantics.FP.scalar, PtxSem.Semantics.FP.elem, operand]; rfl
  have value (p : Line) : PtxSem.Semantics.FP.toInt r signed w (cast 𝕜 p) =
      integerOf (roundOf r) (integerLow signed w.bits) (integerHigh signed w.bits) p := by
    rcases p with _ | _ | y
    · rfl
    · rfl
    · change max _ (min _ (PtxSem.Semantics.FP.roundInt r ((y : ℚ) : 𝕜))) = _
      rw [cast_round]
      rfl
  simp only [exec, PtxSem.Semantics.CTy.width, PtxSem.Semantics.CTy.ity, low, withSome, read]
  cases order x with
  | none => rfl
  | some p => simp only [Option.map_some, value]

/-- The registers of `DoubleToShortExpected`, `DoubleToWordExpected`, `DoubleToPairExpected` and `ElementToWideExpected` hold that
integer. -/
theorem convert_integer_result {mode : IntegerRound} {low high : ℤ} {operand : Double} {width : Nat} {value : BitVec width}
    (holds : ClampedInteger mode low high operand value) {p : Line} (is : order (F64.decode operand) = some p) :
    value = BitVec.ofInt width (integerOf mode low high p) := by
  obtain ⟨number, infinite, _⟩ := holds
  cases decoded : F64.decode operand with
  | nan => rw [decoded] at is; cases is
  | inf negative =>
    rw [decoded] at is
    rw [infinite negative decoded]
    cases negative <;> cases is <;> rfl
  | finite negative m =>
    rw [decoded] at is
    cases is
    obtain ⟨z, takes, rfl⟩ := number (F32.signed negative m) (by rw [F64.number?, decoded])
    rw [takes_unique takes]
    rfl

/-- The register of `ToIntegerExpected` holds that integer. -/
theorem convert_short_result {mode : IntegerRound} {low high : ℤ} {operand : Value} {value : Word}
    (number : ∀ negative magnitude, operand = .finite negative magnitude →
      ∃ z : ℤ, mode.Takes (F32.signed negative magnitude) z ∧ value = BitVec.ofInt 32 (max low (min high z)))
    (infinite : ∀ negative, operand = .inf negative → value = BitVec.ofInt 32 (if negative then low else high))
    {p : Line} (is : order operand = some p) : value = BitVec.ofInt 32 (integerOf mode low high p) := by
  cases operand with
  | nan => cases is
  | inf negative =>
    rw [infinite negative rfl]
    cases negative <;> cases is <;> rfl
  | finite negative m =>
    cases is
    obtain ⟨z, takes, rfl⟩ := number negative m rfl
    rw [takes_unique takes]
    rfl

/-- The register of `FloatToIntegerExpected` holds that integer. -/
theorem convert_word_result {mode : IntegerRound} {low high : ℤ} {operand value : Word}
    (number : ∀ x, F32.number? operand = some x → ∃ z : ℤ, mode.Takes x z ∧ value = BitVec.ofInt 32 (max low (min high z)))
    (infinite : ∀ negative, F32.decode operand = .inf negative → value = BitVec.ofInt 32 (if negative then low else high))
    {p : Line} (is : order (F32.decode operand) = some p) : value = BitVec.ofInt 32 (integerOf mode low high p) :=
  convert_short_result (fun negative m decoded => number _ (by rw [F32.number?, decoded])) infinite is

/-- The bits of that integer are those of the PTX register. -/
theorem integer_bits (width : Nat) (z : ℤ) : ((BitVec.ofInt width z).toNat : ℤ) = z % 2 ^ width := by
  rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  push_cast
  rfl

/-- `cvt` from an integer type to a float type. An integer rounding changes nothing. -/
theorem from_integer_step (L : Launch 𝕜) (tid : Nat) (r : Option PtxSem.Semantics.IRnd) (m : FMods) (t : FTy) (signed : Bool)
    (w dw sw : PtxSem.Semantics.Width) (dst : Reg (.bits dw)) (a : Operand (.bits sw)) (th : Thread 𝕜) (sh : CTAShared 𝕜)
    (result : t.packed = false) {z : ℤ} (low : Val.chop sw w (th.eval a) = some (.int z)) :
    exec L tid (.cvt r m (.flt t) (.int signed w) dw sw dst a) th sh =
      withSome ((⟨.f, t.width⟩ : PtxSem.Semantics.ITy).widen dw
        (.num t.fmt (cast 𝕜 (modifyLine none m.sat (.number (if signed then PtxSem.Semantics.toSigned w z else z : ℤ))))))
        "cvt of a non-integer into a wider register" fun held => .next (th.set dst held).next sh := by
  have value := cast_modify (𝕜 := 𝕜) none m.sat (.number (if signed then PtxSem.Semantics.toSigned w z else z : ℤ))
  simp only [Option.map_none, cast_number, Rat.cast_intCast] at value
  simp only [exec, PtxSem.Semantics.CTy.width, PtxSem.Semantics.CTy.ity, low, withSome, result, Bool.false_eq_true, ite_false,
    Val.bits?, ← value]

/-- The integer that the AMDGPU rows read from a register is that of PTX. -/
theorem read_short (width : ShortWidth) (w : PtxSem.Semantics.Width) (same : w.bits = width.bits) (signed : Bool) (word : Word) :
    width.read signed word = if signed then PtxSem.Semantics.toSigned w ((word.toNat : ℤ) % 2 ^ w.bits)
      else (word.toNat : ℤ) % 2 ^ w.bits := by
  unfold ShortWidth.read PtxSem.Semantics.toSigned
  rw [same]
  cases signed <;> simp

theorem read_pair (signed : Bool) (code : Double) :
    readWide signed code = if signed then PtxSem.Semantics.toSigned .w64 code.toNat else code.toNat := by
  cases signed with
  | false => rfl
  | true =>
    simp only [readWide, ite_true, PtxSem.Semantics.toSigned, PtxSem.Semantics.Width.bits, BitVec.toInt_eq_toNat_cond]
    split_ifs <;> push_cast <;> omega

/-- The registers of `FromShortExpected` and `FromWideExpected` hold the integer rounded once. -/
theorem from_integer_result {result : Element} (short : result ≠ .f64) {z : ℤ} {word : Word}
    (holds : result.HoldsOnce (integerValue z) word) : (Line.number z).RoundedTo result.format (result.value word 0) :=
  held_rounded short holds (by
    have same := Line.signed_abs (z : ℚ)
    simp only [Int.cast_lt_zero] at same
    rw [integerValue, Line.order_number, same])

/-- The registers of `IntegerToFloatExpected`, `WordToDoubleExpected` and `PairToDoubleExpected` hold a number that is the integer
rounded once. A code is never above the largest number of its type. -/
theorem from_number_result {element : Element} {z : ℤ} {low high : Word}
    (is : order (element.value low high) = some (Line.number (element.format.round (z : ℚ)))) :
    (Line.number z).RoundedTo element.format (element.value low high) := by
  refine (Line.rounded_number _ _ _).mpr ?_
  cases decoded : element.value low high with
  | nan => rw [decoded] at is; cases is
  | inf negative => rw [decoded] at is; cases negative <;> cases is
  | finite negative m =>
    obtain ⟨nonneg, _, most⟩ := element_number decoded
    rw [decoded] at is
    have same : F32.signed negative m = element.format.round (z : ℚ) :=
      WithTop.coe_injective (WithBot.coe_injective (Option.some.inj is))
    have size : |element.format.round (z : ℚ)| = m := by
      rw [← same]; cases negative <;> simp [F32.signed, abs_of_nonneg nonneg]
    rw [size, ite_eq_left most]
    exact is

/-- An integer with `.sat` is 1 or 0, as `ConvertSatExpected` states. -/
theorem integer_sat (z : ℤ) : modifyLine none true (.number z) = .number (if 0 < z then 1 else 0) := by
  change Line.number (max 0 (min 1 (z : ℚ))) = _
  congr 1
  split_ifs with positive
  · have : (1 : ℚ) ≤ z := by exact_mod_cast positive
    rw [min_eq_left this, max_eq_right zero_le_one]
  · have : (z : ℚ) ≤ 0 := by exact_mod_cast not_lt.mp positive
    rw [min_eq_right (by linarith), max_eq_left this]

omit [IsStrictOrderedRing 𝕜] in
/-- `cvt` between integer types, whose operand is an integer. PTX has no `.sat` there. -/
theorem integer_step (L : Launch 𝕜) (tid : Nat) (r : Option PtxSem.Semantics.IRnd) (m : FMods) (signed signed' : Bool)
    (w w' dw sw : PtxSem.Semantics.Width) (dst : Reg (.bits dw)) (a : Operand (.bits sw)) (th : Thread 𝕜) (sh : CTAShared 𝕜)
    (plain : m.sat = false) {z : ℤ} (low : Val.chop sw w (th.eval a) = some (.int z)) :
    exec L tid (.cvt r m (.int signed' w') (.int signed w) dw sw dst a) th sh =
      withSome ((⟨if signed' then .s else .u, w'⟩ : PtxSem.Semantics.ITy).widen dw
        (.int ((if signed then PtxSem.Semantics.toSigned w z else z) % 2 ^ w'.bits) : Val 𝕜))
        "cvt of a non-integer into a wider register" fun held => .next (th.set dst held).next sh := by
  simp only [exec, PtxSem.Semantics.CTy.width, PtxSem.Semantics.CTy.ity, low, withSome, plain, Bool.false_eq_true, ite_false,
    Val.bits?]

/-! ### Integers of every width -/

def IntegerWidth.ptx : IntegerWidth → PtxSem.Semantics.Width
  | .w8 => .w8
  | .w16 => .w16
  | .w32 => .w32
  | .w64 => .w64
  | .w128 => .w128

/-- The PTX type of a kind. -/
def IntegerKind.ptx (kind : IntegerKind) : PtxSem.Semantics.CTy := .int kind.signed kind.width.ptx

/-- The integer that `ConvertCellExpected` leaves in the words of the destination, for the words of the operand. -/
def cellResult (source result : IntegerKind) (target : IntegerWidth) (words : List Nat) : ℤ :=
  joinWords (splitWords target.regs (result.read (source.read (joinWords words))))

theorem ptx_bits (width : IntegerWidth) : width.ptx.bits = width.bits := by cases width <;> rfl

theorem join_split (width : IntegerWidth) (z : ℤ) : joinWords (splitWords width.regs z) % 2 ^ width.bits = z % 2 ^ width.bits := by
  cases width <;> simp [joinWords, splitWords, IntegerWidth.regs, IntegerWidth.bits, List.range_succ] <;> omega

theorem read_range (kind : IntegerKind) (x : ℤ) :
    kind.read x = if kind.signed then PtxSem.Semantics.toSigned kind.width.ptx (x % 2 ^ kind.width.bits) else x % 2 ^ kind.width.bits := by
  obtain ⟨signed, width⟩ := kind
  cases signed <;> cases width <;>
    simp [IntegerKind.read, PtxSem.Semantics.toSigned, IntegerWidth.bits, IntegerWidth.ptx, PtxSem.Semantics.Width.bits] <;>
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem read_modulo (kind : IntegerKind) (x : ℤ) : kind.read x % 2 ^ kind.width.bits = x % 2 ^ kind.width.bits := by
  obtain ⟨signed, width⟩ := kind
  cases signed <;> cases width <;> simp only [IntegerKind.read, IntegerWidth.bits, Bool.false_eq_true, false_and, true_and, ite_false] <;>
    (try split_ifs) <;> omega

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
/-- PTX extends the integer of the result type to the register as `cellResult` has it. -/
theorem cell_widen (source result : IntegerKind) (target : IntegerWidth) (fits : result.width.bits ≤ target.bits) (words : List Nat) :
    (result.ptx.ity.widen target.ptx (.int (source.read (joinWords words) % 2 ^ result.width.ptx.bits)) : Option (Val 𝕜)) =
      some (.int (cellResult source result target words % 2 ^ target.bits)) := by
  rw [cellResult, join_split, ptx_bits]
  have read := read_range result (source.read (joinWords words))
  by_cases same : target = result.width
  · subst same
    have equal : result.width.ptx = result.ptx.ity.width := rfl
    unfold PtxSem.Semantics.ITy.widen
    rw [ite_eq_left equal, read_modulo]
  · have apart : target.ptx ≠ result.ptx.ity.width := fun equal => same (by
      change target.ptx = result.width.ptx at equal
      revert equal; cases target <;> cases result.width <;> simp [IntegerWidth.ptx])
    have wider : result.ptx.ity.width.bits < target.ptx.bits := by
      change result.width.ptx.bits < target.ptx.bits
      rw [ptx_bits, ptx_bits]
      refine lt_of_le_of_ne fits fun equal => same ?_
      revert equal; cases target <;> cases result.width <;> simp [IntegerWidth.bits]
    unfold PtxSem.Semantics.ITy.widen
    rw [ite_eq_right apart]
    dsimp only
    rw [ite_eq_left wider, ptx_bits, read]
    obtain ⟨signed, width⟩ := result
    cases signed <;> rfl

omit [IsStrictOrderedRing 𝕜] in
/-- `cvt` between integer types, for an operand whose register has the bits of `words`. The registers may be wider than the types. The
PTX register gets the integer that the AMDGPU words are. -/
theorem convert_cell_step (L : Launch 𝕜) (tid : Nat) (r : Option PtxSem.Semantics.IRnd) (m : FMods) (source result : IntegerKind)
    (held target : IntegerWidth) (wide : source.width.bits ≤ held.bits) (fits : result.width.bits ≤ target.bits) (dst : Reg (.bits target.ptx))
    (a : Operand (.bits held.ptx)) (th : Thread 𝕜) (sh : CTAShared 𝕜) (plain : m.sat = false) (words : List Nat)
    (operand : th.eval a = .int (joinWords words % 2 ^ held.bits)) :
    exec L tid (.cvt r m result.ptx source.ptx target.ptx held.ptx dst a) th sh =
      .next (th.set dst (.int (cellResult source result target words % 2 ^ target.bits))).next sh := by
  have low : Val.chop held.ptx source.width.ptx (th.eval a) = some (.int (joinWords words % 2 ^ source.width.bits) : Val 𝕜) := by
    rw [operand, narrow_operand held.ptx source.width.ptx (by rw [ptx_bits, ptx_bits]; exact wide) _ (Int.emod_nonneg _ (by positivity))
      (by rw [ptx_bits]; exact Int.emod_lt_of_pos _ (by positivity)), ptx_bits, Int.emod_emod_of_dvd _ (pow_dvd_pow 2 wide)]
  have step := integer_step L tid r m source.signed result.signed source.width.ptx result.width.ptx target.ptx held.ptx dst a th sh plain low
  rw [← read_range] at step
  have widened := cell_widen (𝕜 := 𝕜) source result target fits words
  exact step.trans (by rw [show (⟨if result.signed then .s else .u, result.width.ptx⟩ : PtxSem.Semantics.ITy) = result.ptx.ity from rfl, widened]; rfl)

omit [IsStrictOrderedRing 𝕜] in
/-- An operand that PTX keeps as a number or as a pair, with the bits of `words` in the low part of its register. Where neither of the
rules of `convert_keeps_number` and `convert_keeps_low` holds, the result is the same as for the integer of these bits. -/
theorem convert_cell_bits (L : Launch 𝕜) (tid : Nat) (r : Option PtxSem.Semantics.IRnd) (m : FMods) (source result : IntegerKind)
    (held target : IntegerWidth) (fits : result.width.bits ≤ target.bits) (dst : Reg (.bits target.ptx)) (a : Operand (.bits held.ptx))
    (th : Thread 𝕜) (sh : CTAShared 𝕜) (plain : m.sat = false) (words : List Nat) {v : Val 𝕜}
    (low : Val.chop held.ptx source.width.ptx (th.eval a) = some v) (bits : v.bits? source.width.ptx = some (joinWords words % 2 ^ source.width.bits))
    (number : ∀ f x, v = .num f x → ¬(source.signed = false ∧ f.regWidth? = some source.width.ptx ∧ source.width.ptx.double? = some result.width.ptx))
    (pair : ∀ lo hi, v = .pair lo hi → result.width.ptx.double? ≠ some source.width.ptx) :
    exec L tid (.cvt r m result.ptx source.ptx target.ptx held.ptx dst a) th sh =
      .next (th.set dst (.int (cellResult source result target words % 2 ^ target.bits))).next sh := by
  have widened := cell_widen (𝕜 := 𝕜) source result target fits words
  rw [read_range source] at widened
  cases v with
  | int z =>
    simp only [exec, IntegerKind.ptx, PtxSem.Semantics.CTy.width, low, withSome, plain, Bool.false_eq_true, ite_false, bits]
    simp only [IntegerKind.ptx] at widened
    rw [widened]
  | num f x =>
    simp only [exec, IntegerKind.ptx, PtxSem.Semantics.CTy.width, low, withSome, plain, Bool.false_eq_true, ite_false, bits, number f x rfl]
    simp only [IntegerKind.ptx] at widened
    rw [widened]
  | pair lo hi =>
    simp only [exec, IntegerKind.ptx, PtxSem.Semantics.CTy.width, low, withSome, plain, Bool.false_eq_true, ite_false, bits, pair lo hi rfl]
    simp only [IntegerKind.ptx] at widened
    rw [widened]

omit [IsStrictOrderedRing 𝕜] in
/-- A zero extension to twice the width keeps a number that has no code of its own. The AMDGPU register then has the code of the
operand in its low half and zero in the other, `cell_extends`. -/
theorem convert_keeps_number (L : Launch 𝕜) (tid : Nat) (r : Option PtxSem.Semantics.IRnd) (m : FMods) (source result : IntegerKind)
    (held : IntegerWidth) (dst : Reg (.bits result.width.ptx)) (a : Operand (.bits held.ptx)) (th : Thread 𝕜) (sh : CTAShared 𝕜) (plain : m.sat = false)
    {f : FloatFormat} {x : ExtReal 𝕜} (low : Val.chop held.ptx source.width.ptx (th.eval a) = some (.num f x)) (zero : source.signed = false)
    (size : f.regWidth? = some source.width.ptx) (double : source.width.ptx.double? = some result.width.ptx) :
    exec L tid (.cvt r m result.ptx source.ptx result.width.ptx held.ptx dst a) th sh = .next (th.set dst (.pair (.num f x) (.int 0))).next sh := by
  simp only [exec, IntegerKind.ptx, PtxSem.Semantics.CTy.width, PtxSem.Semantics.CTy.ity, low, withSome, plain, Bool.false_eq_true, ite_false, zero, size, double,
    and_self, ite_true, PtxSem.Semantics.ITy.widen]

omit [IsStrictOrderedRing 𝕜] in
/-- A truncation to half the width keeps the low half of a pair. The AMDGPU register then has the code of that half, `cell_cuts`. -/
theorem convert_keeps_low (L : Launch 𝕜) (tid : Nat) (r : Option PtxSem.Semantics.IRnd) (m : FMods) (source result : IntegerKind)
    (held : IntegerWidth) (dst : Reg (.bits result.width.ptx)) (a : Operand (.bits held.ptx)) (th : Thread 𝕜) (sh : CTAShared 𝕜) (plain : m.sat = false)
    {lo hi : Val 𝕜} (low : Val.chop held.ptx source.width.ptx (th.eval a) = some (.pair lo hi))
    (half : result.width.ptx.double? = some source.width.ptx) :
    exec L tid (.cvt r m result.ptx source.ptx result.width.ptx held.ptx dst a) th sh = .next (th.set dst lo).next sh := by
  simp only [exec, IntegerKind.ptx, PtxSem.Semantics.CTy.width, PtxSem.Semantics.CTy.ity, low, withSome, plain, Bool.false_eq_true, ite_false, half,
    ite_true, PtxSem.Semantics.ITy.widen]

/-- The bits after a zero extension are those of the operand, with zeros above. -/
theorem cell_extends (source result : IntegerKind) (zero : source.signed = false) (wider : source.width.bits ≤ result.width.bits) (words : List Nat) :
    cellResult source result result.width words % 2 ^ result.width.bits = joinWords words % 2 ^ source.width.bits := by
  rw [cellResult, join_split, read_modulo, read_range, zero]
  exact Int.emod_eq_of_lt (Int.emod_nonneg _ (by positivity))
    (lt_of_lt_of_le (Int.emod_lt_of_pos _ (by positivity)) (pow_le_pow_right₀ (by norm_num) wider))

/-- The bits after a truncation are the low ones of the operand. -/
theorem cell_cuts (source result : IntegerKind) (narrower : result.width.bits ≤ source.width.bits) (words : List Nat) :
    cellResult source result result.width words % 2 ^ result.width.bits = joinWords words % 2 ^ result.width.bits := by
  have divides : (2 : ℤ) ^ result.width.bits ∣ 2 ^ source.width.bits := pow_dvd_pow 2 narrower
  rw [cellResult, join_split, read_modulo, ← Int.emod_emod_of_dvd _ divides, read_modulo, Int.emod_emod_of_dvd _ divides]

omit [IsStrictOrderedRing 𝕜] in
/-- Every `cvt` that PTX refuses, whatever the other operands are. There is `.sat` between integers, a source without the low bits, a
register narrower than the type of the result, a conversion to an integer without its rounding, a packed result, and an integer source
without exact bits. -/
theorem convert_refused (L : Launch 𝕜) (tid : Nat) (r : Option PtxSem.Semantics.IRnd) (m : FMods) (dt st : PtxSem.Semantics.CTy)
    (dw sw : PtxSem.Semantics.Width) (dst : Reg (.bits dw)) (a : Operand (.bits sw)) (th : Thread 𝕜) (sh : CTAShared 𝕜)
    (case : (∃ s w s' w', dt = .int s w ∧ st = .int s' w' ∧ m.sat = true) ∨ Val.chop sw st.width (th.eval a) = none ∨
      dw.bits < dt.width.bits ∨ (∃ s w u, dt = .int s w ∧ st = .flt u ∧ r = none) ∨ (∃ t, dt = .flt t ∧ t.packed = true) ∨
      (∃ s w z f, dt = .flt f ∧ st = .int s w ∧ Val.chop sw w (th.eval a) = some z ∧ z.bits? w = none)) :
    ∃ why, exec L tid (.cvt r m dt st dw sw dst a) th sh = .wrong why := by
  have narrow (v : Val 𝕜) (small : dw.bits < dt.width.bits) : dt.ity.widen dw v = none := by
    have width : dt.ity.width = dt.width := by cases dt <;> rfl
    unfold PtxSem.Semantics.ITy.widen
    rw [width, ite_eq_right (fun same => by rw [same] at small; exact lt_irrefl _ small)]
    cases v with
    | int z => exact ite_eq_right (not_lt.mpr (le_of_lt small))
    | _ => rfl
  simp only [exec]
  cases low : Val.chop sw st.width (th.eval a) with
  | none => exact ⟨_, rfl⟩
  | some v =>
    rcases case with ⟨s, w, s', w', rfl, rfl, sat⟩ | missing | small | ⟨s, w, u, rfl, rfl, rfl⟩ | ⟨t, rfl, packed⟩ | ⟨s, w, z, f, rfl, rfl, here, lacks⟩
    · simp only [withSome, sat, ite_true]; exact ⟨_, rfl⟩
    · rw [low] at missing; cases missing
    · simp only [withSome, narrow _ small]
      cases dt <;> cases st <;> cases v <;> simp only <;> repeat' (first | exact ⟨_, rfl⟩ | split)
    · simp only [withSome]; exact ⟨_, rfl⟩
    · cases st <;> simp only [withSome, packed, ite_true] <;> exact ⟨_, rfl⟩
    · rw [show PtxSem.Semantics.CTy.width (.int s w) = w from rfl, here] at low
      obtain rfl := Option.some.inj low
      simp only [withSome, PtxSem.Semantics.CTy.width, lacks]
      split_ifs <;> exact ⟨_, rfl⟩

/-- The values of the review. -/
example : cellResult ⟨true, .w32⟩ ⟨false, .w8⟩ .w32 [0xffffffff] = 255 := by decide
example : cellResult ⟨false, .w32⟩ ⟨true, .w8⟩ .w64 [0x80] = 0xffffffffffffff80 := by decide
example : cellResult ⟨true, .w8⟩ ⟨false, .w16⟩ .w32 [0x80] = 0xff80 := by decide

/-! ### Packed conversions -/

omit [FloorRing 𝕜] [IsStrictOrderedRing 𝕜] [LinearOrder 𝕜] [Field 𝕜] [Spec.Transcendental 𝕜] in
theorem lower_half (word : Word) (upper : Bool) : half (halfWord word upper) false = half word upper := by
  apply BitVec.eq_of_toNat_eq
  cases upper <;> simp [half, halfWord, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]

omit [IsStrictOrderedRing 𝕜] in
/-- `cvt.rn.t.f32 dst, a, b` for every packed type. -/
theorem pack_step (L : Launch 𝕜) (tid : Nat) (t : FTy) (dst : Reg (.bits .w32)) (a b : Operand (.bits .w32)) (th : Thread 𝕜)
    (sh : CTAShared 𝕜) (packed : t.packed = true) (x y : Value) (ha : SameElement .f32 false (th.eval a) x)
    (hb : SameElement .f32 false (th.eval b) y) :
    exec L tid (.cvtPack t dst a b) th sh =
      withSome ((order x).bind fun p => (order y).map fun q =>
        (Val.pair (.num t.fmt (cast 𝕜 q)) (.num t.fmt (cast 𝕜 p)) : Val 𝕜)) badFloat fun exact =>
        .next (th.set dst exact).next sh := by
  have first : PtxSem.Semantics.FP.ofVal .fp32 (th.eval a) = (order x).map (cast 𝕜) := ha
  have second : PtxSem.Semantics.FP.ofVal .fp32 (th.eval b) = (order y).map (cast 𝕜) := hb
  simp only [exec, packed, Bool.not_true, Bool.false_eq_true, ite_false, first, second, PtxSem.Semantics.FP.exactLanes, ite_true]
  cases order x with
  | none => rfl
  | some p => cases order y <;> rfl

/-- The halves of `PackHalfExpected` are the PTX results, rounded once. A NaN operand, an error in PTX, gives a NaN. -/
theorem pack_half_result {word value : Word} {upper : Bool} (holds : F16.decode (half value upper) = F16.roundValue (F32.decode word)) :
    (∀ p : Line, order (F32.decode word) = some p → p.RoundedTo .fp16 (F16.decode (half value upper))) ∧
      (F32.decode word = .nan → F16.decode (half value upper) = .nan) := by
  refine ⟨fun p is => ?_, fun nan => by rw [holds, nan]; rfl⟩
  have rounded := held_rounded (element := .f16) (by simp) (word := halfWord value upper)
    (show F16.decode (half (halfWord value upper) false) = _ by rw [lower_half]; exact holds) is
  rw [show Element.f16.value (halfWord value upper) 0 = F16.decode (half (halfWord value upper) false) from rfl, lower_half] at rounded
  exact rounded

/-- The halves of `RoundBf16Expected` and `FloatPackBf16Expected` are the PTX results, rounded once. -/
theorem pack_bf16_result {word : Word} {code : Half} (holds : RoundsToBf16 word code) :
    (∀ p : Line, order (F32.decode word) = some p → p.RoundedTo .bf16 (F32.decodeBf16 code)) ∧
      (F32.decode word = .nan → F32.decodeBf16 code = .nan) := by
  have proper := word_proper word
  unfold RoundsToBf16 at holds
  cases decoded : F32.decode word with
  | nan => rw [decoded] at holds; exact ⟨fun _ is => by (cases is), fun _ => holds⟩
  | inf negative =>
    rw [decoded] at holds
    refine ⟨fun _ is => ?_, fun nan => by cases nan⟩
    cases negative <;> cases is <;> exact holds
  | finite negative m =>
    rw [decoded] at holds
    obtain ⟨fits, large⟩ := holds
    refine ⟨fun _ is => ?_, fun nan => by cases nan⟩
    cases is
    have nonneg := proper _ _ decoded
    have size : |FloatFormat.bf16.round (F32.signed negative m)| = FloatFormat.bf16.round m := by
      rw [Line.round_signed]
      cases negative <;> simp [F32.signed, abs_of_nonneg (Line.format_nonneg .bf16 nonneg)]
    refine (Line.rounded_number _ _ _).mpr ?_
    split_ifs with inside
    · rw [fits inside, Line.order_number, size, ← Line.round_signed]
    · rw [large inside]
      have positive : 0 < m := nonneg.lt_of_ne fun zero => inside (by
        rw [size, ← zero, Line.format_zero]; exact top_nonneg .bf16)
      cases negative <;> simp [F32.signed, positive, positive.le]

/-- The OCP format of the PTX syntax. -/
def ocpOf : PtxSem.Semantics.F8 → OcpFormat
  | .e4m3 => .e4m3 | .e5m2 => .e5m2

omit [Spec.Transcendental 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Every byte of a 16-bit register is the same operand in both semantics. A NaN has no value. -/
theorem byte_bits (f : PtxSem.Semantics.F8) (upper : Bool) (code : Half) :
    ((.int code.toNat : Val 𝕜).half .w8 upper).bind (PtxSem.Semantics.FP.ofVal f.fmt) =
      (order (FloatCode.decode (ocpOf f).format ((code.extractLsb' (if upper then 8 else 0) 8).setWidth _))).map (cast 𝕜) := by
  have small := code.isLt
  have byte : (if upper then (code.toNat : ℤ) / 2 ^ 8 % 2 ^ 8 else (code.toNat : ℤ) % 2 ^ 8) =
      ((code.extractLsb' (if upper then 8 else 0) 8).toNat : ℤ) := by
    cases upper <;> simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  change PtxSem.Semantics.FP.ofBits f.fmt (if upper then (code.toNat : ℤ) / 2 ^ 8 % 2 ^ 8 else (code.toNat : ℤ) % 2 ^ 8) = _
  rw [byte]
  cases f with
  | e4m3 => exact code_value (F := .e4m3fn) (.inr rfl) (code.extractLsb' (if upper then 8 else 0) 8)
  | e5m2 => exact code_value (F := .e5m2) (.inl rfl) (code.extractLsb' (if upper then 8 else 0) 8)

omit [IsStrictOrderedRing 𝕜] in
/-- `cvt.rn.f16x2.{e4m3x2|e5m2x2}`: each half gets the number of its byte, and a NaN is an error. -/
theorem unpack_step (L : Launch 𝕜) (tid : Nat) (f : PtxSem.Semantics.F8) (dst : Reg (.bits .w32)) (a : Operand (.bits .w16))
    (th : Thread 𝕜) (sh : CTAShared 𝕜) (code : Half) (ha : th.eval a = .int code.toNat) :
    exec L tid (.cvtFromF8x2 f dst a) th sh =
      exactStep .f16x2 {} dst th sh fun upper =>
        order (FloatCode.decode (ocpOf f).format ((code.extractLsb' (if upper then 8 else 0) 8).setWidth _)) := by
  have lanes : (fun upper => ((th.eval a).half .w8 upper).bind (PtxSem.Semantics.FP.ofVal f.fmt)) = fun upper =>
      (order (FloatCode.decode (ocpOf f).format ((code.extractLsb' (if upper then 8 else 0) 8).setWidth _))).map fun exact =>
        cast 𝕜 (if ({} : FMods).sat then exact.sat else exact) := by
    funext upper
    rw [ha, byte_bits]
    rfl
  exact congrArg (fun lanes => withSome (PtxSem.Semantics.FP.exactLanes .f16x2 lanes) badFloat fun result =>
    PtxSem.Semantics.Outcome.next (th.set dst result).next sh) lanes

/-- A place clamped to the finite numbers of a format. -/
def clampTo (F : FloatFormat) (p : Line) : Line := .number (-F.maxFinite) ⊔ (.number F.maxFinite ⊓ p)

omit [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem cast_clamp (kind : OcpFormat) (p : Line) :
    PtxSem.Semantics.FP.clampFinite kind.format (cast 𝕜 p) = cast 𝕜 (clampTo kind.format p) := by
  have top : (kind.format.maxFinite : 𝕜) = ((kind.format.maxFinite : ℚ) : 𝕜) := by
    cases kind <;> norm_num [OcpFormat.format, FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.e4m3fn, FloatFormat.e5m2]
  have ordered : (0 : ℚ) ≤ kind.format.maxFinite := by
    cases kind <;> norm_num [OcpFormat.format, FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.e4m3fn, FloatFormat.e5m2]
  have number_le {x y : ℚ} (below : x ≤ y) : Line.number x ≤ Line.number y :=
    WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr below)
  rcases p with _ | _ | x
  · have low : clampTo kind.format ⊥ = .number (-kind.format.maxFinite) := by
      rw [clampTo, inf_bot_eq, sup_bot_eq]
    change ((-(kind.format.maxFinite : 𝕜) : 𝕜) : ExtReal 𝕜) = cast 𝕜 (clampTo kind.format ⊥)
    rw [low, cast_number, top, Rat.cast_neg]
  · have high : clampTo kind.format ⊤ = .number kind.format.maxFinite := by
      rw [clampTo, inf_top_eq, sup_eq_right]
      exact number_le (by linarith)
    change (((kind.format.maxFinite : 𝕜)) : ExtReal 𝕜) = cast 𝕜 (clampTo kind.format ⊤)
    rw [high, cast_number, top]
  · have within : clampTo kind.format (.number x) = .number (max (-kind.format.maxFinite) (min kind.format.maxFinite x)) := rfl
    change ((max (-(kind.format.maxFinite : 𝕜)) (min (kind.format.maxFinite : 𝕜) ((x : ℚ) : 𝕜)) : 𝕜) : ExtReal 𝕜) =
      cast 𝕜 (clampTo kind.format (.number x))
    rw [within, cast_number, top, Rat.cast_max, Rat.cast_min, Rat.cast_neg]

/-- `cvt.rn.satfinite.{e4m3x2|e5m2x2}.f32 dst, a, b`: the operands clamped to the finite numbers, `a` in the upper byte. A NaN is
an error. -/
theorem saturate_step (L : Launch 𝕜) (tid : Nat) (f : PtxSem.Semantics.F8) (dst : Reg (.bits .w16)) (a b : Operand (.bits .w32))
    (th : Thread 𝕜) (sh : CTAShared 𝕜) (x y : Value) (ha : SameElement .f32 false (th.eval a) x)
    (hb : SameElement .f32 false (th.eval b) y) :
    exec L tid (.cvtToF8x2 f dst a b) th sh =
      withSome ((order x).bind fun p => (order y).map fun q =>
        (Val.pair (.num f.fmt (cast 𝕜 (clampTo f.fmt q))) (.num f.fmt (cast 𝕜 (clampTo f.fmt p))) : Val 𝕜)) badFloat fun exact =>
        .next (th.set dst exact).next sh := by
  have first : PtxSem.Semantics.FP.ofVal .fp32 (th.eval a) = (order x).map (cast 𝕜) := ha
  have second : PtxSem.Semantics.FP.ofVal .fp32 (th.eval b) = (order y).map (cast 𝕜) := hb
  have same : f.fmt = (ocpOf f).format := by cases f <;> rfl
  simp only [exec, first, second, same]
  cases order x with
  | none => rfl
  | some p =>
    cases order y with
    | none => rfl
    | some q => simp only [Option.map_some, Option.bind_some, withSome, cast_clamp]

/-- The bytes of `PackOcpExpected` are the clamped PTX results, rounded once. Nothing is out of range after the clamp. -/
theorem saturate_result {kind : OcpFormat} {operand : Value} {code : BitVec 8} (holds : SaturatesIn kind.format operand code) {p : Line}
    (is : order operand = some p) : ∃ exact : ℚ, clampTo kind.format p = .number exact ∧
      order (FloatCode.decode kind.format (code.setWidth _)) = some (Line.number (kind.format.round exact)) := by
  obtain ⟨exact, clamped, value⟩ := holds p is
  exact ⟨exact, clamped.symm, value⟩

/-! ### `redux.sync` of `.f32` -/

/-- The magnitude of a place. -/
def absLine (p : Line) : Line :=
  match (p : Option (Option ℚ)) with
  | some (some x) => .number |x|
  | _ => ⊤

omit [FloorRing 𝕜] in
theorem cast_abs (p : Line) : PtxSem.Semantics.FP.un .abs (cast 𝕜 p) = some (cast 𝕜 (absLine p)) := by
  rcases p with _ | _ | x
  · rfl
  · rfl
  · change some (((|((x : ℚ) : 𝕜)| : 𝕜)) : ExtReal 𝕜) = some (cast 𝕜 (Line.number |x|))
    rw [cast_number, Rat.cast_abs]

/-- The mask of `ReduceFloatRowsExpected` and `ReduceFloatGroupsExpected` takes the magnitude. -/
theorem redux_magnitude (word : Word) : order (F32.decode (0x7fffffff &&& word)) = (order (F32.decode word)).map absLine := by
  rw [decode_magnitude]
  have proper := word_proper word
  cases decoded : F32.decode word with
  | nan => rfl
  | inf negative => cases negative <;> rfl
  | finite negative m =>
    have nonneg := proper _ _ decoded
    change some (Line.number m) = some (Line.number |F32.signed negative m|)
    cases negative <;> simp [F32.signed, abs_of_nonneg nonneg]

/-- The least or the largest of the places. -/
def extremeLine (least : Bool) (places : List Line) : Option Line := if least then places.min? else places.max?

omit [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem cast_extreme (least : Bool) (places : List Line) :
    (if least then (places.map (cast 𝕜)).min? else (places.map (cast 𝕜)).max?) = (extremeLine least places).map (cast 𝕜) := by
  have monotone := (cast_strictMono (𝕜 := 𝕜)).monotone
  have small (rest : List Line) (first : Line) :
      (rest.map (cast 𝕜)).foldl min (cast 𝕜 first) = cast 𝕜 (rest.foldl min first) := by
    induction rest generalizing first with
    | nil => rfl
    | cons next rest known => simp only [List.map_cons, List.foldl_cons]; rw [← monotone.map_min, known]
  have large (rest : List Line) (first : Line) :
      (rest.map (cast 𝕜)).foldl max (cast 𝕜 first) = cast 𝕜 (rest.foldl max first) := by
    induction rest generalizing first with
    | nil => rfl
    | cons next rest known => simp only [List.map_cons, List.foldl_cons]; rw [← monotone.map_max, known]
  cases places with
  | nil => cases least <;> rfl
  | cons first rest =>
    cases least
    · exact congrArg some (large rest first)
    · exact congrArg some (small rest first)

/-- The PTX result for the operands of the members: the least or the largest one, or that of the magnitudes. A NaN has no place. -/
def reduced (least abs : Bool) (values : List Value) : Option Line :=
  (values.mapM order).bind fun places => extremeLine least (if abs then places.map absLine else places)

theorem places_of {lanes : List (Fin 64)} {value : Fin 64 → Value} : ∀ {places : List Line},
    (lanes.map value).mapM order = some places →
    (∀ lane ∈ lanes, order (value lane) = some ((order (value lane)).getD ⊥)) ∧ places = lanes.map fun lane => (order (value lane)).getD ⊥ := by
  induction lanes with
  | nil => intro places same; cases same; simp
  | cons lane rest known =>
    intro places same
    rw [List.map_cons, List.mapM_cons] at same
    cases first : order (value lane) with
    | none => rw [first] at same; cases same
    | some p =>
      cases later : (rest.map value).mapM order with
      | none => rw [first, later] at same; cases same
      | some others =>
        rw [first, later] at same
        cases same
        obtain ⟨each, rfl⟩ := known later
        exact ⟨List.forall_mem_cons.mpr ⟨by rw [first]; rfl, each⟩, by rw [List.map_cons, first]; rfl⟩

/-- The register of `ReduceFloatRowsExpected` and `ReduceFloatGroupsExpected` is the PTX result, which one of the operands has or its
magnitude, so it is not rounded. `lanes` are the members. -/
theorem redux_result {least abs : Bool} {lanes : List (Fin 64)} {word : Fin 64 → Word} {out : Word}
    (holds : ∀ values : Fin 64 → Line,
      (∀ other ∈ lanes, order (F32.decode (if abs then 0x7fffffff &&& word other else word other)) = some (values other)) →
      order (F32.decode out) = if least then (lanes.map values).min? else (lanes.map values).max?) {p : Line}
    (is : reduced least abs (lanes.map fun lane => F32.decode (word lane)) = some p) : order (F32.decode out) = some p := by
  obtain ⟨places, read, result⟩ := Option.bind_eq_some_iff.mp is
  obtain ⟨each, rfl⟩ := places_of read
  rw [← result, extremeLine]
  cases abs with
  | false => exact holds _ each
  | true =>
    have read := holds (fun lane => absLine ((order (F32.decode (word lane))).getD ⊥)) fun lane member => by
      simp only [ite_true]
      rw [redux_magnitude, each lane member]
      rfl
    simpa only [ite_true, List.map_map, Function.comp_def] using read

theorem no_places (values : List Value) : values.mapM order = none ↔ ∃ value ∈ values, order value = none := by
  induction values with
  | nil => simp
  | cons value rest known =>
    rw [List.mapM_cons, List.exists_mem_cons_iff, ← known]
    cases order value <;> cases rest.mapM order <;> simp

/-- PTX has no result exactly where a member has a NaN. -/
theorem redux_refused (least abs : Bool) (first : Value) (rest : List Value) :
    reduced least abs (first :: rest) = none ↔ ∃ value ∈ first :: rest, order value = none := by
  rw [← no_places, reduced, List.mapM_cons]
  cases order first with
  | none => simp
  | some p =>
    cases rest.mapM order with
    | none => simp
    | some places => cases least <;> cases abs <;> simp [extremeLine]

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem mapM_known {α β ε : Type} {read : α → Except ε β} {value : α → β} : ∀ {list : List α},
    (∀ source ∈ list, read source = .ok (value source)) → list.mapM read = .ok (list.map value)
  | [], _ => rfl
  | source :: rest, known => by
    rw [List.mapM_cons, known source List.mem_cons_self, mapM_known fun other member => known other (List.mem_cons_of_mem _ member)]
    rfl

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem mapM_places (values : List Value) :
    values.mapM (fun value => (order value).map (cast 𝕜)) = (values.mapM order).map (List.map (cast 𝕜)) := by
  induction values with
  | nil => rfl
  | cons value rest known =>
    rw [List.mapM_cons, List.mapM_cons, known]
    cases order value with
    | none => rfl
    | some p => cases rest.mapM order <;> rfl

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem mapM_mapped {α β γ : Type} (read : β → Option γ) (value : α → β) : ∀ list : List α,
    (list.map value).mapM read = list.mapM fun source => read (value source)
  | [] => rfl
  | source :: rest => by rw [List.map_cons, List.mapM_cons, List.mapM_cons, mapM_mapped read value rest]

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem mapM_same {α β : Type} {read other : α → Option β} : ∀ {list : List α}, (∀ source ∈ list, read source = other source) →
    list.mapM read = list.mapM other
  | [], _ => rfl
  | source :: rest, same => by
    rw [List.mapM_cons, List.mapM_cons, same source List.mem_cons_self,
      mapM_same fun next member => same next (List.mem_cons_of_mem _ member)]

/-- `redux.sync.{min|max}{.abs}.f32` for the lanes `first :: rest`, which PTX performs together. Every lane gets the reduced value, and
a NaN operand is an error. -/
theorem redux_step (L : Launch 𝕜) (least abs : Bool) (t : PtxSem.Semantics.ITy) (float : t.basic = .f)
    (first : ℕ × PtxSem.Semantics.Waiting 𝕜) (rest : List (ℕ × PtxSem.Semantics.Waiting 𝕜)) (sh : CTAShared 𝕜)
    (dst : ℕ × PtxSem.Semantics.Waiting 𝕜 → Reg (.bits .w32)) (a mask : ℕ × PtxSem.Semantics.Waiting 𝕜 → Operand (.bits .w32))
    (x : ℕ × PtxSem.Semantics.Waiting 𝕜 → Value)
    (is : ∀ lane ∈ first :: rest, lane.2.instr = .redux (if least then .min else .max) abs t (dst lane) (a lane) (mask lane))
    (same : ∀ lane ∈ first :: rest, SameElement .f32 false (lane.2.th.eval (a lane)) (x lane)) :
    PtxSem.Semantics.performCollective L (first :: rest) sh =
      match reduced least abs ((first :: rest).map x) with
      | some p => .ok ((first :: rest).map fun lane => (lane.1, lane.2.th.set (dst lane) (.num .fp32 (cast 𝕜 p))), sh)
      | none => .error badFloat := by
  have numbers : ((first :: rest).map fun lane => lane.2.th.eval (a lane)).mapM (PtxSem.Semantics.FP.scalar .f32) =
      (((first :: rest).map x).mapM order).map (List.map (cast 𝕜)) := by
    rw [← mapM_places, mapM_mapped, mapM_mapped]
    exact mapM_same fun lane member => same lane member
  have magnitudes (places : List Line) : (places.map (cast 𝕜)).mapM (PtxSem.Semantics.FP.un .abs) =
      some ((places.map absLine).map (cast 𝕜)) := by
    induction places with
    | nil => rfl
    | cons p rest known => rw [List.map_cons, List.mapM_cons, cast_abs, known]; rfl
  have order_ : (if least then PtxSem.Semantics.ReduxOp.min else .max) = .min ↔ least = true := by cases least <;> simp
  unfold PtxSem.Semantics.performCollective
  simp only [List.head?_cons, is first List.mem_cons_self]
  rw [mapM_known (value := fun lane => lane.2.th.eval (a lane)) (list := first :: rest) ?reads]
  case reads => intro lane member; rw [is lane member]; rfl
  simp only [bind, Except.bind, float, ite_true, numbers, order_]
  cases read : ((first :: rest).map x).mapM order with
  | none => simp only [reduced, read, Option.map_none, Option.bind_none]; rfl
  | some places =>
    have some_ : ∃ p, extremeLine least (if abs then places.map absLine else places) = some p := by
      cases found : extremeLine least (if abs then places.map absLine else places) with
      | some p => exact ⟨p, rfl⟩
      | none =>
        have missing : reduced least abs ((first :: rest).map x) = none := by rw [reduced, read]; exact found
        rw [List.map_cons, (no_places _).mpr ((redux_refused least abs (x first) (rest.map x)).mp missing)] at read
        cases read
    obtain ⟨p, found⟩ := some_
    have magnitude : (if abs then (places.map (cast 𝕜)).mapM (PtxSem.Semantics.FP.un .abs) else some (places.map (cast 𝕜))) =
        some ((if abs then places.map absLine else places).map (cast 𝕜)) := by
      cases abs with
      | false => rfl
      | true => exact magnitudes places
    simp only [Option.map_some, magnitude, cast_extreme, found, reduced, read, Option.bind_some, pure, Except.pure]
    rw [mapM_known (value := fun lane => (lane.1, lane.2.th.set (dst lane) (.num .fp32 (cast 𝕜 p)))) (list := first :: rest) ?writes]
    case writes => intro lane member; rw [is lane member]

/-! ### The lanes of a `.sync` collective -/

/-- The `.sync` collectives of PTX, up to `Instr.pairs`. -/
inductive SyncOp where
  | shuffle (mode : PtxSem.Semantics.ShflMode)
  | elect
  | meet
  | vote (mode : PtxSem.Semantics.VoteMode)
  | ballot
  | redux (op : PtxSem.Semantics.ReduxOp) (abs : Bool) (type : PtxSem.Semantics.ITy)
  deriving DecidableEq

def syncOp : PtxSem.Semantics.Instr → Option SyncOp
  | .shfl mode .. => some (.shuffle mode)
  | .elect .. => some .elect
  | .warpSync .. => some .meet
  | .vote mode .. => some (.vote mode)
  | .ballot .. => some .ballot
  | .redux op abs type .. => some (.redux op abs type)
  | _ => none

theorem sync_collective (instr : PtxSem.Semantics.Instr) : instr.collective? = some false ↔ (syncOp instr).isSome := by
  cases instr <;> simp [PtxSem.Semantics.Instr.collective?, syncOp]

theorem sync_pairs {instr other : PtxSem.Semantics.Instr} {op : SyncOp} (is : syncOp instr = some op) :
    other.pairs instr = true ↔ syncOp other = some op := by
  cases instr <;> simp only [syncOp, Option.some.injEq, reduceCtorEq] at is <;> subst is <;>
    cases other <;> simp [PtxSem.Semantics.Instr.pairs, syncOp, and_assoc]

/-- What a lane does in PTX, in the terms of `verdict`. A lane at an `.aligned` collective has not come. The member mask is an
integer of 32 bits, as a register holds it. -/
def Seen (seen : LaneState 𝕜) (state : LaneAt SyncOp) : Prop :=
  match seen with
  | .absent => state = .absent
  | .exited => state = .exited
  | .busy => state = .busy
  | .waiting w =>
    match syncOp w.instr with
    | none => state = .busy
    | some op => ∃ members : Word, w.mask = some members.toNat ∧ state = .waiting op members

abbrev Joined (𝕜 : Type) := List (ℕ × Waiting 𝕜)

/-- The lanes of `joined` wait for `op`, and are those of `found`. -/
def Joins (seen : ℕ → LaneState 𝕜) (base : ℕ) (op : SyncOp) (found : List (Fin 32)) (joined : Joined 𝕜) : Prop :=
  joined.map Prod.fst = found.map (fun lane => base + lane.val) ∧
    ∀ member ∈ joined, seen member.1 = .waiting member.2 ∧ syncOp member.2.instr = some op

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
/-- A loop over the members whose body does what `Verdict.collect` does for one lane. -/
theorem collect_loop {seen : ℕ → LaneState 𝕜} {base : ℕ} {lanes : Fin 32 → LaneAt SyncOp} {elect : Bool} {op : SyncOp} {members : Word}
    {f : ℕ → Option (Option (Joined 𝕜)) × Joined 𝕜 → Except String (ForInStep (Option (Option (Joined 𝕜)) × Joined 𝕜))}
    (other : ∀ (lane : Fin 32) joined, members.getLsbD lane = false → f lane (none, joined) = .ok (.yield (none, joined)))
    (absent : ∀ (lane : Fin 32) joined, members.getLsbD lane = true → lanes lane = .absent → ∃ why, f lane (none, joined) = .error why)
    (exited : ∀ (lane : Fin 32) joined, members.getLsbD lane = true → lanes lane = .exited →
      f lane (none, joined) = .ok (if elect then .done (some none, joined) else .yield (none, joined)))
    (busy : ∀ (lane : Fin 32) joined, members.getLsbD lane = true → lanes lane = .busy → f lane (none, joined) = .ok (.done (some none, joined)))
    (unpaired : ∀ (lane : Fin 32) joined op' mask, members.getLsbD lane = true → lanes lane = .waiting op' mask → op' ≠ op →
      f lane (none, joined) = .ok (.done (some none, joined)))
    (differs : ∀ (lane : Fin 32) joined mask, members.getLsbD lane = true → lanes lane = .waiting op mask → mask ≠ members →
      ∃ why, f lane (none, joined) = .error why)
    (joins : ∀ (lane : Fin 32) joined, members.getLsbD lane = true → lanes lane = .waiting op members →
      ∃ w, seen (base + lane) = .waiting w ∧ syncOp w.instr = some op ∧
        f lane (none, joined) = .ok (.yield (none, joined ++ [(base + lane.val, w)]))) :
    ∀ (rest found : List (Fin 32)) (joined : Joined 𝕜), Joins seen base op found joined →
      match Verdict.collect elect op members lanes rest found with
      | .wrong => ∃ why, forIn (rest.map Fin.val) (none, joined) f = .error why
      | .wait => ∃ joined', forIn (rest.map Fin.val) (none, joined) f = .ok (some none, joined')
      | .go found' => ∃ joined', forIn (rest.map Fin.val) (none, joined) f = .ok (none, joined') ∧ Joins seen base op found' joined' := by
  intro rest
  induction rest with
  | nil => intro found joined good; exact ⟨joined, rfl, good⟩
  | cons lane rest known =>
    intro found joined good
    rw [Verdict.collect, List.map_cons, List.forIn_cons]
    cases member : members.getLsbD lane with
    | false => rw [other lane joined member]; exact known found joined good
    | true =>
      simp only [ite_true]
      cases at_ : lanes lane with
      | absent => obtain ⟨why, fails⟩ := absent lane joined member at_; exact ⟨why, by rw [fails]; rfl⟩
      | busy => exact ⟨joined, by rw [busy lane joined member at_]; rfl⟩
      | exited =>
        rw [exited lane joined member at_]
        cases elect with
        | true => exact ⟨joined, rfl⟩
        | false => exact known found joined good
      | waiting op' mask =>
        dsimp only
        by_cases paired : op' = op
        · subst paired
          rw [ite_eq_right (not_not.mpr rfl)]
          by_cases same : mask = members
          · subst same
            rw [ite_eq_right (not_not.mpr rfl)]
            obtain ⟨w, waits, is, next⟩ := joins lane joined member at_
            rw [next]
            refine known (found ++ [lane]) _ ⟨by simp [good.1], fun entry inside => ?_⟩
            rcases List.mem_append.mp inside with old | new
            · exact good.2 entry old
            · rw [List.mem_singleton.mp new]; exact ⟨waits, is⟩
          · rw [ite_eq_left same]
            obtain ⟨why, fails⟩ := differs lane joined mask member at_ same
            exact ⟨why, by rw [fails]; rfl⟩
        · rw [ite_eq_left paired]
          exact ⟨joined, by rw [unpaired lane joined op' mask member at_ paired]; rfl⟩

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
/-- PTX lets a lane go, waits, or has an error exactly as `verdict` says. -/
theorem group_verdict {seen : ℕ → LaneState 𝕜} {lanes : Fin 32 → LaneAt SyncOp} {base : ℕ} (whole : base % 32 = 0)
    (shows : ∀ lane : Fin 32, Seen (seen (base + lane)) (lanes lane)) {lane : Fin 32} {op : SyncOp} {members : Word}
    (waits : lanes lane = .waiting op members) :
    match verdict (decide (op = .elect)) lanes lane with
    | .wrong => ∃ why, PtxSem.Semantics.group seen (base + lane) = .error why
    | .wait => PtxSem.Semantics.group seen (base + lane) = .ok none
    | .go found => ∃ joined, PtxSem.Semantics.group seen (base + lane) = .ok (some joined) ∧ Joins seen base op found joined := by
  have small := lane.isLt
  have low : (base + lane.val) % 32 = lane.val := by omega
  have high : (base + lane.val) / 32 * 32 = base := by omega
  have at_ (l : Fin 32) : match lanes l with
      | .absent => seen (base + l) = .absent
      | .exited => seen (base + l) = .exited
      | .busy => seen (base + l) = .busy ∨ ∃ w, seen (base + l) = .waiting w ∧ syncOp w.instr = none
      | .waiting op mask => ∃ w, seen (base + l) = .waiting w ∧ syncOp w.instr = some op ∧ w.mask = some mask.toNat := by
    have shown := shows l
    unfold Seen at shown
    cases is : seen (base + l) with
    | waiting w =>
      rw [is] at shown
      dsimp only at shown
      cases kind : syncOp w.instr with
      | none => rw [kind] at shown; dsimp only at shown; rw [shown]; exact .inr ⟨w, rfl, kind⟩
      | some op => rw [kind] at shown; obtain ⟨mask, named, shown⟩ := shown; rw [shown]; exact ⟨w, rfl, kind, named⟩
    | _ => rw [is] at shown; dsimp only at shown; rw [shown]; first | done | exact .inl rfl
  have own := at_ lane
  rw [waits] at own
  obtain ⟨w, is, kind, named⟩ := own
  have collective : w.instr.collective? = some false := (sync_collective _).mpr (by rw [kind]; rfl)
  have bit (l : Fin 32) : members.toNat.testBit l = members.getLsbD l := rfl
  have electing : (w.instr matches .elect ..) = decide (op = .elect) := by
    cases instr : w.instr <;> rw [instr] at kind <;> simp only [syncOp, Option.some.injEq, reduceCtorEq] at kind <;> subst kind <;> rfl
  cases inside : members.getLsbD lane with
  | false =>
    rw [verdict, waits]
    simp only [inside, Bool.false_eq_true, ite_false]
    unfold PtxSem.Semantics.group
    simp only [is, collective, named, low, bit, inside]
    exact ⟨_, rfl⟩
  | true =>
    have range : List.range 32 = (List.finRange 32).map Fin.val := by decide
    have body : ∃ f : ℕ → Option (Option (Joined 𝕜)) × Joined 𝕜 → Except String (ForInStep (Option (Option (Joined 𝕜)) × Joined 𝕜)),
        PtxSem.Semantics.group seen (base + lane) =
          (do
            let after ← forIn ((List.finRange 32).map Fin.val) (none, []) f
            match after.1 with
            | some result => pure result
            | none => pure (some after.2)) ∧
        ∀ (l : Fin 32) joined, f l (none, joined) =
          if members.getLsbD l then
            match seen (base + l) with
            | .absent => .error "member mask names a lane beyond the CTA"
            | .exited => .ok (if decide (op = .elect) then .done (some none, joined) else .yield (none, joined))
            | .busy => .ok (.done (some none, joined))
            | .waiting w' => if !w'.instr.pairs w.instr then .ok (.done (some none, joined)) else
              if w'.mask ≠ some members.toNat then .error "lanes of a warp collective differ in member mask"
              else .ok (.yield (none, joined ++ [(base + l.val, w')]))
          else .ok (.yield (none, joined)) := by
      refine ⟨fun l state =>
        if members.toNat.testBit l then
          match seen (base + l) with
          | .absent => do
            throw "member mask names a lane beyond the CTA"
            pure (.yield (none, state.2))
          | .exited => if w.instr matches .elect .. then pure (.done (some none, state.2)) else pure (.yield (none, state.2))
          | .busy => pure (.done (some none, state.2))
          | .waiting w' =>
            if !w'.instr.pairs w.instr then pure (.done (some none, state.2)) else
              if w'.mask ≠ some members.toNat then do
                throw "lanes of a warp collective differ in member mask"
                pure (.yield (none, state.2 ++ [(base + l, w')]))
              else pure (.yield (none, state.2 ++ [(base + l, w')]))
        else pure (.yield (none, state.2)), ?_, ?_⟩
      · unfold PtxSem.Semantics.group
        simp only [is, collective, named, low, high, bit, inside, range, Bool.not_true, Bool.false_eq_true, ite_false]
        refine congrArg₂ Except.bind (congrArg (forIn _ _) (funext fun l => funext fun state => ?_)) (funext fun after => ?_)
        · cases members.toNat.testBit l with
          | false => rfl
          | true =>
            cases seen (base + l) <;> rfl
        · cases after.1 <;> rfl
      · intro l joined
        simp only [bit, electing]
        cases members.getLsbD l with
        | false => rfl
        | true =>
          simp only [ite_true]
          cases seen (base + l) with
          | exited => by_cases kind : op = .elect <;> simp [kind] <;> rfl
          | waiting w' =>
            dsimp only
            split_ifs <;> rfl
          | _ => rfl
    obtain ⟨f, whole, step⟩ := body
    have loop := collect_loop (seen := seen) (base := base) (lanes := lanes) (elect := decide (op = .elect)) (op := op) (members := members) (f := f)
      (fun l joined off => by rw [step, off]; rfl)
      (fun l joined on here => by have known := at_ l; rw [here] at known; rw [step, on, known]; exact ⟨_, rfl⟩)
      (fun l joined on here => by have known := at_ l; rw [here] at known; rw [step, on, known]; rfl)
      (fun l joined on here => by
        have known := at_ l
        rw [here] at known
        rcases known with known | ⟨w', known, free⟩
        · rw [step, on, known]; rfl
        · have apart : w'.instr.pairs w.instr = false := by
            rw [Bool.eq_false_iff, Ne, sync_pairs kind, free]; exact Option.some_ne_none op |>.symm
          rw [step, on, known]; simp only [apart]; rfl)
      (fun l joined op' mask on here different => by
        have known := at_ l
        rw [here] at known
        obtain ⟨w', known, kind', -⟩ := known
        have apart : w'.instr.pairs w.instr = false := by
          rw [Bool.eq_false_iff, Ne, sync_pairs kind, kind']; exact fun same => different (Option.some.inj same)
        rw [step, on, known]; simp only [apart]; rfl)
      (fun l joined mask on here different => by
        have known := at_ l
        rw [here] at known
        obtain ⟨w', known, kind', named'⟩ := known
        have paired : w'.instr.pairs w.instr = true := (sync_pairs kind).mpr kind'
        have unlike : ¬mask.toNat = members.toNat := fun same => different (BitVec.eq_of_toNat_eq same)
        rw [step, on, known]
        simp only [paired, named', ite_true, Bool.not_true, Bool.false_eq_true, ite_false, ne_eq, Option.some.injEq, unlike, not_false_eq_true]
        exact ⟨_, rfl⟩)
      (fun l joined on here => by
        have known := at_ l
        rw [here] at known
        obtain ⟨w', known, kind', named'⟩ := known
        have paired : w'.instr.pairs w.instr = true := (sync_pairs kind).mpr kind'
        refine ⟨w', known, kind', ?_⟩
        rw [step, on, known]
        simp only [paired, named', ite_true, Bool.not_true, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false])
      (List.finRange 32) [] [] ⟨rfl, fun member inside => absurd inside List.not_mem_nil⟩
    rw [verdict, waits]
    simp only [inside, ite_true]
    rw [whole]
    cases result : Verdict.collect (decide (op = .elect)) op members lanes (List.finRange 32) [] with
    | wrong => rw [result] at loop; obtain ⟨why, fails⟩ := loop; exact ⟨why, by rw [fails]; rfl⟩
    | wait => rw [result] at loop; obtain ⟨joined, stops⟩ := loop; dsimp only; rw [stops]; rfl
    | go found => rw [result] at loop; obtain ⟨joined, ends, good⟩ := loop; exact ⟨joined, by rw [ends]; rfl, good⟩

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
/-- The same for the lanes of a wave, whose first thread is `start`. The lanes that PTX performs the collective for are those of
`performedWith`, which the rows of `SyncRowSpec` name. -/
theorem wave_group {seen : ℕ → LaneState 𝕜} {state : Fin 64 → LaneAt SyncOp} {start : ℕ} (whole : start % 32 = 0)
    (shows : ∀ lane : Fin 64, Seen (seen (start + lane)) (state lane)) {lane : Fin 64} {op : SyncOp} {members : Word}
    (waits : state lane = .waiting op members) :
    match verdictAt (decide (op = .elect)) state lane with
    | .wrong => ∃ why, PtxSem.Semantics.group seen (start + lane) = .error why
    | .wait => PtxSem.Semantics.group seen (start + lane) = .ok none
    | .go _ => ∃ joined, PtxSem.Semantics.group seen (start + lane) = .ok (some joined) ∧
        joined.map Prod.fst = (performedWith (decide (op = .elect)) state lane).map (fun other => start + other.val) ∧
        ∀ member ∈ joined, seen member.1 = .waiting member.2 ∧ syncOp member.2.instr = some op := by
  have small := lane.isLt
  have at_ : start + lane.val = (start + lane.val / 32 * 32) + lane.val % 32 := by omega
  have known := group_verdict (seen := seen) (base := start + lane.val / 32 * 32) (lane := ⟨lane.val % 32, by omega⟩) (op := op) (members := members)
    (lanes := fun l : Fin 32 => state ⟨lane.val / 32 * 32 + l.val, by omega⟩) (by omega)
    (fun l => by rw [Nat.add_assoc]; exact shows ⟨lane.val / 32 * 32 + l.val, by omega⟩)
    (by rw [← waits]; exact congrArg state (Fin.ext (by simp only; omega)))
  rw [at_]
  change match verdictAt (decide (op = .elect)) state lane with
    | .wrong => _ | .wait => _ | .go found => _ at known
  cases result : verdictAt (decide (op = .elect)) state lane with
  | wrong => rw [result] at known; exact known
  | wait => rw [result] at known; exact known
  | go found =>
    rw [result] at known
    obtain ⟨joined, ends, threads, waiting⟩ := known
    refine ⟨joined, ends, threads.trans ?_, waiting⟩
    unfold performedWith
    simp only [result, List.map_map]
    exact List.map_congr_left fun other _ => by simp only [Function.comp_apply]; omega

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
/-- A lane whose mask has no integer value is an error in PTX. -/
theorem group_without_mask {seen : ℕ → LaneState 𝕜} {thread : ℕ} {w : Waiting 𝕜} {op : SyncOp} (waits : seen thread = .waiting w)
    (is : syncOp w.instr = some op) (none_ : w.mask = none) : ∃ why, PtxSem.Semantics.group seen thread = .error why := by
  have collective : w.instr.collective? = some false := (sync_collective _).mpr (by rw [is]; rfl)
  unfold PtxSem.Semantics.group
  simp only [waits, collective, none_]
  exact ⟨_, rfl⟩

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
/-- The members take the values of their lanes. -/
theorem joined_values {α : Type} (value : Fin 64 → α) {start : ℕ} {lanes : List (Fin 64)} {joined : Joined 𝕜}
    (threads : joined.map Prod.fst = lanes.map fun other => start + other.val) :
    ∃ held : ℕ × Waiting 𝕜 → α, joined.map held = lanes.map value ∧ ∀ member ∈ joined, ∃ other : Fin 64, member.1 = start + other.val ∧ held member = value other := by
  let at_ (thread : ℕ) : α := if small : thread - start < 64 then value ⟨thread - start, small⟩ else value 0
  have read (other : Fin 64) : at_ (start + other.val) = value other := by
    have near : start + other.val - start = other.val := by omega
    simp only [at_, near, other.isLt, dite_true]
  refine ⟨fun member => at_ member.1, ?_, fun member inside => ?_⟩
  · have mapped := congrArg (List.map at_) threads
    rw [List.map_map, List.map_map] at mapped
    exact mapped.trans (List.map_congr_left fun other _ => read other)
  · obtain ⟨other, -, here⟩ := List.mem_map.mp (threads ▸ List.mem_map_of_mem (f := Prod.fst) inside)
    exact ⟨other, here.symm, by dsimp only; rw [← here, read]⟩

/-- A lane that goes is one of those that PTX performs the collective for. -/
theorem performed_self {elect : Bool} {state : Fin 64 → LaneAt SyncOp} {lane : Fin 64} {op : SyncOp} {members : Word}
    (waits : state lane = .waiting op members) {found : List (Fin 32)} (goes : verdictAt elect state lane = .go found) :
    lane ∈ performedWith elect state lane := by
  obtain ⟨inside, -, sorted⟩ := (verdict_at elect state lane _ _ waits found).mp goes
  unfold performedWith
  simp only [goes]
  refine List.mem_map.mpr ⟨⟨lane.val % 32, by omega⟩, ?_, Fin.ext (by simp only; omega)⟩
  rw [sorted]
  refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
  have here : state ⟨lane.val / 32 * 32 + lane.val % 32, by omega⟩ = .waiting op members := by
    rw [← waits]; exact congrArg state (Fin.ext (by simp only; omega))
  simp only [inside, here, decide_true, Bool.and_self]

/-! Cases of the rule. Lanes 0 and 1 are at the same collective or are elsewhere, and the others are not in the CTA. -/

/-- Lane 0 waits with the mask `own`, and lane 1 does `other`. -/
def twoLanes (own : Word) (other : LaneAt Unit) : Fin 32 → LaneAt Unit
  | 0 => .waiting () own
  | 1 => other
  | _ => .absent

-- Both name both.
example : verdict false (twoLanes 3 (.waiting () 3)) 0 = .go [0, 1] := by decide
-- The member has exited, which `elect.sync` waits for.
example : verdict false (twoLanes 3 .exited) 0 = .go [0] ∧ verdict true (twoLanes 3 .exited) 0 = .wait := by decide
-- The member has not come.
example : verdict false (twoLanes 3 .busy) 0 = .wait := by decide
-- A mask beyond the CTA, one without the lane, and a member with another mask.
example : verdict false (twoLanes 7 (.waiting () 7)) 0 = .wrong := by decide
example : verdict false (twoLanes 2 (.waiting () 2)) 0 = .wrong ∧ verdict false (twoLanes 0 (.waiting () 0)) 0 = .wrong := by decide
example : verdict false (twoLanes 3 (.waiting () 1)) 0 = .wrong := by decide
-- Lane 0 alone has its mask 1, which lane 1 names too.
example : verdict false (twoLanes 1 (.waiting () 1)) 0 = .go [0] ∧ verdict false (twoLanes 1 (.waiting () 1)) 1 = .wrong := by decide

/-! ### `redux.sync` of integers -/

/-- The operation of PTX. -/
def Reduction.ptx : Reduction → PtxSem.Semantics.ReduxOp
  | .add => .add
  | .min => .min
  | .max => .max
  | .and => .and
  | .or => .or
  | .xor => .xor

/-- The PTX register and the word have the same 32 bits. -/
def SameBits (held : Val 𝕜) (word : Word) : Prop := ∃ z : ℤ, held.bits? .w32 = some z ∧ z % 2 ^ 32 = word.toNat

omit [IsStrictOrderedRing 𝕜] [Spec.Transcendental 𝕜] in
theorem same_words : ∀ {lanes : Joined 𝕜} {held : ℕ × Waiting 𝕜 → Val 𝕜} {word : ℕ × Waiting 𝕜 → Word},
    (∀ lane ∈ lanes, SameBits (held lane) (word lane)) →
    ∃ zs : List ℤ, (lanes.map held).mapM (·.bits? .w32) = some zs ∧ zs.map (· % 2 ^ 32) = lanes.map fun lane => ((word lane).toNat : ℤ)
  | [], _, _, _ => ⟨[], rfl, rfl⟩
  | lane :: rest, _, _, same => by
    obtain ⟨z, read, value⟩ := same lane List.mem_cons_self
    obtain ⟨zs, reads, values⟩ := same_words fun other member => same other (List.mem_cons_of_mem _ member)
    exact ⟨z :: zs, by rw [List.map_cons, List.mapM_cons, read, reads]; rfl, by rw [List.map_cons, value, values, List.map_cons]⟩

/-- The operation on the operands as PTX reads them. -/
def combined (op : Reduction) (reads : List ℤ) : Option ℤ :=
  match op with
  | .add => some reads.sum
  | .min => reads.min?
  | .max => reads.max?
  | .and => some (reads.foldl (fun a b => (RegWidth.w32.wrap a &&& RegWidth.w32.wrap b : ℕ)) (2 ^ 32 - 1))
  | .or => some (reads.foldl (fun a b => (RegWidth.w32.wrap a ||| RegWidth.w32.wrap b : ℕ)) 0)
  | .xor => some (reads.foldl (fun a b => (RegWidth.w32.wrap a ^^^ RegWidth.w32.wrap b : ℕ)) 0)

omit [IsStrictOrderedRing 𝕜] in
/-- `redux.sync` of integers for the lanes `first :: rest`, which PTX performs together. Every lane gets the result of `Reduction.result`. -/
theorem redux_integer_step (L : Launch 𝕜) (op : Reduction) (signed abs : Bool) (t : PtxSem.Semantics.ITy)
    (integer : t.basic ≠ .f) (sign : t.basic = .s ↔ signed = true) (width : t.width = .w32) (first : ℕ × Waiting 𝕜) (rest : Joined 𝕜)
    (sh : CTAShared 𝕜) (dst : Waiting 𝕜 → Reg (.bits .w32)) (a mask : Waiting 𝕜 → Operand (.bits .w32)) (word : ℕ × Waiting 𝕜 → Word)
    (is : ∀ lane ∈ first :: rest, lane.2.instr = .redux op.ptx abs t (dst lane.2) (a lane.2) (mask lane.2))
    (same : ∀ lane ∈ first :: rest, SameBits (lane.2.th.eval (a lane.2)) (word lane)) :
    ∃ result, op.result signed ((first :: rest).map fun lane => (word lane).toNat) = some result ∧
      PtxSem.Semantics.performCollective L (first :: rest) sh =
        .ok ((first :: rest).map fun lane => (lane.1, lane.2.th.set (dst lane.2) (.int result)), sh) := by
  obtain ⟨zs, reads, values⟩ := same_words (held := fun lane => lane.2.th.eval (a lane.2)) same
  have signedRead (n : ℕ) : t.read (n : ℤ) = IntType.read ⟨signed, .w32⟩ n := by
    unfold PtxSem.Semantics.ITy.read IntType.read PtxSem.Semantics.toSigned RegWidth.toSigned
    rw [width]
    cases signed with
    | false => rw [ite_eq_right (fun found => Bool.noConfusion (sign.mp found))]; rfl
    | true =>
      rw [ite_eq_left (sign.mpr rfl)]
      simp only [ite_true, PtxSem.Semantics.Width.bits, RegWidth.bits]
      norm_cast
  have operands : zs.map (fun z => t.read (z % 2 ^ 32)) = ((first :: rest).map fun lane => (word lane).toNat).map (IntType.read ⟨signed, .w32⟩) := by
    have mapped := congrArg (List.map t.read) values
    rw [List.map_map, List.map_map] at mapped
    rw [List.map_map]
    exact mapped.trans (List.map_congr_left fun lane _ => signedRead _)
  have positive (z : ℤ) : ((z % 2 ^ 32).toNat : ℤ) = z % 2 ^ 32 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have result_ : op.result signed ((first :: rest).map fun lane => (word lane).toNat) =
      (combined op (zs.map fun z => t.read (z % 2 ^ 32))).map fun z => (z % 2 ^ 32).toNat := by
    rw [operands]; cases op <;> rfl
  have some_ : ∃ z, combined op (zs.map fun z => t.read (z % 2 ^ 32)) = some z := by
    rw [operands]; cases op <;> exact ⟨_, rfl⟩
  obtain ⟨z, found⟩ := some_
  refine ⟨(z % 2 ^ 32).toNat, by rw [result_, found]; rfl, ?_⟩
  unfold PtxSem.Semantics.performCollective
  simp only [List.head?_cons, is first List.mem_cons_self]
  rw [mapM_known (value := fun lane => lane.2.th.eval (a lane.2)) (list := first :: rest) ?operands]
  case operands => intro lane member; rw [is lane member]; rfl
  simp only [bind, Except.bind, integer, ite_false, reads]
  have goes : (match op.ptx with
      | .add => some (zs.map fun z => t.read (z % 2 ^ 32)).sum
      | .min => (zs.map fun z => t.read (z % 2 ^ 32)).min?
      | .max => (zs.map fun z => t.read (z % 2 ^ 32)).max?
      | .and => (zs.map fun z => t.read (z % 2 ^ 32)).foldl (fun a b => (PtxSem.Semantics.bitsOf .w32 a &&& PtxSem.Semantics.bitsOf .w32 b : ℕ)) (2 ^ 32 - 1) |> some
      | .or => (zs.map fun z => t.read (z % 2 ^ 32)).foldl (fun a b => (PtxSem.Semantics.bitsOf .w32 a ||| PtxSem.Semantics.bitsOf .w32 b : ℕ)) 0 |> some
      | .xor => (zs.map fun z => t.read (z % 2 ^ 32)).foldl (fun a b => (PtxSem.Semantics.bitsOf .w32 a ^^^ PtxSem.Semantics.bitsOf .w32 b : ℕ)) 0 |> some :
        Option ℤ) = some z := by rw [← found]; cases op <;> rfl
  cases op <;> simp only [Reduction.ptx] at goes is ⊢ <;> (try simp only [Option.some.injEq] at goes) <;> simp only [goes, pure, Except.pure] <;>
    (rw [mapM_known (value := fun lane => (lane.1, lane.2.th.set (dst lane.2) (.int (z % 2 ^ 32)))) (list := first :: rest) ?writes]
     case writes => intro lane member; rw [is lane member]) <;> simp only [positive]

omit [IsStrictOrderedRing 𝕜] in
/-- PTX has no result where the register of a member has no exact bits. -/
theorem redux_integer_refused (L : Launch 𝕜) (op : PtxSem.Semantics.ReduxOp) (abs : Bool) (t : PtxSem.Semantics.ITy)
    (integer : t.basic ≠ .f) (first : ℕ × Waiting 𝕜) (rest : Joined 𝕜) (sh : CTAShared 𝕜) (dst : Waiting 𝕜 → Reg (.bits .w32))
    (a mask : Waiting 𝕜 → Operand (.bits .w32))
    (is : ∀ lane ∈ first :: rest, lane.2.instr = .redux op abs t (dst lane.2) (a lane.2) (mask lane.2))
    (missing : ∃ lane ∈ first :: rest, (lane.2.th.eval (a lane.2)).bits? .w32 = none) :
    ∃ why, PtxSem.Semantics.performCollective L (first :: rest) sh = .error why := by
  have none_ : ∀ lanes : Joined 𝕜, (∃ lane ∈ lanes, (lane.2.th.eval (a lane.2)).bits? .w32 = none) →
      (lanes.map fun lane => lane.2.th.eval (a lane.2)).mapM (·.bits? .w32) = none := by
    intro lanes
    induction lanes with
    | nil => rintro ⟨_, inside, _⟩; cases inside
    | cons lane rest known =>
      rintro ⟨other, inside, lacks⟩
      rw [List.map_cons, List.mapM_cons]
      rcases List.mem_cons.mp inside with rfl | later
      · rw [lacks]; rfl
      · rw [known ⟨other, later, lacks⟩]; cases (lane.2.th.eval (a lane.2)).bits? .w32 <;> rfl
  unfold PtxSem.Semantics.performCollective
  simp only [List.head?_cons, is first List.mem_cons_self]
  rw [mapM_known (value := fun lane => lane.2.th.eval (a lane.2)) (list := first :: rest) ?operands]
  case operands => intro lane member; rw [is lane member]; rfl
  simp only [bind, Except.bind, integer, ite_false, none_ _ missing]
  exact ⟨_, rfl⟩

omit [IsStrictOrderedRing 𝕜] in
/-- The whole collective. Where the gate lets a lane go, PTX performs it for the same lanes. The word that `ReduxExpected` gives is
what every one of them gets in PTX. -/
theorem redux_integer_agrees (L : Launch 𝕜) (sh : CTAShared 𝕜) (op : Reduction) (signed abs : Bool) (t : PtxSem.Semantics.ITy)
    (integer : t.basic ≠ .f) (sign : t.basic = .s ↔ signed = true) (width : t.width = .w32) {seen : ℕ → LaneState 𝕜}
    {state : Fin 64 → LaneAt SyncOp} {start : ℕ} (whole : start % 32 = 0) (shows : ∀ lane : Fin 64, Seen (seen (start + lane)) (state lane))
    {lane : Fin 64} {members : Word} (waits : state lane = .waiting (.redux op.ptx abs t) members) {found : List (Fin 32)}
    (goes : verdictAt false state lane = .go found) (dst : Waiting 𝕜 → Reg (.bits .w32)) (a mask : Waiting 𝕜 → Operand (.bits .w32))
    (value : Fin 64 → Word)
    (is : ∀ w : Waiting 𝕜, syncOp w.instr = some (.redux op.ptx abs t) → w.instr = .redux op.ptx abs t (dst w) (a w) (mask w))
    (same : ∀ (other : Fin 64) w, seen (start + other) = .waiting w → syncOp w.instr = some (.redux op.ptx abs t) →
      SameBits (w.th.eval (a w)) (value other))
    {out : Word} (gives : op.result signed ((performedWith false state lane).map fun other => (value other).toNat) = some out.toNat) :
    ∃ joined, PtxSem.Semantics.group seen (start + lane) = .ok (some joined) ∧
      joined.map Prod.fst = (performedWith false state lane).map (fun other => start + other.val) ∧
      PtxSem.Semantics.performCollective L joined sh = .ok (joined.map fun member => (member.1, member.2.th.set (dst member.2) (.int out.toNat)), sh) := by
  have known := wave_group whole shows waits
  rw [show decide (SyncOp.redux op.ptx abs t = .elect) = false from rfl, goes] at known
  obtain ⟨joined, ends, threads, waiting⟩ := known
  refine ⟨joined, ends, threads, ?_⟩
  obtain ⟨word, words, held⟩ := joined_values value threads
  cases joined with
  | nil =>
    have self := performed_self waits goes
    rw [List.map_eq_nil_iff.mp threads.symm] at self
    cases self
  | cons first rest =>
    obtain ⟨result, total, performs⟩ := redux_integer_step L op signed abs t integer sign width first rest sh dst a mask word
      (fun member inside => is member.2 (waiting member inside).2)
      (fun member inside => by
        obtain ⟨other, here, equal⟩ := held member inside
        rw [equal]
        exact same other member.2 (here ▸ (waiting member inside).1) (waiting member inside).2)
    have listed := congrArg (List.map BitVec.toNat) words
    rw [List.map_map, List.map_map] at listed
    rw [show ((first :: rest).map fun lane => (word lane).toNat) = _ from listed] at total
    rw [performs, Option.some.inj (total.symm.trans gives)]

/-- The whole collective of `.f32`. `gives` is what `ReduxFloatExpected` gives. Every lane gets that number in PTX. A NaN among the lanes
that act together is an error in PTX, and one in another group is none. -/
theorem redux_float_agrees (L : Launch 𝕜) (sh : CTAShared 𝕜) (least abs : Bool) (t : PtxSem.Semantics.ITy) (float : t.basic = .f)
    {seen : ℕ → LaneState 𝕜} {state : Fin 64 → LaneAt SyncOp} {start : ℕ} (whole : start % 32 = 0)
    (shows : ∀ lane : Fin 64, Seen (seen (start + lane)) (state lane)) {lane : Fin 64} {members : Word} {op : PtxSem.Semantics.ReduxOp}
    (kind : op = if least then .min else .max) (waits : state lane = .waiting (.redux op abs t) members) {found : List (Fin 32)}
    (goes : verdictAt false state lane = .go found) (dst : Waiting 𝕜 → Reg (.bits .w32)) (a mask : Waiting 𝕜 → Operand (.bits .w32))
    (value : Fin 64 → Word)
    (is : ∀ w : Waiting 𝕜, syncOp w.instr = some (.redux op abs t) → w.instr = .redux op abs t (dst w) (a w) (mask w))
    (same : ∀ (other : Fin 64) w, seen (start + other) = .waiting w → syncOp w.instr = some (.redux op abs t) →
      SameElement .f32 false (w.th.eval (a w)) (F32.decode (value other)))
    {out : Word}
    (gives : ∀ values : Fin 64 → Line,
      (∀ other ∈ performedWith false state lane, order (F32.decode (if abs then 0x7fffffff &&& value other else value other)) = some (values other)) →
      order (F32.decode out) =
        if least then ((performedWith false state lane).map values).min? else ((performedWith false state lane).map values).max?) :
    ∃ joined, PtxSem.Semantics.group seen (start + lane) = .ok (some joined) ∧
      joined.map Prod.fst = (performedWith false state lane).map (fun other => start + other.val) ∧
      match reduced least abs ((performedWith false state lane).map fun other => F32.decode (value other)) with
      | some p => order (F32.decode out) = some p ∧
        PtxSem.Semantics.performCollective L joined sh = .ok (joined.map fun member => (member.1, member.2.th.set (dst member.2) (.num .fp32 (cast 𝕜 p))), sh)
      | none => PtxSem.Semantics.performCollective L joined sh = .error badFloat := by
  have known := wave_group whole shows waits
  rw [show decide (SyncOp.redux op abs t = .elect) = false from rfl, goes] at known
  obtain ⟨joined, ends, threads, waiting⟩ := known
  refine ⟨joined, ends, threads, ?_⟩
  obtain ⟨number, numbers, held⟩ := joined_values (fun other => F32.decode (value other)) threads
  cases joined with
  | nil =>
    have self := performed_self waits goes
    rw [List.map_eq_nil_iff.mp threads.symm] at self
    cases self
  | cons first rest =>
    have performs := redux_step L least abs t float first rest sh (fun member => dst member.2) (fun member => a member.2)
      (fun member => mask member.2) number
      (fun member inside => by rw [← kind]; exact is member.2 (waiting member inside).2)
      (fun member inside => by
        obtain ⟨other, here, equal⟩ := held member inside
        rw [equal]
        exact same other member.2 (here ▸ (waiting member inside).1) (waiting member inside).2)
    rw [numbers] at performs
    cases result : reduced least abs ((performedWith false state lane).map fun other => F32.decode (value other)) with
    | none => rw [result] at performs; exact performs
    | some p => rw [result] at performs; exact ⟨redux_result gives result, performs⟩

/-! ### Binary operations -/

/-- The exact result of a PTX operation with two operands. -/
def binaryLine (op : PtxSem.Semantics.FBin) (a b : Line) : Option Line :=
  match op with
  | .add => Line.add a b
  | .sub => Line.sub a b
  | .mul => Line.mul a b
  | .div =>
    match (a : Option (Option ℚ)), (b : Option (Option ℚ)) with
    | some (some x), some (some y) => if y = 0 then none else some (.number (x / y))
    | i, some (some c) => if c = 0 then none else some (Line.infinity ((i matches some none) == decide (0 < c)))
    | some (some _), _ => some (.number 0)
    | _, _ => none
  | .min => some (a ⊓ b)
  | .max => some (a ⊔ b)
  | .minXorAbs =>
    let sign (x : ℚ) : ℚ := if x < 0 then -1 else 1
    match (a : Option (Option ℚ)), (b : Option (Option ℚ)) with
    | some (some x), some (some y) => some (.number (sign x * sign y * min |x| |y|))
    | i, some (some y) | some (some y), i => some (.number ((if i matches some none then 1 else -1) * y))
    | i, j => some (Line.infinity (i == j))

omit [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
theorem cast_binary (op : PtxSem.Semantics.FBin) (a b : Line) :
    PtxSem.Semantics.FP.bin op (cast 𝕜 a) (cast 𝕜 b) = (binaryLine op a b).map (cast 𝕜) := by
  cases op with
  | add => exact cast_add a b
  | sub =>
    rcases a with _ | _ | x <;> rcases b with _ | _ | y
    case some.some.some.some =>
      change some (((x : 𝕜) - (y : 𝕜) : 𝕜) : ExtReal 𝕜) = some (cast 𝕜 (.number (x + -y)))
      rw [cast_number, ← sub_eq_add_neg, Rat.cast_sub]
    all_goals rfl
  | mul => exact cast_mul a b
  | div =>
    rcases a with _ | _ | x <;> rcases b with _ | _ | y
    case some.some.some.some =>
      change (if (y : 𝕜) = 0 then none else some (((x : 𝕜) / (y : 𝕜) : 𝕜) : ExtReal 𝕜)) = (if y = 0 then none else some (Line.number (x / y))).map (cast 𝕜)
      simp only [Rat.cast_eq_zero]
      split_ifs
      · rfl
      · rw [Option.map_some, cast_number, Rat.cast_div]
    case none.some.some => exact cast_infinity y false
    case some.none.some.some => exact cast_infinity y true
    case some.some.none =>
      change some (((0 : 𝕜)) : ExtReal 𝕜) = some (cast 𝕜 (.number 0))
      rw [cast_number, Rat.cast_zero]
    case some.some.some.none =>
      change some (((0 : 𝕜)) : ExtReal 𝕜) = some (cast 𝕜 (.number 0))
      rw [cast_number, Rat.cast_zero]
    all_goals rfl
  | min => exact congrArg some (cast_strictMono.monotone.map_inf a b).symm
  | max => exact congrArg some (cast_strictMono.monotone.map_sup a b).symm
  | minXorAbs =>
    have scaled (positive : Bool) (y : ℚ) :
        (((if positive = true then (1 : 𝕜) else -1) * (y : 𝕜) : 𝕜) : ExtReal 𝕜) = cast 𝕜 (.number ((if positive = true then 1 else -1) * y)) := by
      rw [cast_number]
      cases positive <;> simp
    rcases a with _ | _ | x <;> rcases b with _ | _ | y
    case some.some.some.some =>
      change some _ = some (cast 𝕜 (.number _))
      have sign (x : ℚ) : ((if x < 0 then -1 else 1 : ℚ) : 𝕜) = if (x : 𝕜) < 0 then -1 else 1 := by
        simp only [Rat.cast_lt_zero]
        split_ifs <;> simp
      rw [cast_number, Rat.cast_mul, Rat.cast_mul, Rat.cast_min, Rat.cast_abs, Rat.cast_abs, sign, sign]
    case none.some.some => exact congrArg some (scaled false y)
    case some.none.some.some => exact congrArg some (scaled true y)
    case some.some.none => exact congrArg some (scaled false x)
    case some.some.some.none => exact congrArg some (scaled true x)
    all_goals rfl

/-- `add`, `sub`, `mul`, `div`, `min`, `max` and `min.xorsign.abs`, for every type and modifier of the syntax. -/
theorem bin_step (L : Launch 𝕜) (tid : Nat) (op : PtxSem.Semantics.FBin) (m : FMods) (t : FTy) (dst : Reg (.bits t.width))
    (a b : Operand (.bits t.width)) (th : Thread 𝕜) (sh : CTAShared 𝕜) (x y : Bool → Value)
    (ha : ∀ upper, SameElement t upper (th.eval a) (x upper)) (hb : ∀ upper, SameElement t upper (th.eval b) (y upper)) :
    exec L tid (.fbin op m t dst a b) th sh = exactStep t m dst th sh fun upper =>
      (order (x upper)).bind fun p => (order (y upper)).bind fun q => binaryLine op p q := by
  have lanes : (fun upper => do
      let result ← PtxSem.Semantics.FP.bin op (← PtxSem.Semantics.FP.elem t upper (th.eval a)) (← PtxSem.Semantics.FP.elem t upper (th.eval b))
      pure (if m.sat then PtxSem.Semantics.FP.sat result else result)) =
      fun upper => ((order (x upper)).bind fun p => (order (y upper)).bind fun q => binaryLine op p q).map fun exact =>
        cast 𝕜 (if m.sat then exact.sat else exact) := by
    funext upper
    rw [ha upper, hb upper]
    cases order (x upper) with
    | none => rfl
    | some p =>
      cases order (y upper) with
      | none => rfl
      | some q =>
        change (PtxSem.Semantics.FP.bin op (cast 𝕜 p) (cast 𝕜 q)).bind _ = (binaryLine op p q).map _
        rw [cast_binary]
        cases binaryLine op p q with
        | none => rfl
        | some result => cases sat : m.sat <;> simp [cast_sat]
  exact congrArg (fun lanes => withSome (PtxSem.Semantics.FP.exactLanes t lanes) badFloat fun result =>
    PtxSem.Semantics.Outcome.next (th.set dst result).next sh) lanes

/-- `exactDivision` is the PTX quotient where that exists. The PTX quotient by zero does not. -/
theorem division_place {x y : Value} (hx : Proper x) (hy : Proper y) {p q exact : Line} (first : order x = some p) (second : order y = some q)
    (is : binaryLine .div p q = some exact) : place (F64.exactDivision x y) = some exact := by
  have positive {t : Bool} {n : ℚ} (proper : Proper (.finite t n)) (nonzero : n ≠ 0) :
      F32.signed t n ≠ 0 ∧ decide (0 < F32.signed t n) = !t := by
    have above : 0 < n := lt_of_le_of_ne (proper _ _ rfl) nonzero.symm
    cases t <;> simp [F32.signed, above, above.ne', above.le]
  rcases x with _ | s | ⟨s, m⟩
  · cases first
  · rcases y with _ | t | ⟨t, n⟩
    · cases second
    · cases s <;> cases t <;> cases first <;> cases second <;> cases is
    · obtain rfl := Option.some.inj second
      have infinite : binaryLine .div p (.number (F32.signed t n)) =
          if F32.signed t n = 0 then none else some (Line.infinity ((!s) == decide (0 < F32.signed t n))) := by
        cases s <;> cases first <;> rfl
      change binaryLine .div p (.number (F32.signed t n)) = some exact at is
      rw [infinite] at is
      by_cases zero : n = 0
      · rw [zero] at is
        cases t <;> simp [F32.signed] at is
      · rw [ite_eq_right (positive hy zero).1, (positive hy zero).2] at is
        obtain rfl := Option.some.inj is
        simp only [F64.exactDivision, F32.specialQuotient]
        cases s <;> cases t <;> rfl
  · obtain rfl := Option.some.inj first
    rcases y with _ | t | ⟨t, n⟩
    · cases second
    · have quotient : binaryLine .div (.number (F32.signed s m)) q = some (.number 0) := by cases t <;> cases second <;> rfl
      obtain rfl := Option.some.inj (quotient.symm.trans is)
      cases s <;> cases t <;> simp [F64.exactDivision, F32.specialQuotient, Exact.of, place, F32.signed]
    · obtain rfl := Option.some.inj second
      change (if F32.signed t n = 0 then none else some (Line.number (F32.signed s m / F32.signed t n))) = some exact at is
      by_cases zero : n = 0
      · rw [zero] at is
        cases t <;> simp [F32.signed] at is
      · rw [ite_eq_right (positive hy zero).1] at is
        obtain rfl := Option.some.inj is
        by_cases none_ : m = 0
        · cases s <;> cases t <;> simp [F64.exactDivision, F32.specialQuotient, Exact.of, place, F32.signed, zero, none_]
        · simp only [F64.exactDivision, F32.specialQuotient, zero, none_, ite_false]
          rfl

/-- The result of `OnceRowExpected`, `PackedOnceExpected` and `PairDivideExpected` is the PTX result rounded once. -/
theorem once_word_result {element : Element} (wide : element ≠ .f64) {sat : Bool} {exact : Exact} {word : Word}
    (once : element.Once sat exact word) : element.Result sat (place exact) (element.value word 0) := by
  cases element with
  | f64 => exact absurd rfl wide
  | f16 => exact once_result (.inl rfl) once
  | bf16 => exact once_result (.inr rfl) once
  | f32 =>
    obtain ⟨value, is, holds⟩ := once
    have same : place (Exact.of value) = order value := by
      rcases value with _ | negative | ⟨negative, m⟩
      · rfl
      · cases negative <;> rfl
      · rfl
    have rounds := word_rounded (Exact.of value)
    rw [← (show F32.decode word = _ from holds), same] at rounds
    cases sat with
    | false =>
      obtain rfl : value = exact.value := is
      rwa [exact_order] at rounds
    | true =>
      cases at_ : place exact with
      | none => trivial
      | some ideal =>
        have clamped := is ideal ((exact_order exact).trans at_)
        rw [clamp_line] at clamped
        rw [clamped] at rounds
        exact rounds

/-- The code that `DoubleExtremeExpected` takes holds the PTX result. -/
theorem double_extreme_result (most : Bool) {x y : Double} {p q : Line} (first : order (F64.decode x) = some p)
    (second : order (F64.decode y) = some q) :
    (order (F64.decode (extremeOf most x y))) = binaryLine (if most then .max else .min) p q := by
  unfold extremeOf
  rw [first, second]
  cases most with
  | false =>
    change order (F64.decode (if q < p then y else x)) = some (p ⊓ q)
    split_ifs with less
    · rw [second, inf_eq_right.mpr less.le]
    · rw [first, inf_eq_left.mpr (not_lt.mp less)]
  | true =>
    change order (F64.decode (if p < q then y else x)) = some (p ⊔ q)
    split_ifs with less
    · rw [second, sup_eq_right.mpr less.le]
    · rw [first, sup_eq_left.mpr (not_lt.mp less)]

/-- The same for the halves of `HalfExtremeExpected`. -/
theorem half_extreme_result (most : Bool) (element : Element) {a b : Word} {high : Bool} {p q : Line}
    (first : order (halfValue element a high) = some p) (second : order (halfValue element b high) = some q) :
    order (halfValue element (if takesSecond most element a b high then b else a) high) = binaryLine (if most then .max else .min) p q := by
  unfold takesSecond
  rw [first, second]
  cases most with
  | false =>
    change order (halfValue element (if decide (q < p) = true then b else a) high) = some (p ⊓ q)
    split_ifs with less
    · rw [second, inf_eq_right.mpr (of_decide_eq_true less).le]
    · rw [first, inf_eq_left.mpr (not_lt.mp fun below => less (decide_eq_true below))]
  | true =>
    change order (halfValue element (if decide (p < q) = true then b else a) high) = some (p ⊔ q)
    split_ifs with less
    · rw [second, sup_eq_right.mpr (of_decide_eq_true less).le]
    · rw [first, sup_eq_left.mpr (not_lt.mp fun below => less (decide_eq_true below))]

/-- `min.xorsign.abs`. Both sides give 0 for the magnitude 0. -/
theorem smaller_result {a b value : Value} (ha : Proper a) (hb : Proper b) (holds : SmallerMagnitude a b value)
    {p q : Line} (first : order a = some p) (second : order b = some q) : order value = binaryLine .minXorAbs p q := by
  -- A value with the magnitude `n` of a number and a sign.
  have number (n : ℚ) (sign : Bool) (size : order (magnitudeValue value) = some (Line.number n)) (is : signOf value = sign) :
      order value = some (Line.number (F32.signed sign n)) := by
    rcases value with _ | t | ⟨t, w⟩
    · cases size
    · cases size
    · obtain rfl : w = n := WithTop.coe_injective (WithBot.coe_injective (Option.some.inj size))
      obtain rfl : t = sign := is
      rfl
  rcases a with _ | s | ⟨s, m⟩
  · cases first
  · rcases b with _ | t | ⟨t, n⟩
    · cases second
    · obtain ⟨size, sign⟩ := holds ⊤ ⊤ rfl rfl
      rcases value with _ | u | ⟨u, w⟩
      · cases size
      · obtain rfl : u = (s ^^ t) := sign
        cases s <;> cases t <;> cases first <;> cases second <;> rfl
      · cases size
    · obtain ⟨size, sign⟩ := holds ⊤ (Line.number n) rfl rfl
      obtain rfl := Option.some.inj second
      refine (number n _ (size.trans (congrArg some (top_inf_eq _))) sign).trans ?_
      have infinite : binaryLine .minXorAbs p (Line.number (F32.signed t n)) = some (Line.number ((if s then -1 else 1) * F32.signed t n)) := by
        cases s <;> cases first <;> rfl
      change _ = binaryLine .minXorAbs p (Line.number (F32.signed t n))
      rw [infinite]
      cases s <;> cases t <;> simp [signOf, F32.signed]
  · rcases b with _ | t | ⟨t, n⟩
    · cases second
    · obtain ⟨size, sign⟩ := holds (Line.number m) ⊤ rfl rfl
      obtain rfl := Option.some.inj first
      refine (number m _ (size.trans (congrArg some (inf_top_eq _))) sign).trans ?_
      have infinite : binaryLine .minXorAbs (Line.number (F32.signed s m)) q = some (Line.number ((if t then -1 else 1) * F32.signed s m)) := by
        cases t <;> cases second <;> rfl
      change _ = binaryLine .minXorAbs (Line.number (F32.signed s m)) q
      rw [infinite]
      cases s <;> cases t <;> simp [signOf, F32.signed]
    · obtain ⟨size, sign⟩ := holds (Line.number m) (Line.number n) rfl rfl
      obtain rfl := Option.some.inj first
      obtain rfl := Option.some.inj second
      have mLeast : 0 ≤ m := ha _ _ rfl
      have nLeast : 0 ≤ n := hb _ _ rfl
      have least : (Line.number m ⊓ Line.number n) = Line.number (min m n) := by
        rcases le_total m n with le | le
        · rw [min_eq_left le, inf_eq_left]
          exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr le)
        · rw [min_eq_right le, inf_eq_right]
          exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr le)
      refine (number (min m n) _ (size.trans (congrArg some least)) sign).trans ?_
      have magnitude (u : Bool) {w : ℚ} (above : 0 ≤ w) : |F32.signed u w| = w := by cases u <;> simp [F32.signed, abs_of_nonneg above]
      change _ = some (Line.number ((if F32.signed s m < 0 then -1 else 1) * (if F32.signed t n < 0 then -1 else 1) *
        min |F32.signed s m| |F32.signed t n|))
      rw [magnitude s mLeast, magnitude t nLeast]
      refine congrArg (fun x => some (Line.number x)) ?_
      -- The sign of a zero does not count, and a zero makes the smaller magnitude zero.
      rcases mLeast.eq_or_lt with rfl | mPositive
      · cases s <;> cases t <;> simp [signOf, F32.signed, nLeast]
      · rcases nLeast.eq_or_lt with rfl | nPositive
        · cases s <;> cases t <;> simp [signOf, F32.signed, mLeast]
        · cases s <;> cases t <;> simp [signOf, F32.signed, mPositive, nPositive, mPositive.not_gt, nPositive.not_gt]

end AMDGPU.Lowering.Rows

#print axioms AMDGPU.Lowering.Rows.operand_bits
#print axioms AMDGPU.Lowering.Rows.result_held
#print axioms AMDGPU.Lowering.Rows.fma_step
#print axioms AMDGPU.Lowering.Rows.step_refused
#print axioms AMDGPU.Lowering.Rows.bin_step
#print axioms AMDGPU.Lowering.Rows.division_place
#print axioms AMDGPU.Lowering.Rows.once_word_result
#print axioms AMDGPU.Lowering.Rows.double_extreme_result
#print axioms AMDGPU.Lowering.Rows.half_extreme_result
#print axioms AMDGPU.Lowering.Rows.smaller_result
#print axioms AMDGPU.Lowering.Rows.mixed_step
#print axioms AMDGPU.Lowering.Rows.max3_step
#print axioms AMDGPU.Lowering.Rows.ideal_word_expected
#print axioms AMDGPU.Lowering.Rows.ideal_mixed_expected
#print axioms AMDGPU.Lowering.Rows.ideal_double_expected
#print axioms AMDGPU.Lowering.Rows.ideal_pair_expected
#print axioms AMDGPU.Lowering.Rows.ideal_short_expected
#print axioms AMDGPU.Lowering.Rows.ideal_packed_expected
#print axioms AMDGPU.Lowering.Rows.rounded_held_expected
#print axioms AMDGPU.Lowering.Rows.setp_step
#print axioms AMDGPU.Lowering.Rows.setp_registers
#print axioms AMDGPU.Lowering.Rows.setp_bits
#print axioms AMDGPU.Lowering.Rows.convert_float_step
#print axioms AMDGPU.Lowering.Rows.convert_float_result
#print axioms AMDGPU.Lowering.Rows.convert_integer_step
#print axioms AMDGPU.Lowering.Rows.convert_integer_result
#print axioms AMDGPU.Lowering.Rows.from_integer_step
#print axioms AMDGPU.Lowering.Rows.from_integer_result
#print axioms AMDGPU.Lowering.Rows.integer_step
#print axioms AMDGPU.Lowering.Rows.narrow_operand
#print axioms AMDGPU.Lowering.Rows.pack_step
#print axioms AMDGPU.Lowering.Rows.pack_half_result
#print axioms AMDGPU.Lowering.Rows.pack_bf16_result
#print axioms AMDGPU.Lowering.Rows.unpack_step
#print axioms AMDGPU.Lowering.Rows.byte_bits
#print axioms AMDGPU.Lowering.Rows.saturate_step
#print axioms AMDGPU.Lowering.Rows.saturate_result
#print axioms AMDGPU.Lowering.Rows.redux_step
#print axioms AMDGPU.Lowering.Rows.redux_result
#print axioms AMDGPU.Lowering.Rows.convert_word_result
#print axioms AMDGPU.Lowering.Rows.from_number_result
#print axioms AMDGPU.Lowering.Rows.modified_order
#print axioms AMDGPU.Lowering.Rows.nan_bits
#print axioms AMDGPU.Lowering.Rows.integer_sat
#print axioms AMDGPU.Lowering.Rows.redux_refused
#print axioms AMDGPU.Lowering.Rows.redux_magnitude
#print axioms AMDGPU.Lowering.Rows.group_verdict
#print axioms AMDGPU.Lowering.Rows.wave_group
#print axioms AMDGPU.Lowering.Rows.group_without_mask
#print axioms AMDGPU.Lowering.Rows.redux_integer_step
#print axioms AMDGPU.Lowering.Rows.redux_integer_refused
#print axioms AMDGPU.Lowering.Rows.redux_integer_agrees
#print axioms AMDGPU.Lowering.Rows.redux_float_agrees
#print axioms AMDGPU.Lowering.Rows.convert_cell_step
#print axioms AMDGPU.Lowering.Rows.convert_cell_bits
#print axioms AMDGPU.Lowering.Rows.convert_keeps_number
#print axioms AMDGPU.Lowering.Rows.convert_keeps_low
#print axioms AMDGPU.Lowering.Rows.cell_extends
#print axioms AMDGPU.Lowering.Rows.cell_cuts
#print axioms AMDGPU.Lowering.Rows.convert_refused
