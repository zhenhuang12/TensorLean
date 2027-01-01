import AMDGPU.Lowering.Contract.Binding
import AMDGPU.Lowering.Contract.Launch
import AMDGPU.Lowering.Contract.LowerSpec
import AMDGPU.Lowering.LoweredSimp
import AMDGPU.Semantics.FloatCode
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

namespace AMDGPU.Lowering.Contract

open Spec Spec.Numerics Layout

/-! ### Stored values -/

theorem numberValue_eq (value : Value) : numberValue value = registerValue value := by
  cases value <;> rfl

theorem every_code_expected : EveryCodeExpected := by
  intro format code
  rw [floatValue, numberValue_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem binary32_expected : Binary32Expected := by
  intro word
  exact (every_code_expected .fp32 word).trans
    (congrArg registerValue (FloatCode.register_formats_expected.1 word))

/-- The value of a code by its fields. -/
theorem floatValue_fields (format : FloatFormat) (code : ℕ) :
    floatValue format code =
      (let mantissa := code % 2 ^ format.mbits
      let exponent := code / 2 ^ format.mbits % 2 ^ format.ebits
      let negative := code / 2 ^ (format.mbits + format.ebits) % 2 = 1
      let top := exponent = 2 ^ format.ebits - 1
      let magnitude : ℚ :=
        if exponent = 0 then mantissa * (2 : ℚ) ^ (1 - (format.bias : ℤ) - format.mbits)
        else (2 ^ format.mbits + mantissa) * (2 : ℚ) ^ ((exponent : ℤ) - format.bias - format.mbits)
      let finite := some (ExtReal.ofReal (if negative then -magnitude else magnitude))
      match format.nonFinite with
      | .ieee =>
        if top then if mantissa = 0 then some (if negative then ⊥ else ⊤) else none else finite
      | .fn => if top ∧ mantissa = 2 ^ format.mbits - 1 then none else finite
      | .fnuz => if negative ∧ exponent = 0 ∧ mantissa = 0 then none else finite
      | .none => finite) := by
  obtain ⟨e, m, bias, nonFinite⟩ := format
  have width : FloatCode.width ⟨e, m, bias, nonFinite⟩ = m + e + 1 := by
    simp only [FloatCode.width]; omega
  have low : code % 2 ^ (m + e + 1) % 2 ^ m = code % 2 ^ m :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))
  have middle : code % 2 ^ (m + e + 1) / 2 ^ m % 2 ^ e = code / 2 ^ m % 2 ^ e := by
    rw [show m + e + 1 = m + (e + 1) by omega, pow_add, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
  have high : code % 2 ^ (m + e + 1) / 2 ^ (m + e) = code / 2 ^ (m + e) % 2 := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  simp only [floatValue, FloatCode.decode, BitVec.toNat_ofNat, width, low, middle, high,
    FloatCode.valueOf, FloatCode.magnitudeOf, FloatFormat.emin, decide_eq_true_eq]
  cases nonFinite <;> simp only [] <;> split_ifs <;>
    simp_all [numberValue, add_comm]

theorem narrow_formats_expected : NarrowFormatsExpected := by
  simp only [NarrowFormatsExpected, floatValue_fields, FloatFormat.bf16, FloatFormat.fp16,
    FloatFormat.e4m3fn, FloatFormat.e4m3fnuz, FloatFormat.e5m2, e5m2fnuz]
  norm_num

theorem maxFinite_eq (format : FloatFormat) : (format.maxFinite : ℚ) =
    (2 ^ (format.mbits + 1) - if format.nonFinite = .fn then 2 else 1) *
      (2 : ℚ) ^ (format.emax - format.mbits) := by
  rw [FloatFormat.maxFinite, zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast]
  field_simp
  ring

/-- `m * 2 ^ a` is monotone in `m` and in `a`. -/
theorem scaled_le {m n : ℚ} {a b : ℤ} (nonneg : 0 ≤ n) (le : m ≤ n) (exponent : a ≤ b) :
    m * (2 : ℚ) ^ a ≤ n * (2 : ℚ) ^ b :=
  mul_le_mul le (zpow_le_zpow_right₀ one_le_two exponent) (by positivity) nonneg

theorem load_in_range : LoadInRange := by
  intro format code x ebits mbits value
  obtain ⟨e, m, bias, nonFinite⟩ := format
  simp only at ebits mbits
  have eTwo : 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) ebits (n := 2)
  have mOne : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  set mantissa := code % 2 ^ m with mantissaDef
  set exponent := code / 2 ^ m % 2 ^ e with exponentDef
  have mantissaLt : mantissa < 2 ^ m := Nat.mod_lt _ (by positivity)
  have exponentLt : exponent < 2 ^ e := Nat.mod_lt _ (by positivity)
  set magnitude : ℚ := if exponent = 0 then mantissa * (2 : ℚ) ^ (1 - (bias : ℤ) - m)
    else (2 ^ m + mantissa) * (2 : ℚ) ^ ((exponent : ℤ) - bias - m) with magnitudeDef
  have nonneg : 0 ≤ magnitude := by rw [magnitudeDef]; split <;> positivity
  have size : |x| = magnitude ∧ (nonFinite = .ieee → exponent ≠ 2 ^ e - 1) ∧
      (nonFinite = .fn → ¬(exponent = 2 ^ e - 1 ∧ mantissa = 2 ^ m - 1)) := by
    have finite : ∀ negative : Prop, [Decidable negative] →
        (some (ExtReal.ofReal (if negative then -magnitude else magnitude)) :
          Option (ExtReal ℚ)) = some (.ofReal x) → |x| = magnitude := by
      intro negative _ same
      have := ExtReal.ofReal_injective (Option.some.inj same)
      rw [← this]
      split <;> simp [abs_of_nonneg nonneg]
    simp only [floatValue_fields, ← mantissaDef, ← exponentDef, ← magnitudeDef] at value
    cases nonFinite <;> simp only at value
    · by_cases top : exponent = 2 ^ e - 1
      · rw [ite_eq_left top] at value
        split_ifs at value <;> simp [ExtReal.ofReal] at value
      · rw [ite_eq_right top] at value
        exact ⟨finite _ value, fun _ => top, by simp⟩
    · by_cases top : exponent = 2 ^ e - 1 ∧ mantissa = 2 ^ m - 1
      · simp [top] at value
      · rw [ite_eq_right top] at value
        exact ⟨finite _ value, by simp, fun _ => top⟩
    · split at value
      · simp at value
      · exact ⟨finite _ value, by simp, by simp⟩
    · exact ⟨finite _ value, by simp, by simp⟩
  obtain ⟨size, ieee, fn⟩ := size
  rw [maxFinite_eq, size]
  have mantissaLe : (mantissa : ℚ) + 1 ≤ 2 ^ m := by exact_mod_cast mantissaLt
  have mOneRat : (1 : ℚ) ≤ 2 ^ m := by exact_mod_cast mOne
  by_cases subnormal : exponent = 0
  · rw [magnitudeDef, ite_eq_left subnormal]
    by_cases zero : mantissa = 0
    · left
      rw [← abs_eq_zero, size, magnitudeDef, ite_eq_left subnormal, zero]
      simp
    · right
      have one : (1 : ℚ) ≤ mantissa := by exact_mod_cast Nat.pos_of_ne_zero zero
      constructor
      · simpa [FloatFormat.emin] using
          scaled_le (by positivity) one (le_refl (1 - (bias : ℤ) - m))
      · rw [show (mantissa : ℚ) * (2 : ℚ) ^ (1 - (bias : ℤ) - m) =
          (2 * mantissa) * (2 : ℚ) ^ (-(bias : ℤ) - m) by
            rw [show 1 - (bias : ℤ) - m = 1 + (-(bias : ℤ) - m) by ring, zpow_add₀ two_ne_zero]
            ring]
        have top : (2 : ℤ) ≤ 2 ^ e := by exact_mod_cast eTwo
        apply scaled_le
        · rw [pow_succ]; split <;> linarith
        · rw [pow_succ]; split <;> linarith
        · unfold FloatFormat.emax
          cases nonFinite <;> simp only <;> omega
  · right
    rw [magnitudeDef, ite_eq_right subnormal]
    have positive : (1 : ℤ) ≤ exponent := by omega
    have exponentTop : (exponent : ℤ) + 1 ≤ 2 ^ e := by exact_mod_cast exponentLt
    constructor
    · have := scaled_le (m := 1) (n := 2 ^ m + mantissa) (a := 1 - (bias : ℤ) - m)
        (b := (exponent : ℤ) - bias - m) (by positivity)
        (by linarith [(Nat.cast_nonneg mantissa : (0 : ℚ) ≤ mantissa)]) (by omega)
      simpa [FloatFormat.emin] using this
    · by_cases isFn : nonFinite = .fn
      · subst isFn
        have two : (2 : ℚ) ≤ 2 ^ m := by
          exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega) (mbits rfl)
        simp only [ite_true, FloatFormat.emax]
        by_cases top : exponent = 2 ^ e - 1
        · have small : mantissa + 2 ≤ 2 ^ m := by have := fn rfl; omega
          have small : (mantissa : ℚ) + 2 ≤ 2 ^ m := by exact_mod_cast small
          apply scaled_le <;> first | (rw [pow_succ]; linarith) | omega
        · have below : (exponent : ℤ) + 2 ≤ 2 ^ e := by
            have : exponent + 2 ≤ 2 ^ e := by omega
            exact_mod_cast this
          rw [show (2 : ℚ) ^ ((2 : ℤ) ^ e - 1 - bias - m) = 2 * 2 ^ ((2 : ℤ) ^ e - 2 - bias - m) by
            rw [show (2 : ℤ) ^ e - 1 - bias - m = 1 + (2 ^ e - 2 - bias - m) by ring,
              zpow_add₀ two_ne_zero, zpow_one], ← mul_assoc]
          apply scaled_le <;> first | (rw [pow_succ]; linarith) | omega
      · rw [ite_eq_right isFn]
        apply scaled_le
        · rw [pow_succ]; linarith
        · rw [pow_succ]; linarith
        · unfold FloatFormat.emax
          cases nonFinite <;> simp only <;> first
            | omega
            | (have below : exponent + 2 ≤ 2 ^ e := by have := ieee rfl; omega
               have below : (exponent : ℤ) + 2 ≤ 2 ^ e := by exact_mod_cast below
               omega)

/-! ### Loads -/

theorem loadInt_word (memory : Memory) (address : ℕ) :
    loadInt memory address .w32 true = (memory.read address).toInt := by
  have code : loadNat memory address Width.w32.bytes = (memory.read address).toNat :=
    loadNat_word memory address
  have bound := (memory.read address).isLt
  simp only [loadInt]
  rw [code]
  simp only [BitVec.toInt_eq_toNat_cond, Width.bits, Width.bytes, true_and]
  generalize (memory.read address).toNat = value at bound
  norm_num
  split_ifs <;> first | rfl | omega

theorem loadNat_half (memory : Memory) (address : ℕ) :
    loadNat memory address 2 = (memory (address + 1) ++ memory address).toNat := by
  have low := (memory address).isLt
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq]
  simp only [loadNat, List.range, List.range.loop, List.foldr, Nat.add_zero, Nat.mul_zero]
  omega

theorem deref_expected : DerefExpected := by
  intro 𝕜 μ _ memory address type k
  exact ⟨by simp [deref, read], fun negative => by simp [deref, read, negative], rfl, rfl⟩

theorem exact_memory_expected : ExactMemoryExpected := by
  intro memory address
  refine ⟨fun stored x written => ?_, fun type read => ?_⟩
  · simp only [MemRead.load, written]
    exact ⟨ite_eq_left trivial, fun format other => ite_eq_right (Ne.symm other)⟩
  · cases type with
    | float format =>
      have unwritten := read.resolve_right fun other => other format rfl
      rw [MemRead.load, instMemReadExactMemoryOfRatCast]
      simp only [unwritten]
    | _ => rfl

/-! ### Expressions -/

theorem integer_expr_expected : IntegerExprExpected := by
  intro 𝕜 μ _ _ _ value L memory e
  induction e with
  | get => exact fun h => h.elim
  | as => exact fun h => h.elim
  | var | lit => intro; rfl
  | ite c a b hc ha hb =>
    intro ⟨dc, da, db⟩
    simp only [eval, hc dc, ha da, hb db, Shared.intValue]
    split_ifs <;> simp_all [SrcValue.toInt]
  | not a ha =>
    intro da
    simp [eval, ha da, Shared.intValue, SrcValue.toInt]
  | div a b ha hb =>
    intro ⟨da, db, nonzero⟩
    simp [eval, ha da, hb db, Shared.intValue, SrcValue.toInt, intOp, nonzero]
  | mod a b ha hb =>
    intro ⟨da, db, nonzero⟩
    simp [eval, ha da, hb db, Shared.intValue, SrcValue.toInt, intOp, nonzero]
  | pow a b ha hb =>
    intro ⟨da, db, nonneg⟩
    simp [eval, ha da, hb db, Shared.intValue, SrcValue.toInt, nonneg]
  | _ a b ha hb =>
    intro ⟨da, db⟩
    simp only [eval, ha da, hb db, Shared.intValue]
    simp [SrcValue.toInt, SrcValue.add, SrcValue.sub, SrcValue.mul, intOp, compareOp]
    try (split_ifs <;> simp_all [Bool.toInt])

theorem src_var_expected : SrcVarExpected := by
  intro 𝕜 _ binding L name z q text
  refine ⟨fun _ _ h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [srcVar, h] <;> rfl

theorem moved_eq {𝕜 : Type} (a k : ℤ) (target : SrcType) :
    (target.width?.map fun width => (SrcValue.pointer (a + k * width.bytes) target : SrcValue 𝕜)) =
      movedPointer a k target := by
  rw [movedPointer, ← width_expected.1 target]
  cases target.width? <;> simp [mul_comm]

theorem moved_back {𝕜 : Type} (a k : ℤ) (target : SrcType) :
    (target.width?.map fun width => (SrcValue.pointer (a - k * width.bytes) target : SrcValue 𝕜)) =
      movedPointer a (-k) target := by
  rw [← moved_eq]
  simp [sub_eq_add_neg]

theorem pointer_arithmetic_expected : PointerArithmeticExpected := by
  refine ⟨fun u v => ?_, fun u v => ?_, fun binding L memory a b => ⟨rfl, rfl⟩⟩ <;>
    cases u <;> cases v <;> first | rfl | exact moved_eq _ _ _ | exact moved_back _ _ _

theorem toInt_eq {𝕜 : Type} (value : Option (SrcValue 𝕜)) : value.bind SrcValue.toInt = wholeValue value := by
  rcases value with _ | (_ | _ | _ | _) <;> rfl

theorem toReal_eq {𝕜 : Type} [IntCast 𝕜] (value : Option (SrcValue 𝕜)) : value.bind SrcValue.toReal? = realValue value := by
  rcases value with _ | (_ | (_ | _ | _) | _ | _) <;> rfl

theorem intOp_eq {𝕜 : Type} (op : ℤ → ℤ → ℤ) (a b : Option (SrcValue 𝕜)) :
    intOp op a b = onIntegers (fun x y => some (.int (op x y))) a b := by
  rcases a with _ | (_ | _ | _ | _) <;> rcases b with _ | (_ | _ | _ | _) <;> rfl

theorem compareOp_eq {𝕜 : Type} [IntCast 𝕜] (ints : ℤ → ℤ → Bool) (reals : 𝕜 → 𝕜 → Bool) (a b : Option (SrcValue 𝕜)) :
    compareOp ints reals a b = onNumbers ints reals a b := by
  have number (holds : Bool) : holds.toInt = if holds then 1 else 0 := by cases holds <;> rfl
  rcases a with _ | (_ | (_ | _ | _) | _ | _) <;> rcases b with _ | (_ | (_ | _ | _) | _ | _) <;>
    first | rfl | exact congrArg (fun k => some (SrcValue.int k)) (number _)

theorem operators_expected : OperatorsExpected := by
  intro 𝕜 μ _ _ _ binding L memory a b value truth
  have bound {α : Type} (v : Option (SrcValue 𝕜)) (next : ℤ → Option α) :
      (v.bind fun v => v.toInt.bind next) = (wholeValue v).bind next := by
    rw [← toInt_eq, Option.bind_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [value, eval, intOp_eq, truth, decide_eq_true_eq]
  · simp only [value, eval, intOp_eq, truth, decide_eq_true_eq]
  · exact compareOp_eq _ _ _ _
  · exact compareOp_eq _ _ _ _
  · simp only [value, eval, intOp_eq, toInt_eq, onIntegers]
    cases wholeValue (eval (𝕜 := 𝕜) binding L memory a) <;> cases wholeValue (eval (𝕜 := 𝕜) binding L memory b) <;>
      simp
  · simp only [value, eval, intOp_eq, toInt_eq, onIntegers]
    cases wholeValue (eval (𝕜 := 𝕜) binding L memory a) <;> cases wholeValue (eval (𝕜 := 𝕜) binding L memory b) <;>
      simp
  · simp only [value, eval, Option.bind_eq_bind, bound, onIntegers]
    cases wholeValue (eval (𝕜 := 𝕜) binding L memory a) <;> cases wholeValue (eval (𝕜 := 𝕜) binding L memory b) <;>
      simp [Option.pure_def]
  · simp only [value, eval, Option.bind_eq_bind, bound, truth, decide_eq_true_eq, Option.pure_def]
  · simp only [value, eval, Option.bind_eq_bind, bound, truth, decide_eq_true_eq, Option.pure_def]
    rfl
  · simp only [value, eval, Option.bind_eq_bind, bound, truth, decide_eq_true_eq, Option.pure_def]
    rfl
  · simp only [value, eval, Option.bind_eq_bind]
    rcases eval (𝕜 := 𝕜) binding L memory a with _ | (_ | (_ | _ | _) | _ | _) <;>
      rcases eval (𝕜 := 𝕜) binding L memory b with _ | (_ | (_ | _ | _) | _ | _) <;> rfl

theorem cast_expected : CastExpected := by
  intro 𝕜 μ _ _ _ binding L memory p value retyped
  have read (type : ElemType) : value (.as type p) = match value p with
      | some (.pointer address _) => (elemType type).map (.pointer address)
      | _ => none := by
    simp only [value, eval]
    rcases eval (𝕜 := 𝕜) binding L memory p with _ | (_ | _ | _ | _) <;> try rfl
    cases elemType type <;> rfl
  refine ⟨fun format => read _, fun signed => ⟨read _, read _, read _, read _⟩,
    fun bits signed other => ?_⟩
  have untyped : elemType (.int bits signed) = none := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    unfold elemType
    split <;> simp_all
  rw [read, untyped]
  split <;> rfl

theorem evaluation_order_expected : EvaluationOrderExpected := by
  intro 𝕜 μ _ _ _ binding L memory e missing name value absent
  simp only [value] at absent ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => ?_, fun h => ?_, ?_, ?_⟩ <;>
    simp [eval, srcVar, SrcValue.toInt, *]

theorem real_expr_expected : RealExprExpected := by
  intro 𝕜 μ _ _ _ binding L memory x y k hx hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [eval, srcVar, hx, hy, SrcValue.mul, SrcValue.toReal?, ExtReal.toReal?, ExtReal.ofReal]
  · simp [eval, srcVar, hy, SrcValue.mul, SrcValue.toReal?, ExtReal.toReal?, ExtReal.ofReal]
  · simp [eval, srcVar, hx, hy, compareOp, intOp, SrcValue.toInt, SrcValue.toReal?,
      ExtReal.toReal?, ExtReal.ofReal, Bool.toInt]
  · simp [eval, srcVar, hy, compareOp, intOp, SrcValue.toInt, SrcValue.toReal?,
      ExtReal.toReal?, ExtReal.ofReal, Bool.toInt]
  · have negative : ¬(0 : ℤ) ≤ -((k : ℤ) + 1) := by omega
    simp only [eval, Option.bind_eq_bind, Option.bind_some, SrcValue.toInt, ite_eq_right negative]
    rw [zpow_neg]
    norm_cast

theorem element_expr_expected : ElementExprExpected := by
  intro 𝕜 μ _ _ _ binding L memory a k var value pointer
  have name : (Expr.get (.var "p") (.lit 2)).toString = "p[2]" := by decide
  simp only [value] at pointer ⊢
  have argument : srcVar (𝕜 := 𝕜) binding L "p" = some (.pointer a (.int .w32 true)) := by
    simpa only [eval] using pointer
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_, ?_, ?_⟩
  · have unbound : eval (𝕜 := 𝕜) binding L memory (.get (.var "p") (.lit 2)) =
        deref memory (some (.pointer (a + 2 * 4) (.int .w32 true))) := by
      rw [eval, name, h]
      simp only [pointer]
      simp [eval, SrcValue.add, SrcType.width?, Width.bytes]
    rw [unbound]
    exact ((deref_expected memory (a + 8) (.int .w32 true) 0).1)
  · rw [eval, name, h]; rfl
  · simp [eval, argument, elemType]
  · simp [eval, argument, elemType]
  · simp [eval, argument, elemType]
  · simp [eval]

theorem loadNat_congr {one two : Memory} {address count : ℕ}
    (same : ∀ k < count, one (address + k) = two (address + k)) :
    loadNat one address count = loadNat two address count := by
  unfold loadNat
  apply List.foldr_ext
  intro k mem _
  rw [same k (List.mem_range.mp mem)]

/-- A sum that is a pointer points to elements with a size. -/
theorem add_sized {𝕜 : Type} {u v : SrcValue 𝕜} {address : ℤ} {target : SrcType}
    (sum : u.add v = some (.pointer address target)) : ∃ width, target.width? = some width := by
  cases u <;> cases v <;> simp only [SrcValue.add, reduceCtorEq, Option.some.injEq,
    Option.map_eq_some_iff, SrcValue.pointer.injEq] at sum
  all_goals
    obtain ⟨width, sized, -, rfl⟩ := sum
    exact ⟨width, sized⟩

theorem eval_congr {𝕜 μ : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] (binding : Binding)
    (L : Dispatch) (one two : μ) (e : Expr) :
    (∀ cell ∈ cellsRead (𝕜 := 𝕜) binding L one e, 0 ≤ cell.1 →
      ∀ type : SrcType, type.width? = some cell.2 →
        (MemRead.load one cell.1.toNat type : Option (SrcValue 𝕜)) =
          MemRead.load two cell.1.toNat type) →
    eval (𝕜 := 𝕜) binding L one e = eval binding L two e := by
  induction e with
  | var | lit => intro; rfl
  | get a i ha hi =>
    intro same
    simp only [cellsRead] at same
    simp only [eval]
    split
    · rfl
    · rename_i unbound
      rw [ite_eq_right unbound] at same
      simp only [List.forall_mem_append] at same
      obtain ⟨⟨inA, inI⟩, cell⟩ := same
      rw [← ha inA, ← hi inI]
      cases first : eval (𝕜 := 𝕜) binding L one a with
      | none => rfl
      | some u =>
        cases second : eval (𝕜 := 𝕜) binding L one i with
        | none => rfl
        | some v =>
          simp only [first, second, Option.bind_eq_bind, Option.bind_some] at cell ⊢
          cases place : u.add v with
          | none => rfl
          | some moved =>
            cases moved with
            | pointer address target =>
              obtain ⟨width, sized⟩ := add_sized place
              simp only [deref, read]
              split
              · rfl
              · rw [place] at cell
                exact cell (address, width) (by simp [sized]) (not_lt.mp ‹_›) target sized
            | _ => rfl
  | as t p hp => intro same; simp only [eval]; rw [hp same]
  | not p hp => intro same; simp only [eval]; rw [hp same]
  | ite c a b hc ha hb =>
    intro same
    simp only [cellsRead, List.forall_mem_append] at same
    simp only [eval]
    rw [← hc same.1]
    have rest := same.2
    match value : eval (𝕜 := 𝕜) binding L one c with
    | none => rw [value] at rest; exact hb rest
    | some (.str name) =>
      rw [value] at rest
      simp only at rest ⊢
      split <;> simp_all
    | some (.int z) => 
      rw [value] at rest
      simp only [SrcValue.toInt] at rest ⊢
      by_cases zero : z = 0 <;> simp_all
    | some (.pointer z t) => 
      rw [value] at rest
      simp only [SrcValue.toInt] at rest ⊢
      by_cases zero : z = 0 <;> simp_all
    | some (.real x) => rfl
  | and a b ha hb =>
    intro same
    simp only [cellsRead, List.forall_mem_append] at same
    simp only [eval]
    rw [← ha same.1]
    have rest := same.2
    cases value : eval (𝕜 := 𝕜) binding L one a with
    | none => rfl
    | some v =>
      cases number : v.toInt with
      | none => simp [number]
      | some z =>
        simp only [value, Option.bind_some, number] at rest
        by_cases zero : z = 0
        · simp only [zero, ite_true] at rest
          simp only [Option.bind_eq_bind, Option.bind_some, number, zero, ne_eq,
            ite_true]
        · simp only [zero, ite_false] at rest
          simp only [Option.bind_eq_bind, Option.bind_some, number, zero, ne_eq,
            ite_false, hb rest]
  | or a b ha hb =>
    intro same
    simp only [cellsRead, List.forall_mem_append] at same
    simp only [eval]
    rw [← ha same.1]
    have rest := same.2
    cases value : eval (𝕜 := 𝕜) binding L one a with
    | none => rfl
    | some v =>
      cases number : v.toInt with
      | none => simp [number]
      | some z =>
        simp only [value, Option.bind_some, number] at rest
        by_cases zero : z = 0
        · simp only [zero, ne_eq, not_true_eq_false, ite_false] at rest
          simp only [Option.bind_eq_bind, Option.bind_some, number, zero, ne_eq, not_true_eq_false,
            ite_false, hb rest]
        · simp only [zero, ne_eq, not_false_eq_true, ite_true] at rest
          simp only [Option.bind_eq_bind, Option.bind_some, number, zero, ne_eq, not_false_eq_true,
            ite_true]
  | _ a b ha hb =>
    intro same
    simp only [cellsRead, List.forall_mem_append] at same
    simp only [eval]
    rw [ha same.1, hb same.2]

theorem cells_read_complete : CellsReadComplete := by
  refine ⟨eval_congr, fun binding L one two e same => eval_congr binding L one two e ?_⟩
  intro cell listed inside type sized
  simp only [MemRead.load, sized, Option.bind_some]
  rw [loadNat_congr (same cell listed inside)]

/-- A read of an operand that is evaluated always, of two. -/
theorem reads_strict {𝕜 μ : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] {binding : Binding}
    {L : Dispatch} {memory : μ} {a b e : Expr}
    {cell : ℤ × Width} (strict : e ∈ [Expr.add a b, .sub a b, .mul a b, .div a b, .mod a b,
      .lt a b, .le a b, .eq a b, .ne a b, .pow a b]) :
    Reads 𝕜 binding L memory e cell ↔ Reads 𝕜 binding L memory a cell ∨ Reads 𝕜 binding L memory b cell := by
  constructor
  · intro read
    simp only [List.mem_cons, List.not_mem_nil, or_false] at strict
    rcases strict with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases read with
      | operand same either read =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          Expr.add.injEq, Expr.sub.injEq, Expr.mul.injEq, Expr.div.injEq, Expr.mod.injEq,
          Expr.lt.injEq, Expr.le.injEq, Expr.eq.injEq, Expr.ne.injEq, Expr.pow.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        rcases either with rfl | rfl
        · exact .inl read
        · exact .inr read
      | left guarded => simp at guarded
  · rintro (read | read)
    · exact .operand strict (.inl rfl) read
    · exact .operand strict (.inr rfl) read

theorem cells_read_exact : CellsReadExact := by
  intro 𝕜 μ _ _ _ binding L memory e cell
  induction e with
  | var | lit =>
    refine iff_of_false (by simp [cellsRead]) fun read => ?_
    cases read with
    | operand strict => simp at strict
    | left guarded => simp at guarded
  | get a i ha hi =>
    simp only [cellsRead]
    cases bound : binding (Expr.get a i).toString with
    | some var =>
      refine iff_of_false (by simp) fun read => ?_
      cases read with
      | array unbound | index unbound | element unbound => simp [bound] at unbound
      | operand strict => simp at strict
      | left guarded => simp at guarded
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, List.mem_append, ha, hi]
      constructor
      · rintro ((read | read) | read)
        · exact .array bound read
        · exact .index bound read
        · cases base : eval (𝕜 := 𝕜) binding L memory a with
          | none => simp [base] at read
          | some u =>
            cases offset : eval (𝕜 := 𝕜) binding L memory i with
            | none => simp [base, offset] at read
            | some v =>
              simp only [base, offset, Option.bind_eq_bind, Option.bind_some] at read
              split at read
              · rename_i address target place
                simp only [Option.mem_toList, Option.map_eq_some_iff] at read
                obtain ⟨width, sized, rfl⟩ := read
                exact .element bound base offset place sized
              · simp at read
      · intro read
        cases read with
        | array _ read => exact .inl (.inl read)
        | index _ read => exact .inl (.inr read)
        | element _ base offset place sized =>
          right
          simp [base, offset, place, sized]
        | operand strict => simp at strict
        | left guarded => simp at guarded
  | as type p hp =>
    simp only [cellsRead, hp]
    refine ⟨.cast, fun read => ?_⟩
    cases read with
    | cast read => exact read
    | operand strict => simp at strict
    | left guarded => simp at guarded
  | not a ha =>
    simp only [cellsRead, ha]
    refine ⟨.not, fun read => ?_⟩
    cases read with
    | not read => exact read
    | operand strict => simp at strict
    | left guarded => simp at guarded
  | and a b ha hb =>
    simp only [cellsRead, toInt_eq, List.mem_append, ha]
    constructor
    · rintro (read | read)
      · exact .left (.inl rfl) read
      · cases first : wholeValue (eval (𝕜 := 𝕜) binding L memory a) with
        | none => simp [first] at read
        | some x =>
          by_cases zero : x = 0
          · simp [first, zero] at read
          · exact .andRight first zero (hb.mp (by simpa [first, zero] using read))
    · intro read
      cases read with
      | left guarded read =>
        simp only [Expr.and.injEq, reduceCtorEq, or_false] at guarded
        obtain ⟨rfl, rfl⟩ := guarded
        exact .inl read
      | andRight first holds read => right; simpa [first, holds] using hb.mpr read
      | operand strict => simp at strict
  | or a b ha hb =>
    simp only [cellsRead, toInt_eq, List.mem_append, ha]
    constructor
    · rintro (read | read)
      · exact .left (.inr rfl) read
      · cases first : wholeValue (eval (𝕜 := 𝕜) binding L memory a) with
        | none => simp [first] at read
        | some x =>
          by_cases zero : x = 0
          · subst zero
            exact .orRight first (hb.mp (by simpa [first] using read))
          · simp [first, zero] at read
    · intro read
      cases read with
      | left guarded read =>
        simp only [Expr.or.injEq, reduceCtorEq, false_or] at guarded
        obtain ⟨rfl, rfl⟩ := guarded
        exact .inl read
      | orRight first read => right; simpa [first] using hb.mpr read
      | operand strict => simp at strict
  | ite c a b hc ha hb =>
    simp only [cellsRead, List.mem_append, hc]
    constructor
    · rintro (read | read)
      · exact .condition read
      · match chosen : eval (𝕜 := 𝕜) binding L memory c with
        | none => rw [chosen] at read; exact .absent chosen (hb.mp read)
        | some (.str name) =>
          rw [chosen] at read
          refine .named chosen ?_
          by_cases empty : name = ""
          · subst empty; simpa using hb.mp (by simpa using read)
          · simpa [empty] using ha.mp (by simpa [empty] using read)
        | some (.int x) | some (.pointer x _) =>
          rw [chosen] at read
          refine .whole (x := x) (by rw [chosen]; rfl) ?_
          by_cases zero : x = 0
          · subst zero; simpa using hb.mp (by simpa [SrcValue.toInt] using read)
          · simpa [zero] using ha.mp (by simpa [SrcValue.toInt, zero] using read)
        | some (.real _) => rw [chosen] at read; simp [SrcValue.toInt] at read
    · intro read
      cases read with
      | condition read => exact .inl read
      | absent chosen read => right; rw [chosen]; exact hb.mpr read
      | named chosen read =>
        right
        rename_i name
        rw [chosen]
        by_cases empty : name = ""
        · subst empty; simpa using hb.mpr (by simpa using read)
        · simpa [empty] using ha.mpr (by simpa [empty] using read)
      | whole chosen read =>
        right
        rename_i x
        match value : eval (𝕜 := 𝕜) binding L memory c with
        | some (.int y) | some (.pointer y _) =>
          rw [value] at chosen
          obtain rfl : y = x := Option.some.inj chosen
          by_cases zero : y = 0
          · subst zero; simpa [SrcValue.toInt] using hb.mpr (by simpa using read)
          · simpa [SrcValue.toInt, zero] using ha.mpr (by simpa [zero] using read)
        | none | some (.real _) | some (.str _) => rw [value] at chosen; cases chosen
      | operand strict => simp at strict
      | left guarded => simp at guarded
  | _ a b ha hb =>
    simp only [cellsRead, List.mem_append, ha, hb]
    exact (reads_strict (by simp)).symm

theorem cells_read_cases : CellsReadCases := by
  intro 𝕜 μ _ _ _ binding L memory a var element cells pointer
  have name : (Expr.get (.as (.int 32 true) (.var "q")) (.lit 2)).toString = "as(q)[2]" := by decide
  refine ⟨fun unbound => ?_, fun bound => by simp only [cells, element, cellsRead, name, bound]; rfl⟩
  have name : (Expr.get (.as (.int 32 true) (.var "q")) (.lit 2)).toString = "as(q)[2]" := by decide
  have argument : srcVar (𝕜 := 𝕜) binding L "q" = some (.pointer a .bool) := by
    simpa only [eval] using pointer
  have one : cells element = [((a : ℤ) + 8, .w32)] := by
    simp only [cells, element, cellsRead, name, unbound]
    simp [eval, argument, elemType, SrcValue.add, SrcType.width?, Width.bytes]
  simp only [cells] at one ⊢
  refine ⟨one, ?_, ?_, ?_, ?_, rfl⟩ <;> simp [cellsRead, eval, SrcValue.toInt, one]

/-! ### Entries -/

theorem entry_value_expected : EntryValueExpected := by
  intro x z n size width k b s value
  refine ⟨srcValue_real x, srcValue_extendedReal _, srcValue_extendedReal _,
    srcValue_upperExtendedReal _, srcValue_upperExtendedReal _, srcValue_int z, srcValue_nat n,
    srcValue_fin k, srcValue_bool true, srcValue_bool false, srcValue_bits b, srcValue_string s,
    ?_, ?_, ?_, ?_, rfl⟩
  · exact (dite_eq_left_of_eq_true (eq_self _)).trans rfl
  · exact (dite_eq_left_of_eq_true (eq_self _)).trans rfl
  · have none : srcValue (𝕜 := ℝ) (none : Option ℝ) = none :=
      (dite_eq_left_of_eq_true (eq_self _)).trans rfl
    simp only [absent, none]
    rfl
  · have some : srcValue (𝕜 := ℝ) (some x) = some (.real (.ofReal x)) :=
      (dite_eq_left_of_eq_true (eq_self _)).trans rfl
    simp only [absent, some]
    rfl

theorem index_expected : IndexExpected := by
  intro α m n x i j
  refine ⟨rfl, ?_⟩
  have inner (k : Fin m) : Fintype.card (Index (.dim (n k) fun _ => .scalar)) = n k := by
    refine (Fintype.card_sigma (α := fun _ : Fin (n k) => Index .scalar)).trans ?_
    have unit : Fintype.card (Index .scalar) = 1 := rfl
    simp [unit]
  exact (Fintype.card_sigma (α := fun k => Index (.dim (n k) fun _ => .scalar))).trans
    (Finset.sum_congr rfl fun k _ => inner k)

/-! ### Tolerances -/

theorem same_expected : SameExpected := by
  intro 𝕜 _
  refine ⟨fun u v => ?_, fun u => ?_, rfl⟩
  · cases u <;> cases v <;> simp [SrcValue.Same, eq_comm]
  · cases u <;> simp [SrcValue.Same]

theorem tolerance_expected : ToleranceExpected := by
  intro n a b s p q formats real holds meanSquare
  have same (x y : ℝ) : SrcValue.Same (some (.real (.ofReal x)))
      (some (.real (.ofReal y)) : Option (SrcValue ℝ)) ↔ x = y := by
    rw [same_real_iff, ExtReal.ofReal_injective.eq_iff]
  have finite (x : ℝ) : (some (SrcValue.real (.ofReal x))).bind SrcValue.toReal? = some x := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [holds, real, ToleranceHolds, same, finite,
    Option.isSome_some, ite_true, Option.getD_some, implies_true, true_and, funext_iff, meanSquare,
    Fintype.card_fin]
  refine forall_congr' fun i => ?_
  simp only [Option.bind_some, List.lookup]
  by_cases bf16 : formats i = .bf16
  · simp [bf16]
  by_cases fp16 : formats i = .fp16
  · simp [fp16, show (FloatFormat.fp16 == FloatFormat.bf16) = false by decide,
      show FloatFormat.fp16 ≠ .bf16 by decide]
  by_cases e5m2 : formats i = .e5m2
  · simp [e5m2, show (FloatFormat.e5m2 == FloatFormat.bf16) = false by decide,
      show (FloatFormat.e5m2 == FloatFormat.fp16) = false by decide,
      show FloatFormat.e5m2 ≠ .bf16 by decide, show FloatFormat.e5m2 ≠ .fp16 by decide]
  · simp [bf16, fp16, e5m2, beq_eq_false_iff_ne.mpr]

theorem tolerance_rejects : ToleranceRejects := by
  intro tolerance x scale format finite infinite holds
  have real : finite.bind SrcValue.toReal? = some x := rfl
  have unreal : infinite.bind SrcValue.toReal? = none := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rcases tolerance with _ | (_ | _ | _ | _ | _ | _) <;>
    simp [holds, ToleranceHolds, real, unreal] <;>
    simp [finite, infinite, SrcValue.Same, ExtReal.ofReal]

/-! ### Views -/

theorem matrix_view_expected : MatrixViewExpected := by
  intro m n x L memory
  amd_lowered_simp [id]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [loadNat_double, loadInt_word, show ∀ a k : ℤ, a + k * ((4 : ℕ) : ℤ) = a + 4 * k by
    intro a k; push_cast; ring]
  refine and_congr_right fun _ => ?_
  rw [loadNat_word, binary32_expected]
  constructor
  · rintro ⟨value, stored, same⟩
    rcases value with _ | _ | q
    · exact absurd (show (none : Option (Option ℝ)) = some (some (x i j)) from same) (by simp)
    · exact absurd (show (some none : Option (Option ℝ)) = some (some (x i j)) from same) (by simp)
    · exact ⟨q, (ExtReal.ofReal_injective same).symm, stored⟩
  · rintro ⟨q, same, stored⟩
    exact ⟨_, stored, by rw [same]; rfl⟩

theorem view_list_expected : ViewListExpected := by
  intro 𝕜 _ _ L memory z given
  cases given with
  | none =>
    amd_lowered_simp []
    simp [loadInt_word]
  | some y =>
    amd_lowered_simp []
    rw [loadInt_word, loadNat_double, loadInt_word]
    refine and_congr_right fun _ => ?_
    simp only [forall_eq', one_mul]
    exact and_iff_right (by positivity)

/-- A stored value whose cast is a real is a rational. -/
theorem cast_eq_ofReal (value : ExtReal ℚ) (x : ℝ) :
    value.cast = ExtReal.ofReal x ↔ ∃ r : ℚ, (r : ℝ) = x ∧ value = .ofReal r := by
  constructor
  · intro same
    rcases value with _ | _ | r
    · exact absurd (show (none : Option (Option ℝ)) = some (some x) from same) (by simp)
    · exact absurd (show (some none : Option (Option ℝ)) = some (some x) from same) (by simp)
    · exact ⟨r, ExtReal.ofReal_injective same, rfl⟩
  · rintro ⟨r, rfl, rfl⟩
    rfl

theorem stored_real (code : Option (ExtReal ℚ)) (x : ℝ) :
    (∃ value, code = some value ∧ value.cast = ExtReal.ofReal x) ↔
      ∃ r : ℚ, (r : ℝ) = x ∧ code = some (.ofReal r) := by
  simp only [cast_eq_ofReal]
  constructor
  · rintro ⟨_, stored, r, same, rfl⟩
    exact ⟨r, same, stored⟩
  · rintro ⟨r, same, stored⟩
    exact ⟨_, stored, r, same, rfl⟩

/-- A binary32 number behind the pointer argument at offset 0 is a `StoredWord`. -/
theorem stored_word (L : Dispatch) (memory : Memory) (i : ℕ) (x : ℝ) :
    (0 ≤ (loadNat L.kernarg 0 8 : ℤ) + (i : ℤ) * ((4 : ℕ) : ℤ) ∧
      ∃ value, floatValue .fp32 (loadNat memory
        ((loadNat L.kernarg 0 8 : ℤ) + (i : ℤ) * ((4 : ℕ) : ℤ)).toNat 4) = some value ∧
          value.cast = ExtReal.ofReal x) ↔
      ∃ stored : ℚ, (stored : ℝ) = x ∧ StoredWord L memory i stored := by
  have place : ((loadNat L.kernarg 0 8 : ℤ) + (i : ℤ) * ((4 : ℕ) : ℤ)).toNat =
      (L.kernarg.read 4 ++ L.kernarg.read 0).toNat + 4 * i := by
    rw [show loadNat L.kernarg 0 8 = (L.kernarg.read 4 ++ L.kernarg.read 0).toNat from
      loadNat_double _ _]
    omega
  rw [stored_real, place, loadNat_word, binary32_expected]
  exact and_iff_right (by positivity)

/-- A 16-bit number at the pointer argument at offset 8. -/
theorem stored_half (format : FloatFormat) (bits : FloatCode.width format = 16) (L : Dispatch)
    (memory : Memory) (x : ℝ) :
    (0 ≤ (loadNat L.kernarg 8 8 : ℤ) + 0 * ((2 : ℕ) : ℤ) ∧
      ∃ value, floatValue format (loadNat memory
        ((loadNat L.kernarg 8 8 : ℤ) + 0 * ((2 : ℕ) : ℤ)).toNat 2) = some value ∧
          value.cast = ExtReal.ofReal x) ↔
      ∃ stored : ℚ, (stored : ℝ) = x ∧
        registerValue (FloatCode.decode format
          ((memory ((L.kernarg.read 12 ++ L.kernarg.read 8).toNat + 1) ++
            memory (L.kernarg.read 12 ++ L.kernarg.read 8).toNat).cast bits.symm)) =
          some (.ofReal stored) := by
  have place : ((loadNat L.kernarg 8 8 : ℤ) + 0 * ((2 : ℕ) : ℤ)).toNat =
      (L.kernarg.read 12 ++ L.kernarg.read 8).toNat := by
    rw [show loadNat L.kernarg 8 8 = (L.kernarg.read 12 ++ L.kernarg.read 8).toNat from
      loadNat_double _ _]
    omega
  have decoded := every_code_expected format
    ((memory ((L.kernarg.read 12 ++ L.kernarg.read 8).toNat + 1) ++
      memory (L.kernarg.read 12 ++ L.kernarg.read 8).toNat).cast bits.symm)
  rw [BitVec.toNat_cast] at decoded
  have inside : 0 ≤ (loadNat L.kernarg 8 8 : ℤ) + 0 * ((2 : ℕ) : ℤ) := by omega
  rw [stored_real, place, loadNat_half, decoded]
  simp only [inside, true_and]

/-- The stored real of an element with a bound is the rational its word holds. -/
theorem exists_stored {word : ℚ → Prop} {bound : ℝ → Prop} :
    (∃ x : ℝ, (∃ stored : ℚ, (stored : ℝ) = x ∧ word stored) ∧ bound x) ↔
      ∃ stored : ℚ, word stored ∧ bound stored := by
  constructor
  · rintro ⟨_, ⟨stored, rfl, holds⟩, close⟩
    exact ⟨stored, holds, close⟩
  · rintro ⟨stored, holds, close⟩
    exact ⟨_, ⟨stored, rfl, holds⟩, close⟩

theorem scaled_view_expected : ScaledViewExpected := by
  intro n exact scale tol floor L memory
  constructor <;> amd_lowered_simp [] <;> simp only [stored_word, exists_stored]
  simp

set_option maxHeartbeats 1000000 in
theorem by_format_view_expected : ByFormatViewExpected := by
  intro exact scale tol floor atol rtol L memory
  have word := stored_word L memory 0
  simp only [Nat.cast_zero] at word
  constructor <;> amd_lowered_simp []
  · simp only [word, stored_half .bf16 rfl, exists_stored]
    with_reducible refine and_congr Iff.rfl (exists_congr fun _ => and_congr ?_ Iff.rfl)
    rfl
  · simp only [word, stored_half .fp16 rfl, exists_stored]
    with_reducible refine and_congr Iff.rfl (exists_congr fun _ => ?_)
    rw [and_comm]
    with_reducible refine and_congr ?_ Iff.rfl
    rfl

/-! ### Loads of every type -/

theorem ext_real_expected : ExtRealExpected := fun _ => ⟨rfl, rfl, rfl, rfl⟩

theorem loadNat_littleEndian (memory : Memory) (address count : ℕ) :
    loadNat memory address count = littleEndian memory address count := by
  induction count generalizing address with
  | zero => rfl
  | succ count ih =>
    rw [littleEndian, ← ih, loadNat, loadNat, List.range_succ_eq_map, List.foldr_cons,
      List.foldr_map]
    simp only [Nat.add_zero, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

theorem cast_inField {𝕜 : Type} [RatCast 𝕜] (value : ExtReal ℚ) :
    (value.cast : ExtReal 𝕜) = inField value := by
  rcases value with _ | _ | q <;> rfl

theorem loadInt_code {𝕜 : Type} [RatCast 𝕜] {n : ℕ} (memory : Memory) (address : ℕ) (width : Width)
    (code : BitVec n) (bits : width.bits = n)
    (stored : loadNat memory address width.bytes = code.toNat) :
    (MemRead.load memory address (.int width true) : Option (SrcValue 𝕜)) =
        some (.int code.toInt) ∧
      (MemRead.load memory address (.int width false) : Option (SrcValue 𝕜)) =
        some (.int code.toNat) := by
  subst bits
  have half : 2 ^ width.bits = 2 * 2 ^ (width.bits - 1) := by cases width <;> rfl
  constructor
  · rw [load_int]
    simp only [loadInt, stored, true_and, BitVec.toInt_eq_toNat_cond]
    congr 2
    split_ifs <;> first | omega | (push_cast; rfl)
  · rw [load_int]
    simp [loadInt, stored]

theorem load_float {𝕜 : Type} [Field 𝕜] (memory : Memory) (address : ℕ) (format : FloatFormat) :
    (MemRead.load memory address (.float format) : Option (SrcValue 𝕜)) =
      (storedBytes (.float format)).bind fun count =>
        (floatValue format (loadNat memory address count)).map fun value => .real (inField value) := by
  rw [← width_expected.1]
  change (floatWidth? format).bind _ = ((floatWidth? format).map _).bind _
  cases floatWidth? format with
  | none => rfl
  | some width =>
    simp only [Option.bind_some, Option.map_some, SrcType.decode, cast_inField]

theorem load_expected : LoadExpected := by
  intro 𝕜 _ memory address load half word double
  have byte : loadNat memory address 1 = (memory address).toNat := by simp [loadNat]
  have one := loadInt_code (𝕜 := 𝕜) memory address .w8 (memory address) rfl byte
  have two := loadInt_code (𝕜 := 𝕜) memory address .w16 half rfl (loadNat_half _ _)
  have four := loadInt_code (𝕜 := 𝕜) memory address .w32 word rfl (loadNat_word _ _)
  have eight := loadInt_code (𝕜 := 𝕜) memory address .w64 double rfl (loadNat_double _ _)
  refine ⟨one.1, one.2, two.1, two.2, four.1, four.2, eight.1, eight.2, ?_, fun target => ?_,
    fun format => ?_⟩
  · exact (load_bool ..).trans (by rw [byte])
  · exact (load_pointer ..).trans (by rw [loadNat_double])
  · refine (load_float ..).trans ?_
    simp only [floatValue, numberValue_eq, loadNat_littleEndian]

theorem deref_exact : DerefExact := by
  intro 𝕜 μ _ memory
  refine ⟨fun address type => by simp [deref, read], fun address type negative => by
    simp [deref, read, negative], fun value other => ?_⟩
  unfold deref
  split
  · exact absurd rfl (other _ _)
  · rfl

theorem choice_exact : ChoiceExact := by
  intro 𝕜 μ _ _ _ binding L memory a b c name k value
  refine ⟨rfl, rfl, ?_, rfl⟩
  simp only [value, eval]
  rcases eval (𝕜 := 𝕜) binding L memory c with _ | (x | _ | ⟨x, _⟩ | text)
  · rfl
  · by_cases zero : x = 0 <;> simp [SrcValue.toInt, zero]
  · rfl
  · by_cases zero : x = 0 <;> simp [SrcValue.toInt, zero]
  · simp

/-! ### Entries of every type -/

theorem entry_types_expected : EntryTypesExpected := by
  intro 𝕜
  exact ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ => rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩

theorem recorded_entry_expected : RecordedEntryExpected := by
  intro 𝕜 α _ x type
  refine ⟨fun same => dite_eq_left same, fun other => dite_eq_right other, ?_⟩
  unfold absent
  change (_ && _) = true ↔ (∃ inner, HasSpecEntryType.specEntryType (α := α) = _) ∧ _
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none]
  refine and_congr_left fun _ => ?_
  cases HasSpecEntryType.specEntryType (α := α) <;> simp

theorem optional_entry_expected : OptionalEntryExpected := by
  intro 𝕜 α recorded typed
  have whole : Option α = (HasSpecEntryType.specEntryType (α := Option α)).type 𝕜 :=
    congrArg Option typed
  have missing : srcValue (𝕜 := 𝕜) (none : Option α) = none := by
    refine ((recorded_entry_expected (𝕜 := 𝕜) (none : Option α)).1 whole).trans ?_
    obtain ⟨type⟩ := recorded
    change α = type.type 𝕜 at typed
    subst typed
    rfl
  have given (x : α) : srcValue (𝕜 := 𝕜) (some x) = srcValue x := by
    refine ((recorded_entry_expected (𝕜 := 𝕜) (some x)).1 whole).trans ?_
    refine Eq.trans ?_ ((recorded_entry_expected (𝕜 := 𝕜) x).1 typed).symm
    obtain ⟨type⟩ := recorded
    change α = type.type 𝕜 at typed
    subst typed
    rfl
  refine ⟨missing, ?_, fun x => ⟨given x, ?_⟩⟩
  · exact (recorded_entry_expected (𝕜 := 𝕜) (none : Option α)).2.2.mpr ⟨⟨_, rfl⟩, missing⟩
  · rw [(recorded_entry_expected (𝕜 := 𝕜) (some x)).2.2, given]
    exact and_iff_right ⟨_, rfl⟩

theorem every_index_expected : EveryIndexExpected := by
  intro α size rest
  exact ⟨fun _ => rfl, fun _ _ _ => rfl, rfl,
    Fintype.card_sigma (α := fun i => Index (rest i))⟩

/-! ### Every tolerance -/

section
variable {𝕜 : Type} [Field 𝕜]

theorem same_number (u v : Option (SrcValue 𝕜)) : SrcValue.Same u v ↔ SameNumber u v := by
  rcases u with _ | (_ | _ | _ | _) <;> rcases v with _ | (_ | _ | _ | _) <;>
    simp [SrcValue.Same, SameNumber, eq_comm]

theorem number_of (u : Option (SrcValue 𝕜)) : u.bind SrcValue.toReal? = numberIn u := by
  rcases u with _ | (_ | (_ | _ | _) | _ | _) <;> rfl

/-- The numbers a test compares are determined by the values. -/
theorem compared_iff (stored exact : Option (SrcValue 𝕜)) (a b : 𝕜) :
    Compared stored exact a b ↔
      (if (numberIn exact).isSome then (numberIn stored).isSome = true
        else SameNumber stored exact) ∧
      a = (if (numberIn exact).isSome then (numberIn stored).getD 0 else 0) ∧
      b = (if (numberIn exact).isSome then (numberIn exact).getD 0 else 0) := by
  unfold Compared
  cases numberIn exact with
  | none => simp
  | some y => cases numberIn stored <;> simp [eq_comm, and_comm]

theorem scale_iff (scale : Option (SrcValue 𝕜)) (s : 𝕜) :
    ScaleIs scale s ↔ s = (numberIn scale).getD 0 := by
  unfold ScaleIs
  cases numberIn scale <;> simp [eq_comm]

end

theorem tolerance_exact : ToleranceExact := by
  intro 𝕜 _ _ ι _ tolerance stored exact scale format
  have numbers (condition : (ι → 𝕜) → (ι → 𝕜) → (ι → 𝕜) → Prop) :
      (∃ a b s : ι → 𝕜, (∀ i, Compared (stored i) (exact i) (a i) (b i)) ∧
        (∀ i, ScaleIs (scale i) (s i)) ∧ condition a b s) ↔
      (∀ i, if (numberIn (exact i)).isSome then (numberIn (stored i)).isSome = true
        else SameNumber (stored i) (exact i)) ∧
      condition (fun i => if (numberIn (exact i)).isSome then (numberIn (stored i)).getD 0 else 0)
        (fun i => if (numberIn (exact i)).isSome then (numberIn (exact i)).getD 0 else 0)
        (fun i => (numberIn (scale i)).getD 0) := by
    simp only [compared_iff, scale_iff, forall_and, ← funext_iff]
    constructor
    · rintro ⟨_, _, _, ⟨kinds, rfl, rfl⟩, rfl, holds⟩
      exact ⟨kinds, holds⟩
    · rintro ⟨kinds, holds⟩
      exact ⟨_, _, _, ⟨kinds, rfl, rfl⟩, rfl, holds⟩
  rcases tolerance with _ | (_ | _ | _ | _ | _ | choices) <;>
    simp only [ToleranceHolds, Meets, numbers, Within, same_number, number_of]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rcases (format i).bind fun format => choices.lookup format with _ | (_ | _ | _ | _ | _ | _) <;> rfl

/-! ### Every view -/

theorem stored_format_exact : StoredFormatExact := by
  intro 𝕜 μ T _ _ _ binding L memory view i
  refine ⟨fun direct => ?_, fun place layout => ?_⟩
  · unfold storedFormat
    split <;> simp_all
  · unfold storedFormat elementExpr
    rw [layout]
    simp only
    generalize eval (𝕜 := 𝕜) binding L memory _ = value
    rcases value with _ | (_ | _ | ⟨_, _ | _ | _ | _⟩ | _) <;> rfl

theorem lower_exact : LowerExact := by
  intro 𝕜 μ T _ _ _ binding L views values memory
  refine forall_congr' fun view => forall_congr' fun _ => ?_
  let _ := view.hasSpecEntryType
  refine (tolerance_exact ..).trans (iff_of_eq ?_)
  have stored (i : Index view.shape) : storedValue (𝕜 := 𝕜) binding L memory view i =
      match view.f_layout with
        | some place => deref memory
            (eval binding L memory (.add (entry _ view.var i) (entry _ place i)))
        | none => eval binding L memory (entry _ view.var i) := by
    unfold storedValue elementExpr
    cases view.f_layout <;> rfl
  have format : storedFormat binding L 𝕜 memory view = fun i => view.f_layout.bind fun place =>
      pointedFormat (eval (𝕜 := 𝕜) binding L memory
        (.add (entry _ view.var i) (entry _ place i))) := by
    funext i
    have exact := stored_format_exact (𝕜 := 𝕜) binding L memory view i
    cases layout : view.f_layout with
    | none => exact exact.1 layout
    | some place => exact exact.2 place layout
  simp only [stored, format]
  rfl

end AMDGPU.Lowering.Contract
