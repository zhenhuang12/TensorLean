import AMDGPU.Lowering.LoweredSpec

/-!
Rewriting a lowered specification to arithmetic on the kernarg segment, the bytes of memory and the
specification's tensors. `amd_lowered_simp [defs]` computes the binding, the source expressions,
the views' indices and element-wise tolerances. What remains of memory is `loadInt`, `loadNat` and
`floatValue` of a load.
-/

namespace AMDGPU.Lowering

open Spec Spec.Numerics

/-! ### Indices -/

theorem forall_index_scalar {P : Index .scalar → Prop} : (∀ i, P i) ↔ P () :=
  ⟨fun h => h (), fun h _ => h⟩

theorem forall_index_dim {size : ℕ} {rest : Fin size → Shape} {P : Index (.dim size rest) → Prop} :
    (∀ i, P i) ↔ ∀ (a : Fin size) (j : Index (rest a)), P ⟨a, j⟩ :=
  ⟨fun h a j => h ⟨a, j⟩, fun h ⟨a, j⟩ => h a j⟩

theorem exists_index_scalar {P : Index .scalar → Prop} : (∃ i, P i) ↔ P () :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

theorem exists_index_dim {size : ℕ} {rest : Fin size → Shape} {P : Index (.dim size rest) → Prop} :
    (∃ i, P i) ↔ ∃ (a : Fin size) (j : Index (rest a)), P ⟨a, j⟩ :=
  ⟨fun ⟨⟨a, j⟩, h⟩ => ⟨a, j, h⟩, fun ⟨a, j, h⟩ => ⟨⟨a, j⟩, h⟩⟩

/-- An index as integers, outermost first. -/
def Index.toInts : {shape : Shape} → Index shape → List ℤ
  | .scalar, _ => []
  | .dim _ _, ⟨a, j⟩ => (a.val : ℤ) :: Index.toInts j

/-- The integers are an index of `shape`. -/
def InShape : Shape → List ℤ → Prop
  | .scalar, [] => True
  | .dim size rest, a :: inner =>
    ∃ within : 0 ≤ a ∧ a < size, InShape (rest ⟨a.toNat, by omega⟩) inner
  | _, _ => False

theorem inShape_toInts : {shape : Shape} → (i : Index shape) → InShape shape i.toInts
  | .scalar, _ => trivial
  | .dim _ rest, ⟨a, j⟩ =>
    ⟨⟨by omega, by simp⟩, by simpa using inShape_toInts (shape := rest a) j⟩

theorem InShape.exists_index : {shape : Shape} → {ints : List ℤ} → InShape shape ints →
    ∃ i : Index shape, i.toInts = ints
  | .scalar, [], _ => ⟨(), rfl⟩
  | .dim _ _, a :: _, ⟨within, inner⟩ =>
    let ⟨j, same⟩ := inner.exists_index
    ⟨⟨⟨a.toNat, by omega⟩, j⟩, by simp only [Index.toInts, same]; congr 1; omega⟩

theorem Index.toInts_injective : {shape : Shape} → {i j : Index shape} → i.toInts = j.toInts → i = j
  | .scalar, (), (), _ => rfl
  | .dim _ _, ⟨a, i⟩, ⟨b, j⟩, same => by
    simp only [Index.toInts, List.cons.injEq, Nat.cast_inj] at same
    obtain ⟨first, inner⟩ := same
    obtain rfl := Fin.ext first
    rw [Index.toInts_injective inner]

/-! ### Entries -/

variable {𝕜 : Type}

theorem srcValue_real (x : 𝕜) : srcValue (𝕜 := 𝕜) x = some (.real (.ofReal x)) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_extendedReal (x : WithBot 𝕜) :
    srcValue (𝕜 := 𝕜) x = some (.real (WithBot.map (fun y : 𝕜 => (y : WithTop 𝕜)) x)) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_upperExtendedReal (x : WithTop 𝕜) :
    srcValue (𝕜 := 𝕜) x = some (.real (WithBot.some x)) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_int (k : ℤ) : srcValue (𝕜 := 𝕜) k = some (.int k) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_nat (k : ℕ) : srcValue (𝕜 := 𝕜) k = some (.int k) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_fin {size : ℕ} (k : Fin size) : srcValue (𝕜 := 𝕜) k = some (.int k.val) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_bool (b : Bool) : srcValue (𝕜 := 𝕜) b = some (.int (if b then 1 else 0)) := by
  cases b <;> exact (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_bits {width : ℕ} (b : BitVec width) : srcValue (𝕜 := 𝕜) b = some (.int b.toNat) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_string (s : String) : srcValue (𝕜 := 𝕜) s = some (.str s) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_none_real : srcValue (𝕜 := 𝕜) (none : Option 𝕜) = none :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_some_real (x : 𝕜) : srcValue (𝕜 := 𝕜) (some x) = some (.real (.ofReal x)) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_none_int : srcValue (𝕜 := 𝕜) (none : Option ℤ) = none :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem srcValue_some_int (k : ℤ) : srcValue (𝕜 := 𝕜) (some k) = some (.int k) :=
  (dite_eq_left_of_eq_true (eq_self _)).trans rfl

theorem absent_none_real : absent 𝕜 (none : Option 𝕜) = true := by
  simp only [absent, srcValue_none_real]
  rfl

theorem absent_some_real (x : 𝕜) : absent 𝕜 (some x) = false := by
  simp only [absent, srcValue_some_real]
  rfl

theorem absent_none_int : absent 𝕜 (none : Option ℤ) = true := by
  simp only [absent, srcValue_none_int]
  rfl

theorem absent_some_int (k : ℤ) : absent 𝕜 (some k) = false := by
  simp only [absent, srcValue_some_int]
  rfl

theorem absent_real (x : 𝕜) : absent 𝕜 x = false := rfl
theorem absent_extendedReal (x : WithBot 𝕜) : absent 𝕜 x = false := rfl
theorem absent_upperExtendedReal (x : WithTop 𝕜) : absent 𝕜 x = false := rfl
theorem absent_int (k : ℤ) : absent 𝕜 k = false := rfl
theorem absent_nat (k : ℕ) : absent 𝕜 k = false := rfl
theorem absent_fin {size : ℕ} (k : Fin size) : absent 𝕜 k = false := rfl
theorem absent_bool (b : Bool) : absent 𝕜 b = false := rfl

/-! ### Loads -/

theorem bytes_w8 : Width.w8.bytes = 1 := rfl
theorem bytes_w16 : Width.w16.bytes = 2 := rfl
theorem bytes_w32 : Width.w32.bytes = 4 := rfl
theorem bytes_w64 : Width.w64.bytes = 8 := rfl

theorem floatWidth_fp32 : floatWidth? .fp32 = some .w32 := rfl
theorem floatWidth_bf16 : floatWidth? .bf16 = some .w16 := rfl
theorem floatWidth_fp16 : floatWidth? .fp16 = some .w16 := rfl
theorem floatWidth_e4m3fn : floatWidth? .e4m3fn = some .w8 := rfl
theorem floatWidth_e4m3fnuz : floatWidth? .e4m3fnuz = some .w8 := rfl
theorem floatWidth_e5m2 : floatWidth? .e5m2 = some .w8 := rfl
theorem floatWidth_e5m2fnuz : floatWidth? e5m2fnuz = some .w8 := rfl

theorem formatName_fp32 : formatName .fp32 = "fp32" := by decide
theorem formatName_bf16 : formatName .bf16 = "bf16" := by decide
theorem formatName_fp16 : formatName .fp16 = "fp16" := by decide
theorem formatName_e4m3fn : formatName .e4m3fn = "e4m3fn" := by decide
theorem formatName_e4m3fnuz : formatName .e4m3fnuz = "e4m3fnuz" := by decide
theorem formatName_e5m2 : formatName .e5m2 = "e5m2" := by decide
theorem formatName_e5m2fnuz : formatName e5m2fnuz = "e5m2fnuz" := by decide

/-- The integer of a type at an address. -/
def loadInt (memory : Memory) (address : ℕ) (width : Width) (signed : Bool) : ℤ :=
  let code := loadNat memory address width.bytes
  if signed ∧ 2 ^ (width.bits - 1) ≤ code then (code : ℤ) - 2 ^ width.bits else code

theorem load_int [RatCast 𝕜] (memory : Memory) (address : ℕ) (width : Width) (signed : Bool) :
    MemRead.load memory address (.int width signed) =
      some (SrcValue.int (𝕜 := 𝕜) (loadInt memory address width signed)) := by
  cases signed
  · simp [MemRead.load, SrcType.width?, SrcType.decode, loadInt]
  · simp only [MemRead.load, SrcType.width?, SrcType.decode, loadInt, Option.bind_some, true_and,
      ← not_lt, ite_not]

theorem load_bool [RatCast 𝕜] (memory : Memory) (address : ℕ) :
    MemRead.load memory address .bool = some (SrcValue.int (𝕜 := 𝕜) (loadNat memory address 1)) :=
  rfl

theorem load_pointer [RatCast 𝕜] (memory : Memory) (address : ℕ) (target : SrcType) :
    MemRead.load memory address (.pointer target) =
      some (SrcValue.pointer (𝕜 := 𝕜) (loadNat memory address 8) target) := rfl

theorem same_read_int [Field 𝕜] (memory : Memory) (address : ℤ) (width : Width) (signed : Bool)
    (k : ℤ) : SrcValue.Same (read (𝕜 := 𝕜) memory address (.int width signed)) (some (.int k)) ↔
      0 ≤ address ∧ loadInt memory address.toNat width signed = k := by
  unfold read
  split
  · simp [SrcValue.Same, *]
  · simp [load_int, SrcValue.Same, not_lt.mp ‹_›]

/-- A stored float is a real exactly when its code's value is that real. -/
theorem read_float_eq [Field 𝕜] {format : FloatFormat} {width : Width}
    (stored : floatWidth? format = some width) (memory : Memory) (address : ℤ) (x : ExtReal 𝕜) :
    read memory address (.float format) = some (SrcValue.real x) ↔
      0 ≤ address ∧ ∃ value, floatValue format (loadNat memory address.toNat width.bytes) =
        some value ∧ value.cast = x := by
  unfold read
  split
  · simp [*]
  · simp [MemRead.load, SrcType.width?, SrcType.decode, stored, not_lt.mp ‹_›]

/-- A stored float is never an integer, so sameness with a real is equality. -/
theorem same_read_float [Field 𝕜] (memory : Memory) (address : ℤ) (format : FloatFormat)
    (x : ExtReal 𝕜) : SrcValue.Same (read memory address (.float format)) (some (.real x)) ↔
      read memory address (.float format) = some (SrcValue.real x) := by
  unfold read
  split
  · simp [SrcValue.Same]
  · simp only [MemRead.load, SrcType.width?, SrcType.decode]
    cases floatWidth? format with
    | none => simp [SrcValue.Same]
    | some width =>
      cases value : floatValue format (loadNat memory address.toNat width.bytes) <;>
        simp [SrcValue.Same, value]

theorem toReal?_ofReal (x : 𝕜) : (ExtReal.ofReal x).toReal? = some x := rfl

theorem toReal?_eq_some (value : ExtReal 𝕜) (x : 𝕜) : value.toReal? = some x ↔ value = .ofReal x := by
  rcases value with _ | _ | y
  · exact iff_of_false (fun h => nomatch h) (fun h => nomatch h)
  · exact iff_of_false (fun h => nomatch h)
      (fun h => nomatch (Option.some.inj h : (none : Option 𝕜) = some x))
  · exact ⟨fun h => congrArg ExtReal.ofReal (Option.some.inj h),
      fun h => congrArg some (Option.some.inj (Option.some.inj h))⟩

theorem read_float_kind [Field 𝕜] (memory : Memory) (address : ℤ) (format : FloatFormat) :
    ∃ stored : Option (ExtReal 𝕜), read memory address (.float format) = stored.map .real := by
  unfold read
  split
  · exact ⟨none, rfl⟩
  · simp only [MemRead.load, SrcType.width?, SrcType.decode]
    cases floatWidth? format with
    | none => exact ⟨none, rfl⟩
    | some width => exact ⟨_, (Option.map_map _ ExtReal.cast _).symm⟩

/-- A stored float is a finite real exactly when it holds that real. -/
theorem read_float_toReal [Field 𝕜] (memory : Memory) (address : ℤ) (format : FloatFormat) (x : 𝕜) :
    (read memory address (.float format)).bind SrcValue.toReal? = some x ↔
      read memory address (.float format) = some (SrcValue.real (.ofReal x)) := by
  obtain ⟨stored, kind⟩ := read_float_kind (𝕜 := 𝕜) memory address format
  rw [kind]
  cases stored <;> simp [SrcValue.toReal?, toReal?_eq_some]

theorem same_real_iff [IntCast 𝕜] (a b : ExtReal 𝕜) :
    SrcValue.Same (some (.real a)) (some (.real b)) ↔ a = b := by simp [SrcValue.Same]

theorem same_int_iff [IntCast 𝕜] (a b : ℤ) :
    SrcValue.Same (𝕜 := 𝕜) (some (.int a)) (some (.int b)) ↔ a = b := by simp [SrcValue.Same]

theorem same_none_iff [IntCast 𝕜] (a : Option (SrcValue 𝕜)) :
    SrcValue.Same a none ↔ a = none := by
  rcases a with _ | (_ | _ | _ | _) <;> simp [SrcValue.Same]

theorem ExtReal.ofReal_injective : Function.Injective (ExtReal.ofReal : 𝕜 → ExtReal 𝕜) :=
  fun _ _ same => WithTop.coe_injective (WithBot.coe_injective same)

/-! ### Tolerances -/

variable [Field 𝕜] [LinearOrder 𝕜]

/-- One stored element meets the specified one, for a tolerance that compares elements. -/
def ElementHolds : Option Tolerance → Option (SrcValue 𝕜) → Option (SrcValue 𝕜) → Prop
  | some (.allclose atol rtol), stored, exact =>
    match exact.bind SrcValue.toReal? with
    | some b => ∃ a, stored.bind SrcValue.toReal? = some a ∧ |a - b| ≤ (atol : 𝕜) + (rtol : 𝕜) * |b|
    | none => SrcValue.Same stored exact ∧ (0 : 𝕜) ≤ atol
  | _, stored, exact => SrcValue.Same stored exact

theorem toleranceHolds_none {ι : Type} [Fintype ι] (stored exact scale : ι → Option (SrcValue 𝕜))
    (format : ι → Option FloatFormat) :
    ToleranceHolds none stored exact scale format ↔ ∀ i, SrcValue.Same (stored i) (exact i) :=
  Iff.rfl

theorem toleranceHolds_intermediate {ι : Type} [Fintype ι]
    (stored exact scale : ι → Option (SrcValue 𝕜)) (format : ι → Option FloatFormat) :
    ToleranceHolds (some .intermediate) stored exact scale format ↔
      ∀ i, SrcValue.Same (stored i) (exact i) :=
  Iff.rfl

/-- What `ToleranceHolds` asks of one element with `allclose`. -/
private theorem allclose_element (atol rtol : ℚ) (stored exact : Option (SrcValue 𝕜)) :
    ((if (exact.bind SrcValue.toReal?).isSome then (stored.bind SrcValue.toReal?).isSome = true
        else SrcValue.Same stored exact) ∧
      |(if (exact.bind SrcValue.toReal?).isSome then (stored.bind SrcValue.toReal?).getD 0 else 0) -
          (if (exact.bind SrcValue.toReal?).isSome then (exact.bind SrcValue.toReal?).getD 0 else 0)| ≤
        (atol : 𝕜) + (rtol : 𝕜) *
          |if (exact.bind SrcValue.toReal?).isSome then (exact.bind SrcValue.toReal?).getD 0 else 0|) ↔
      ElementHolds (some (.allclose atol rtol)) stored exact := by
  dsimp only [ElementHolds]
  cases exact.bind SrcValue.toReal? with
  | none => simp [abs]
  | some b => cases stored.bind SrcValue.toReal? <;> simp

theorem toleranceHolds_allclose {ι : Type} [Fintype ι] (atol rtol : ℚ)
    (stored exact scale : ι → Option (SrcValue 𝕜)) (format : ι → Option FloatFormat) :
    ToleranceHolds (some (.allclose atol rtol)) stored exact scale format ↔
      ∀ i, ElementHolds (some (.allclose atol rtol)) (stored i) (exact i) := by
  simp only [ToleranceHolds, ← forall_and, allclose_element]

end AMDGPU.Lowering

/-- Rewrite a lowered specification to arithmetic, unfolding `defs`: the specification and the
binding's variables. -/
syntax "amd_lowered_simp" "[" Lean.Parser.Tactic.simpArg,* "]" (Lean.Parser.Tactic.location)? : tactic

open AMDGPU.Lowering in
macro_rules
  | `(tactic| amd_lowered_simp [$defs,*] $[$loc]?) => `(tactic| (
    simp (config := { maxSteps := 4000000, decide := true }) only [LaunchHolds, ExitHolds, lower,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.filter_cons,
      List.filter_nil, Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true,
      toleranceHolds_none, toleranceHolds_intermediate, toleranceHolds_allclose, ElementHolds,
      forall_index_dim, forall_index_scalar, exists_index_dim, exists_index_scalar,
      storedValue, elementExpr, entry, Option.isSome_some, Option.isSome_none,
      srcValue_real, srcValue_extendedReal, srcValue_upperExtendedReal, srcValue_int, srcValue_nat,
      srcValue_fin, srcValue_bool, srcValue_bits, srcValue_string, absent_real,
      absent_extendedReal, absent_upperExtendedReal, absent_int, absent_nat, absent_fin,
      absent_bool, srcValue_none_real, srcValue_some_real, srcValue_none_int, srcValue_some_int,
      absent_none_real, absent_some_real, absent_none_int, absent_some_int, eval, srcVar, Binding.ofVars, List.cons_append, List.nil_append, List.lookup,
      List.append_assoc, List.flatMap_cons, List.flatMap_nil, elementVars, dispatchVars,
      Option.toList_some, Option.toList_none, String.reduceAppend, String.reduceBEq, elemType,
      formatName_fp32, formatName_bf16, formatName_fp16, formatName_e4m3fn, formatName_e4m3fnuz,
      formatName_e5m2, formatName_e5m2fnuz, load_int, load_bool, load_pointer,
      Dispatch.value, Extent.along, deref, SrcValue.add, SrcValue.sub, SrcValue.mul,
      SrcValue.toInt, SrcValue.toReal?, intOp, compareOp, Option.bind_eq_bind, Option.bind_some,
      Option.bind_none, Option.map_some, Option.map_none, Option.pure_def, SrcType.width?,
      floatWidth_fp32, floatWidth_bf16, floatWidth_fp16, floatWidth_e4m3fn, floatWidth_e4m3fnuz,
      floatWidth_e5m2, floatWidth_e5m2fnuz, bytes_w8, bytes_w16, bytes_w32, bytes_w64,
      same_read_int, same_read_float, read_float_toReal, toReal?_ofReal, read_float_eq floatWidth_fp32, read_float_eq floatWidth_bf16,
      read_float_eq floatWidth_fp16, read_float_eq floatWidth_e4m3fn,
      read_float_eq floatWidth_e4m3fnuz, read_float_eq floatWidth_e5m2,
      read_float_eq floatWidth_e5m2fnuz, same_real_iff, same_int_iff, same_none_iff,
      $defs,*] $[$loc]?))
