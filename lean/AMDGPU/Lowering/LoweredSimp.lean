import AMDGPU.Lowering.LoweredSpec
import Spec.TensorOps.Pointwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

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

theorem inShape_scalar_nil : InShape .scalar [] ↔ True := Iff.rfl
theorem inShape_scalar_cons {a : ℤ} {inner : List ℤ} : InShape .scalar (a :: inner) ↔ False := Iff.rfl
theorem inShape_dim_nil {size : ℕ} {rest : Fin size → Shape} : InShape (.dim size rest) [] ↔ False :=
  Iff.rfl
theorem inShape_dim_cons {size : ℕ} {rest : Fin size → Shape} {a : ℤ} {inner : List ℤ} :
    InShape (.dim size rest) (a :: inner) ↔
      ∃ within : 0 ≤ a ∧ a < size, InShape (rest ⟨a.toNat, by omega⟩) inner := Iff.rfl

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

/-! ### Layouts

What a specification written in the layout notation contains besides the constructors of a layout:
the shape of a tensor's type, and the operators and literals of its expressions. `+`, `*`, `%`, a cast
of a number and `a[i]` unfold to their constructors where `eval` matches them. -/

theorem shape_scalar {α : Type} :
    HasShape.shape (τ := α) (α := α) (exprs := Layout.Expr) = .scalar := rfl

theorem shape_dim {size : ℕ} {τ : Fin size → Type} {α : Type} {exprs : Fin size → Type}
    [shapeOf : ∀ i, HasShape (τ i) α (exprs i)] :
    HasShape.shape (τ := (i : Fin size) → τ i) = .dim size fun i => (shapeOf i).shape := rfl

section
variable (a b : Layout.Expr)

theorem expr_sub : a - b = .sub a b := rfl
theorem expr_div : a / b = .div a b := rfl
theorem expr_pow : a ^ b = .pow a b := rfl
theorem expr_ofNat (n : ℕ) : (OfNat.ofNat n : Layout.Expr) = .lit (OfNat.ofNat n) := rfl
theorem lit_ofNat (n : ℕ) :
    Layout.Expr.lit ((no_index (OfNat.ofNat n) : ℕ) : ℤ) = .lit (OfNat.ofNat n) := rfl
theorem expr_getElem_nat (i : ℕ) : a[i] = .get a (.lit i) := rfl

/-! ### Names of array elements

An array element `a[i]` is a bound name of its own only if the binding lists its text. The text of
an element whose index is a variable is not known, but its start is. -/

theorem text_var (name : String) : (Layout.Expr.var name).toString = name := rfl
theorem text_zero : (Layout.Expr.lit 0).toString = "0" := by decide
theorem text_one : (Layout.Expr.lit 1).toString = "1" := by decide
theorem text_two : (Layout.Expr.lit 2).toString = "2" := by decide
theorem text_three : (Layout.Expr.lit 3).toString = "3" := by decide
theorem text_get : (Layout.Expr.get a b).toString = a.toString ++ "[" ++ b.toString ++ "]" := rfl
theorem text_ite (condition : Layout.Expr) : (Layout.Expr.ite condition a b).toString =
    "(" ++ condition.toString ++ " ? " ++ a.toString ++ " : " ++ b.toString ++ ")" := rfl
theorem text_as (target : Layout.ElemType) :
    (Layout.Expr.as target a).toString = "as(" ++ a.toString ++ ")" := rfl

end

/-- `vars` lists no element of the array `name`. -/
def listsNoElement (vars : List (String × SrcVar)) (name : String) : Prop :=
  ∀ var ∈ vars, ¬(name.toList ++ ['[']) <+: var.1.toList

instance (vars : List (String × SrcVar)) (name : String) : Decidable (listsNoElement vars name) :=
  inferInstanceAs (Decidable (∀ var ∈ vars, ¬(name.toList ++ ['[']) <+: var.1.toList))

theorem binding_element {vars : List (String × SrcVar)} {name : String} {index : Layout.Expr}
    (unlisted : listsNoElement vars name) :
    Binding.ofVars vars (Layout.Expr.get (.var name) index).toString = none := by
  have text : (Layout.Expr.get (.var name) index).toString.toList =
      name.toList ++ '[' :: index.toString.toList ++ [']'] := by
    simp [text_get, text_var]
  have ends (var : String × SrcVar) (last : var.1.toList.getLast? ≠ some ']') :
      (Layout.Expr.get (.var name) index).toString ≠ var.1 := by
    intro same
    rw [← same, text, List.getLast?_append] at last
    simp at last
  rw [Binding.ofVars, List.lookup_eq_none_iff]
  intro var listed
  rw [bne_iff_ne]
  simp only [List.mem_append, List.mem_flatMap] at listed
  rcases listed with (listed | ⟨source, -, listed⟩) | listed
  · intro same
    exact unlisted var listed ⟨index.toString.toList ++ [']'], by rw [← same, text]; simp⟩
  · refine ends var ?_
    unfold elementVars at listed
    split at listed
    · simp only [List.mem_cons, Option.mem_toList, Option.map_eq_some_iff] at listed
      rcases listed with rfl | ⟨_, -, rfl⟩ <;> simp [List.getLast?_append]
    · simp only [List.mem_singleton] at listed
      subst listed
      simp [List.getLast?_append]
    · simp at listed
  · refine ends var ?_
    simp only [dispatchVars, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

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
theorem absent_bits {width : ℕ} (b : BitVec width) : absent 𝕜 b = false := rfl
theorem absent_string (s : String) : absent 𝕜 s = false := rfl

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

/-- An integer at an address. An address below zero holds nothing. -/
theorem read_int [RatCast 𝕜] (memory : Memory) (address : ℤ) (width : Width) (signed : Bool) :
    read (𝕜 := 𝕜) memory address (.int width signed) =
      if address < 0 then none else some (.int (loadInt memory address.toNat width signed)) := by
  unfold read
  split <;> simp_all [load_int]

/-- A flag at an address is its byte. -/
theorem read_bool [RatCast 𝕜] (memory : Memory) (address : ℤ) :
    read (𝕜 := 𝕜) memory address .bool =
      if address < 0 then none else some (.int (loadNat memory address.toNat 1)) := rfl

theorem read_pointer [RatCast 𝕜] (memory : Memory) (address : ℤ) (target : SrcType) :
    read (𝕜 := 𝕜) memory address (.pointer target) =
      if address < 0 then none else some (.pointer (loadNat memory address.toNat 8) target) := rfl

theorem same_read_bool [Field 𝕜] (memory : Memory) (address : ℤ) (k : ℤ) :
    SrcValue.Same (read (𝕜 := 𝕜) memory address .bool) (some (.int k)) ↔
      0 ≤ address ∧ (loadNat memory address.toNat 1 : ℤ) = k := by
  rw [read_bool]
  split
  · simp [SrcValue.Same, *]
  · simp [SrcValue.Same, not_lt.mp ‹_›]

/-- Element `index` of an array behind a pointer argument is never below zero. -/
theorem element_not_negative (base index bytes : ℕ) :
    ((base : ℤ) + (index : ℤ) * (bytes : ℤ) < 0) = False := by
  simp only [eq_iff_iff, iff_false, not_lt]
  positivity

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

/-- A real argument given by value. -/
theorem same_load_float [Field 𝕜] {format : FloatFormat} {width : Width}
    (stored : floatWidth? format = some width) (memory : Memory) (address : ℕ) (x : ExtReal 𝕜) :
    SrcValue.Same (MemRead.load memory address (.float format)) (some (.real x)) ↔
      ∃ value, floatValue format (loadNat memory address width.bytes) = some value ∧
        value.cast = x := by
  have value := (same_read_float memory address format x).trans (read_float_eq stored memory address x)
  simpa [read, show ¬(address : ℤ) < 0 by omega] using value

theorem same_none_some [IntCast 𝕜] (value : SrcValue 𝕜) :
    SrcValue.Same none (some value) = False := by
  cases value <;> simp [SrcValue.Same]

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

theorem same_string_iff [IntCast 𝕜] (a b : String) :
    SrcValue.Same (𝕜 := 𝕜) (some (.str a)) (some (.str b)) ↔ a = b := by simp [SrcValue.Same]

theorem same_none_iff [IntCast 𝕜] (a : Option (SrcValue 𝕜)) :
    SrcValue.Same a none ↔ a = none := by
  rcases a with _ | (_ | _ | _ | _) <;> simp [SrcValue.Same]

theorem ExtReal.ofReal_injective : Function.Injective (ExtReal.ofReal : 𝕜 → ExtReal 𝕜) :=
  fun _ _ same => WithTop.coe_injective (WithBot.coe_injective same)

/-! ### Conditions -/

/-- A size that a layout equates to a literal, with the size first. -/
theorem ofNat_eq_natCast (k n : ℕ) :
    ((no_index (OfNat.ofNat k) : ℤ) = (n : ℤ)) ↔ n = OfNat.ofNat k := by
  constructor <;> intro same <;> omega

/-- A condition is 1 where it holds. -/
theorem ite_one_zero_eq_one {p : Prop} [Decidable p] : ((if p then 1 else 0 : ℤ) = 1) ↔ p := by
  by_cases holds : p <;> simp [holds]

theorem ite_one_zero_eq_zero {p : Prop} [Decidable p] : ((if p then 1 else 0 : ℤ) = 0) ↔ ¬p := by
  by_cases holds : p <;> simp [holds]

theorem ite_some_eq_some {α : Type} {p : Prop} [Decidable p] {a x : α} {b : Option α} :
    ((if p then some a else b) = some x) ↔ (p ∧ a = x) ∨ (¬p ∧ b = some x) := by
  by_cases holds : p <;> simp [holds]

/-- A computation on a conditional value is done in each branch. -/
theorem ite_bind {α β : Type} {p : Prop} [Decidable p] (a b : Option α) (f : α → Option β) :
    (if p then a else b).bind f = if p then a.bind f else b.bind f := by
  split <;> rfl

theorem bool_toInt (p : Prop) [Decidable p] : (decide p).toInt = if p then 1 else 0 := by
  by_cases holds : p <;> simp [holds]

theorem deref_pointer {μ : Type} [MemRead μ 𝕜] (memory : μ) (address : ℤ) (target : SrcType) :
    deref (𝕜 := 𝕜) memory (some (.pointer address target)) = read memory address target := rfl

theorem deref_none {μ : Type} [MemRead μ 𝕜] (memory : μ) :
    deref (𝕜 := 𝕜) memory none = none := rfl

theorem deref_ite {μ : Type} [MemRead μ 𝕜] (memory : μ) {p : Prop} [Decidable p]
    (a b : Option (SrcValue 𝕜)) :
    deref memory (if p then a else b) = if p then deref memory a else deref memory b := by
  split <;> rfl

theorem same_ite [IntCast 𝕜] {p : Prop} [Decidable p] (a b exact : Option (SrcValue 𝕜)) :
    SrcValue.Same (if p then a else b) exact ↔
      (p → SrcValue.Same a exact) ∧ (¬p → SrcValue.Same b exact) := by
  by_cases holds : p <;> simp [holds]

/-- The value of `c ? a : b`, from the values of the three. -/
def choose (condition a b : Option (SrcValue 𝕜)) : Option (SrcValue 𝕜) :=
  match condition with
  | none => b
  | some (.str name) => if name.isEmpty then b else a
  | some value => value.toInt.bind fun value => if value ≠ 0 then a else b

section
variable [Field 𝕜] [LinearOrder 𝕜]

/-- What an element `a[i]` inside an expression holds. -/
def elementValue {μ : Type} [MemRead μ 𝕜] (memory : μ) (place : Option (SrcValue 𝕜)) :
    Option (SrcValue 𝕜) := deref memory place

theorem eval_get {μ : Type} [MemRead μ 𝕜] (binding : Binding) (L : Dispatch) (memory : μ)
    (a i : Layout.Expr) : eval (𝕜 := 𝕜) binding L memory (.get a i) =
      if (binding (Layout.Expr.get a i).toString).isSome then
        srcVar binding L (Layout.Expr.get a i).toString
      else elementValue memory
        ((eval binding L memory a).bind fun a => (eval binding L memory i).bind fun i => a.add i) :=
  rfl

theorem eval_ite {μ : Type} [MemRead μ 𝕜] (binding : Binding) (L : Dispatch) (memory : μ)
    (c a b : Layout.Expr) : eval (𝕜 := 𝕜) binding L memory (.ite c a b) =
      choose (eval binding L memory c) (eval binding L memory a) (eval binding L memory b) := rfl

end

section
variable (a b : Option (SrcValue 𝕜))

theorem choose_none : choose none a b = b := rfl
theorem choose_int (value : ℤ) : choose (some (.int value)) a b = if value = 0 then b else a := by
  simp [choose, SrcValue.toInt]
theorem choose_pointer (address : ℤ) (target : SrcType) :
    choose (some (.pointer address target)) a b = if address = 0 then b else a := by
  simp [choose, SrcValue.toInt]
theorem choose_string (name : String) :
    choose (some (.str name)) a b = if name.isEmpty then b else a := rfl
theorem choose_condition {p : Prop} [Decidable p] (yes no : Option (SrcValue 𝕜)) :
    choose (if p then yes else no) a b = if p then choose yes a b else choose no a b := by
  split <;> rfl

end

section
variable [IntCast 𝕜] (ints : ℤ → ℤ → Bool) (reals : 𝕜 → 𝕜 → Bool)

theorem compareOp_int (a b : ℤ) :
    compareOp ints reals (some (.int a)) (some (.int b)) = some (.int (ints a b).toInt) := rfl
theorem compareOp_pointer_int (a b : ℤ) (target : SrcType) :
    compareOp ints reals (some (.pointer a target)) (some (.int b)) =
      some (.int (ints a b).toInt) := rfl
theorem compareOp_int_pointer (a b : ℤ) (target : SrcType) :
    compareOp ints reals (some (.int a)) (some (.pointer b target)) =
      some (.int (ints a b).toInt) := rfl
theorem compareOp_real (a b : 𝕜) :
    compareOp ints reals (some (.real (.ofReal a))) (some (.real (.ofReal b))) =
      some (.int (reals a b).toInt) := rfl
theorem compareOp_int_real (a : ℤ) (b : 𝕜) :
    compareOp ints reals (some (.int a)) (some (.real (.ofReal b))) =
      some (.int (reals a b).toInt) := rfl
theorem compareOp_real_int (a : 𝕜) (b : ℤ) :
    compareOp ints reals (some (.real (.ofReal a))) (some (.int b)) =
      some (.int (reals a b).toInt) := rfl
theorem compareOp_none_left (b : Option (SrcValue 𝕜)) : compareOp ints reals none b = none := rfl
theorem compareOp_none_right (a : Option (SrcValue 𝕜)) : compareOp ints reals a none = none := by
  rcases a with _ | (_ | (_ | _ | _) | _ | _) <;> rfl
theorem compareOp_ite_left {p : Prop} [Decidable p] (a b other : Option (SrcValue 𝕜)) :
    compareOp ints reals (if p then a else b) other =
      if p then compareOp ints reals a other else compareOp ints reals b other := by split <;> rfl
theorem compareOp_ite_right {p : Prop} [Decidable p] (a b other : Option (SrcValue 𝕜)) :
    compareOp ints reals other (if p then a else b) =
      if p then compareOp ints reals other a else compareOp ints reals other b := by split <;> rfl

end

theorem elementValue_int [RatCast 𝕜] (memory : Memory) (address : ℤ) (width : Width)
    (signed : Bool) :
    elementValue (𝕜 := 𝕜) memory (some (.pointer address (.int width signed))) =
      if address < 0 then none else some (.int (loadInt memory address.toNat width signed)) :=
  read_int memory address width signed
theorem elementValue_float {μ : Type} [MemRead μ 𝕜] (memory : μ) (address : ℤ)
    (format : FloatFormat) : elementValue (𝕜 := 𝕜) memory (some (.pointer address (.float format))) =
      read memory address (.float format) := rfl
theorem elementValue_pointer [RatCast 𝕜] (memory : Memory) (address : ℤ) (target : SrcType) :
    elementValue (𝕜 := 𝕜) memory (some (.pointer address (.pointer target))) =
      if address < 0 then none else some (.pointer (loadNat memory address.toNat 8) target) :=
  read_pointer memory address target
theorem elementValue_bool [RatCast 𝕜] (memory : Memory) (address : ℤ) :
    elementValue (𝕜 := 𝕜) memory (some (.pointer address .bool)) =
      if address < 0 then none else some (.int (loadNat memory address.toNat 1)) :=
  read_bool memory address
theorem elementValue_none {μ : Type} [MemRead μ 𝕜] (memory : μ) :
    elementValue (𝕜 := 𝕜) memory none = none := rfl
theorem elementValue_ite {μ : Type} [MemRead μ 𝕜] (memory : μ) {p : Prop} [Decidable p]
    (a b : Option (SrcValue 𝕜)) : elementValue memory (if p then a else b) =
      if p then elementValue memory a else elementValue memory b := deref_ite memory a b

/-- What `&&` requires, its second operand being read only where the first holds. -/
theorem guarded_and {p q : Prop} : ((p → q) ∧ p) ↔ p ∧ q :=
  ⟨fun ⟨second, first⟩ => ⟨first, second first⟩, fun ⟨first, second⟩ => ⟨fun _ => second, first⟩⟩

/-- C's remainder is 0 exactly for a multiple. -/
theorem tmod_eq_zero_iff_dvd {a b : ℤ} : a.tmod b = 0 ↔ b ∣ a := Int.dvd_iff_tmod_eq_zero.symm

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

/-- One stored element is within `tol` of the specified one relative to the element's scale, or
within `floor`. An element without a scale has only the floor. -/
def ScaledHolds (tol floor : ℚ) (stored exact scale : Option (SrcValue 𝕜)) : Prop :=
  let bound : 𝕜 := (tol : 𝕜) * |(scale.bind SrcValue.toReal?).getD 0| + (floor : 𝕜)
  match exact.bind SrcValue.toReal? with
  | some b => ∃ a, stored.bind SrcValue.toReal? = some a ∧ |a - b| ≤ bound
  | none => SrcValue.Same stored exact ∧ 0 ≤ bound

/-- What `ToleranceHolds` asks of one element whose bound is `bound`. -/
private theorem bounded_element (bound : 𝕜) (stored exact : Option (SrcValue 𝕜)) :
    ((if (exact.bind SrcValue.toReal?).isSome then (stored.bind SrcValue.toReal?).isSome = true
        else SrcValue.Same stored exact) ∧
      |(if (exact.bind SrcValue.toReal?).isSome then (stored.bind SrcValue.toReal?).getD 0 else 0) -
          (if (exact.bind SrcValue.toReal?).isSome then (exact.bind SrcValue.toReal?).getD 0 else 0)| ≤
        bound) ↔
      match exact.bind SrcValue.toReal? with
      | some b => ∃ a, stored.bind SrcValue.toReal? = some a ∧ |a - b| ≤ bound
      | none => SrcValue.Same stored exact ∧ 0 ≤ bound := by
  cases exact.bind SrcValue.toReal? with
  | none => simp [abs]
  | some b => cases stored.bind SrcValue.toReal? <;> simp

omit [LinearOrder 𝕜] in
/-- What `ToleranceHolds` asks of one element of a format without a tolerance. -/
private theorem exact_element (stored exact : Option (SrcValue 𝕜)) :
    ((if (exact.bind SrcValue.toReal?).isSome then (stored.bind SrcValue.toReal?).isSome = true
        else SrcValue.Same stored exact) ∧
      (if (exact.bind SrcValue.toReal?).isSome then (stored.bind SrcValue.toReal?).getD 0 else 0) =
          (if (exact.bind SrcValue.toReal?).isSome then (exact.bind SrcValue.toReal?).getD 0 else 0)) ↔
      match exact.bind SrcValue.toReal? with
      | some b => stored.bind SrcValue.toReal? = some b
      | none => SrcValue.Same stored exact := by
  cases exact.bind SrcValue.toReal? with
  | none => simp
  | some b => cases stored.bind SrcValue.toReal? <;> simp

theorem toleranceHolds_scaled {ι : Type} [Fintype ι] (tol floor : ℚ)
    (stored exact scale : ι → Option (SrcValue 𝕜)) (format : ι → Option FloatFormat) :
    ToleranceHolds (some (.scaled tol floor)) stored exact scale format ↔
      ∀ i, ScaledHolds tol floor (stored i) (exact i) (scale i) := by
  simp only [ToleranceHolds, ← forall_and, bounded_element, ScaledHolds]

/-- One stored element meets the tolerance chosen for the format it is stored in, and is exact in a
format without one. A tolerance over the whole tensor is no choice for a format. -/
def ChoiceHolds (choices : List (FloatFormat × Tolerance)) (format : Option FloatFormat)
    (stored exact scale : Option (SrcValue 𝕜)) : Prop :=
  match format.bind fun format => choices.lookup format with
  | some (.allclose atol rtol) => ElementHolds (some (.allclose atol rtol)) stored exact
  | some (.scaled tol floor) => ScaledHolds tol floor stored exact scale
  | some .intermediate | none =>
    match exact.bind SrcValue.toReal? with
    | some b => stored.bind SrcValue.toReal? = some b
    | none => SrcValue.Same stored exact
  | some _ => False

theorem format_beq (a b : FloatFormat) : (a == b) = decide (a = b) := rfl

theorem toleranceHolds_byFormat {ι : Type} [Fintype ι] (choices : List (FloatFormat × Tolerance))
    (stored exact scale : ι → Option (SrcValue 𝕜)) (format : ι → Option FloatFormat) :
    ToleranceHolds (some (.byFormat choices)) stored exact scale format ↔
      ∀ i, ChoiceHolds choices (format i) (stored i) (exact i) (scale i) := by
  simp only [ToleranceHolds, ← forall_and]
  refine forall_congr' fun i => ?_
  unfold ChoiceHolds
  cases (format i).bind fun format => choices.lookup format with
  | none => exact exact_element _ _
  | some choice =>
    cases choice with
    | allclose atol rtol => exact allclose_element atol rtol _ _
    | scaled tol floor => exact bounded_element _ _ _
    | intermediate => exact exact_element _ _
    | _ => exact iff_of_false And.right id

end AMDGPU.Lowering

/-- Rewrite a lowered specification to arithmetic, unfolding `defs`: the specification and the
binding's variables. A pass takes the layout apart into its views, then computes the views' shapes
and expressions. A pass can expose what an earlier step rewrites, so there are three. -/
syntax "amd_lowered_simp" "[" Lean.Parser.Tactic.simpArg,* "]" (Lean.Parser.Tactic.location)? : tactic

open Spec AMDGPU.Lowering in
macro_rules
  | `(tactic| amd_lowered_simp [$defs,*] $[$loc]?) => `(tactic| iterate 3 (
    -- the views of the layout, and its expressions by their constructors
    try simp (config := { maxSteps := 4000000 }) only [LaunchHolds, ExitHolds, lower,
      expr_sub, expr_div, expr_pow, expr_ofNat,
      expr_getElem_nat, lit_ofNat, TensorLayout.of, TensorLayout.withTolerance,
      TensorLayout.withBuffer, TensorLayout.withAllocation, TensorLayout.withBox,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.filter_cons,
      List.filter_nil, Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true,
      $defs,*] $[$loc]?
    -- shapes, also in the types and instances of the entries, down to
    -- the quantifiers over each dimension and the element of each tensor
    try dsimp (config := { instances := true }) only [shape_dim, shape_scalar, GetElem.getElem, Layout.Expr.ofExtents] $[$loc]?
    try simp (config := { maxSteps := 4000000 }) only [toleranceHolds_none,
      toleranceHolds_intermediate, toleranceHolds_allclose, toleranceHolds_scaled,
      toleranceHolds_byFormat, cast_eq, forall_index_dim, forall_index_scalar, exists_index_dim,
      exists_index_scalar, Index.toInts, inShape_scalar_nil, inShape_scalar_cons,
      inShape_dim_nil, inShape_dim_cons, exists_prop, Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, and_true] $[$loc]?
    try dsimp (config := { instances := true }) only [entry, elementExpr, shape_dim, shape_scalar,
      GetElem.getElem, TensorLayout.of, TensorLayout.withTolerance,
      TensorLayout.withBuffer, TensorLayout.withAllocation, TensorLayout.withBox] $[$loc]?
    -- values of source expressions and stored elements
    try simp (config := { maxSteps := 4000000, decide := true }) only [ElementHolds, ScaledHolds,
      ChoiceHolds, storedFormat, format_beq, decide_true, decide_false,
      storedValue, elementExpr, entry, Option.isSome_some, Option.isSome_none,
      srcValue_real, srcValue_extendedReal, srcValue_upperExtendedReal, srcValue_int, srcValue_nat,
      srcValue_fin, srcValue_bool, srcValue_bits, srcValue_string, absent_real,
      absent_extendedReal, absent_upperExtendedReal, absent_int, absent_nat, absent_fin,
      absent_bool, absent_bits, absent_string, srcValue_none_real, srcValue_some_real, srcValue_none_int, srcValue_some_int,
      absent_none_real, absent_some_real, absent_none_int, absent_some_int, eval, srcVar,
      Binding.ofVars, List.cons_append, List.nil_append, List.lookup, List.append_assoc,
      List.flatMap_cons, List.flatMap_nil, elementVars, dispatchVars, ↓binding_element, text_get, text_ite,
      text_as, text_var, text_zero, text_one, text_two,
      text_three, Option.toList_some,
      Option.toList_none, String.reduceAppend, String.reduceBEq, lit_ofNat, elemType,
      Layout.ElemType.e4m3, Layout.ElemType.bf16, Layout.ElemType.f32, Layout.ElemType.u8,
      Layout.ElemType.u32, Layout.ElemType.u64, Layout.ElemType.i32,
      formatName_fp32, formatName_bf16, formatName_fp16, formatName_e4m3fn, formatName_e4m3fnuz,
      formatName_e5m2, formatName_e5m2fnuz, load_int, load_bool, load_pointer,
      Dispatch.value, Extent.along, deref_pointer, deref_none, deref_ite, same_ite, SrcValue.add, SrcValue.sub, SrcValue.mul,
      SrcValue.toInt, SrcValue.toReal?, intOp, bool_toInt,
      ↓eval_get, elementValue_int, elementValue_float, elementValue_pointer, elementValue_bool,
      elementValue_none, elementValue_ite, ↓eval_ite, choose_none, choose_int, choose_pointer, choose_string, choose_condition,
      compareOp_int, compareOp_pointer_int, compareOp_int_pointer, compareOp_real, compareOp_int_real,
      compareOp_real_int, compareOp_none_left, compareOp_none_right, compareOp_ite_left,
      compareOp_ite_right, Option.bind_eq_bind,
      Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.pure_def,
      SrcType.width?, floatWidth_fp32, floatWidth_bf16, floatWidth_fp16, floatWidth_e4m3fn,
      floatWidth_e4m3fnuz, floatWidth_e5m2, floatWidth_e5m2fnuz, bytes_w8, bytes_w16, bytes_w32,
      bytes_w64, element_not_negative, same_read_int, same_read_bool, same_read_float, read_float_toReal, toReal?_ofReal,
      read_float_eq floatWidth_fp32, read_float_eq floatWidth_bf16, read_float_eq floatWidth_fp16,
      read_float_eq floatWidth_e4m3fn, read_float_eq floatWidth_e4m3fnuz,
      read_float_eq floatWidth_e5m2, read_float_eq floatWidth_e5m2fnuz, same_real_iff, same_int_iff,
      same_string_iff, same_none_iff, same_none_some,
      same_load_float floatWidth_fp32, same_load_float floatWidth_bf16, same_load_float floatWidth_fp16,
      same_load_float floatWidth_e4m3fn, same_load_float floatWidth_e4m3fnuz,
      same_load_float floatWidth_e5m2, same_load_float floatWidth_e5m2fnuz, ite_one_zero_eq_one, ite_one_zero_eq_zero, ite_some_eq_some, Option.some.injEq, ite_bind,
      tmod_eq_zero_iff_dvd, ofNat_eq_natCast, ite_true, ite_false, Bool.false_eq_true,
      Nat.cast_inj, ne_eq, not_not, ite_not, and_true, true_and, Option.getD_some, Option.getD_none,
      implies_true, imp_false, guarded_and, $defs,*] $[$loc]?
    -- the library's pointwise operations at an element of a specification's tensor
    try dsimp (config := { instances := true }) only [instScalarMul, instMulScalar, instDivScalar,
      instAddScalar, instSubScalar, instScalarMulFun, instDivScalarFun, instErfPi, instTrigPi,
      instTranscendentalPi, instOfScientificPi, withScalarRight, withScalarLeft,
      Tensor.instEntrywise, Tensor.instEntrywiseForallFin, Tensor.relu, Tensor.clamp,
      Tensor.clamp_min, Tensor.clamp_max, Tensor.sign, Tensor.softplus, Tensor.rsqrt,
      Tensor.sigmoid, Tensor.silu, Tensor.gelu_tanh, Tensor.gelu, id] $[$loc]?))
