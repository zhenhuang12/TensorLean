import AMDGPU.Lowering.Shared.DivmodSpec
import Spec.TensorOps.Tensor
import Spec.SpecDefinition
import Mathlib.Algebra.Order.Ring.Rat

/-!
Expected behaviour of layouts, written from their meaning without importing proofs: the element
types, the source expressions, tensor shapes and entries, tolerances, and what each form of the
layout notation says about where a tensor is.
-/

namespace AMDGPU.Shared

open Spec Spec.Tensor Layout Spec.Numerics

/-! ### Element types and expressions -/

/-- The element types a pointer can be read as, by name. Any other name is rejected. -/
def ElemTypesExpected : Prop :=
  ElemType.ofName? "e4m3" = some (.float .e4m3fn) ∧ ElemType.ofName? "bf16" = some (.float .bf16) ∧
  ElemType.ofName? "f32" = some (.float .fp32) ∧ ElemType.ofName? "u8" = some (.int 8 false) ∧
  ElemType.ofName? "u32" = some (.int 32 false) ∧ ElemType.ofName? "u64" = some (.int 64 false) ∧
  ElemType.ofName? "i32" = some (.int 32 true) ∧
  ∀ name, name ∉ ["e4m3", "bf16", "f32", "u8", "u32", "u64", "i32"] → ElemType.ofName? name = none

/-- Arithmetic on expressions has the integer meaning of the operator written. -/
def ExprArithmeticExpected : Prop :=
  ∀ (value : String → ℤ) (a b : Expr) (k : ℕ),
    intValue value (a + b) = intValue value a + intValue value b ∧
    intValue value (a - b) = intValue value a - intValue value b ∧
    intValue value (a * b) = intValue value a * intValue value b ∧
    intValue value (a / b) = (intValue value a).tdiv (intValue value b) ∧
    intValue value (a % b) = (intValue value a).tmod (intValue value b) ∧
    intValue value (a ^ b : Expr) = intValue value a ^ (intValue value b).toNat ∧
    intValue value (k : Expr) = k ∧ intValue value (5 : Expr) = 5 ∧
    a[b] = .get a b ∧ a[k] = .get a (k : Expr)

/-- An expression prints as C source. A binding finds `layout_X.stride[0]` by this text. -/
def ExprTextExpected : Prop :=
  ∀ (a b c : Expr) (name : String) (k : ℤ),
    let text := Expr.toString
    text (.var name) = name ∧ text (.lit k) = toString k ∧
    text (.get a b) = text a ++ "[" ++ text b ++ "]" ∧
    text (.add a b) = "(" ++ text a ++ " + " ++ text b ++ ")" ∧
    text (.sub a b) = "(" ++ text a ++ " - " ++ text b ++ ")" ∧
    text (.mul a b) = text a ++ " * " ++ text b ∧ text (.div a b) = text a ++ " / " ++ text b ∧
    text (.mod a b) = text a ++ " % " ++ text b ∧
    text (.ite a b c) = "(" ++ text a ++ " ? " ++ text b ++ " : " ++ text c ++ ")" ∧
    text (.lt a b) = text a ++ " < " ++ text b ∧ text (.le a b) = text a ++ " <= " ++ text b ∧
    text (.eq a b) = text a ++ " == " ++ text b ∧ text (.ne a b) = text a ++ " != " ++ text b ∧
    text (.and a b) = "(" ++ text a ++ " && " ++ text b ++ ")" ∧
    text (.or a b) = "(" ++ text a ++ " || " ++ text b ++ ")" ∧ text (.not a) = "!" ++ text a ∧
    text (.pow a b) = text a ++ " ** " ++ text b ∧ text (.as .bf16 a) = "as(" ++ text a ++ ")" ∧
    toString a = text a

/-- The fields of a `FastDivmod` named `x`. -/
def fastDivmodFields (divisor multiplier shift : ℕ) : String → ℤ
  | "x.divisor" => divisor
  | "x.multiplier" => multiplier
  | "x.shift_right" => shift
  | _ => 0

/-- The condition holds for exactly the fields `find_divisor` sets: none for a divisor of at most 1,
otherwise `shift = ⌈log2 divisor⌉ - 1` and `multiplier = ⌈2 ^ (32 + shift) / divisor⌉`. -/
def FastDivmodFieldsExpected : Prop :=
  ∀ divisor multiplier shift : ℕ,
    Holds (fastDivmodFields divisor multiplier shift) (Expr.fastDivmod (.var "x")) ↔
      if divisor ≤ 1 then multiplier = 0 ∧ shift = 0
      else 2 ^ shift < divisor ∧ divisor ≤ 2 ^ (shift + 1) ∧
        multiplier = (2 ^ (32 + shift) + divisor - 1) / divisor

/-- With those fields the kernel's multiply and shift is the quotient of every nonnegative `int`. -/
def FastDivmodQuotientExpected : Prop :=
  ∀ divisor multiplier shift n : ℕ, 1 < divisor → n < 2 ^ 31 →
    Holds (fastDivmodFields divisor multiplier shift) (Expr.fastDivmod (.var "x")) →
    n * multiplier / 2 ^ 32 / 2 ^ shift = n / divisor

/-! ### Shapes and entries -/

/-- A shape is read off a tensor's type, also when a dimension depends on an earlier index. -/
def ShapeExpected : Prop :=
  (∀ m n : ℕ, HasShape.shape (Tensor ℚ [m, n]) = .dim m fun _ => .dim n fun _ => .scalar) ∧
  (∀ (g : ℕ) (rows : Fin g → ℕ),
    HasShape.shape ((i : Fin g) → Tensor ℚ [rows i]) = .dim g fun i => .dim (rows i) fun _ => .scalar) ∧
  HasShape.shape ℚ = .scalar ∧
  ∀ m n : ℕ, (Shape.dim m fun _ => .dim n fun _ => .scalar).Tensor ℚ = Tensor ℚ [m, n]

/-- The entries of an optional tensor are all absent, or are the tensor's. -/
def OptionalEntriesExpected : Prop :=
  ∀ (m n : ℕ) (x : Tensor ℚ [m, n]) (i : Fin m) (j : Fin n),
    (none : Option (Tensor ℚ [m, n])).entries i j = none ∧ (some x).entries i j = some (x i j)

/-- Each type of entry is recorded as itself, and recording it loses no value. -/
def EntryTypesExpected : Prop :=
  HasSpecEntryType.specEntryType (α := ℚ) = .real ∧
  HasSpecEntryType.specEntryType (α := WithBot ℚ) = .extendedReal ∧
  HasSpecEntryType.specEntryType (α := WithTop ℚ) = .upperExtendedReal ∧
  HasSpecEntryType.specEntryType (α := ℤ) = .integer ∧
  HasSpecEntryType.specEntryType (α := ℕ) = .natural ∧
  (∀ n, HasSpecEntryType.specEntryType (α := Fin n) = .index n) ∧
  HasSpecEntryType.specEntryType (α := Bool) = .boolean ∧
  (∀ n, HasSpecEntryType.specEntryType (α := BitVec n) = .bits n) ∧
  HasSpecEntryType.specEntryType (α := String) = .string ∧
  HasSpecEntryType.specEntryType (α := Option ℤ) = .optional .integer ∧
  SpecEntryType.real.type ℚ = ℚ ∧ SpecEntryType.extendedReal.type ℚ = WithBot ℚ ∧
  SpecEntryType.upperExtendedReal.type ℚ = WithTop ℚ ∧ SpecEntryType.integer.type ℚ = ℤ ∧
  SpecEntryType.natural.type ℚ = ℕ ∧ (∀ n, (SpecEntryType.index n).type ℚ = Fin n) ∧
  SpecEntryType.boolean.type ℚ = Bool ∧ (∀ n, (SpecEntryType.bits n).type ℚ = BitVec n) ∧
  SpecEntryType.string.type ℚ = String ∧ (SpecEntryType.optional .integer).type ℚ = Option ℤ

/-! ### Tolerances -/

/-- Equal elements meet a tolerance when no parameter is negative. A choice by format must compare
element by element. -/
def ToleranceMetExpected : Prop :=
  ∀ (a b : ℚ) (format : FloatFormat),
    ((Tolerance.allclose a b).MetByEqual = true ↔ 0 ≤ a ∧ 0 ≤ b) ∧
    ((Tolerance.relMax a b).MetByEqual = true ↔ 0 ≤ a ∧ 0 ≤ b) ∧
    ((Tolerance.calcDiff a).MetByEqual = true ↔ 0 ≤ a) ∧
    ((Tolerance.scaled a b).MetByEqual = true ↔ 0 ≤ a ∧ 0 ≤ b) ∧
    Tolerance.intermediate.MetByEqual = true ∧
    ((Tolerance.byFormat [(format, .allclose a b), (format, .intermediate)]).MetByEqual = true ↔
      0 ≤ a ∧ 0 ≤ b) ∧
    (Tolerance.byFormat [(format, .scaled a b)]).MetByEqual =
      (Tolerance.scaled a b).elementMetByEqual ∧
    (Tolerance.byFormat [(format, .calcDiff a)]).MetByEqual = false ∧
    (Tolerance.byFormat [(format, .relMax a b)]).MetByEqual = false ∧
    (Tolerance.byFormat [(format, .byFormat [])]).MetByEqual = false

/-! ### The notation -/

structure ExampleState (m n : ℕ) where
  acc : Tensor ℚ [m, n]

structure ExampleIn (m n : ℕ) where
  x : Tensor ℚ [m, n]
  v : Tensor ℚ [n]
  eps : ℚ
  bias : Option (Tensor ℚ [n])

structure ExampleOut (m n : ℕ) where
  y : Tensor ℚ [m, n]
  w : Tensor ℚ [n]
  total : ℚ

abbrev ExampleOutcome (m n : ℕ) := Outcome (ExampleState m n) (ExampleIn m n) (ExampleOut m n)

abbrev matrix (m n : ℕ) : Shape := .dim m fun _ => .dim n fun _ => .scalar
abbrev row (n : ℕ) : Shape := .dim n fun _ => .scalar

/-- `i * stride + j`. -/
def rowMajor {m n : ℕ} (i : Fin m) (j : Fin n) : Expr :=
  .add (.mul (.lit (i : ℕ)) (.var "stride")) (.lit (j : ℕ))

/-- An input view reads the state before the launch and the inputs. A bare variable that points to a
tensor also names its buffer. A scalar argument has no place in memory. -/
def InputEntriesExpected : Prop :=
  ∀ m n : ℕ,
    (with (X_ptr, V, stride, eps, params)
      [ { tensor := input.x[i, j] var := X_ptr layout := i * stride + j },
        { tensor := state.acc[i, j] var := params.acc layout := i * stride + j },
        { tensor := input.v[j] var := V[j] layout := j },
        { tensor := input.eps var := eps },
        { tensor := input.eps var := X_ptr layout := 0 },
        { tensor := input.v[_] var := eps },
        { tensor := input.x[_, _] var := eps },
        { tensor := input.bias.entries[j] var := X_ptr
          layout := if stride > 0 ∧ ¬ eps = 1 then j else 0 } ] :
      Option (List (TensorLayout (ExampleState m n × ExampleIn m n)))) =
    some [
      { shape := matrix m n, tensor := fun v => v.2.x, var := fun _ _ => .var "X_ptr"
        f_layout := some rowMajor, buffer := some "X_ptr" },
      { shape := matrix m n, tensor := fun v => v.1.acc, var := fun _ _ => .var "params.acc"
        f_layout := some rowMajor, buffer := some "params.acc" },
      { shape := row n, tensor := fun v => v.2.v, var := fun j => .get (.var "V") (.lit (j : ℕ))
        f_layout := some fun j => .lit (j : ℕ) },
      { shape := .scalar, tensor := fun v => v.2.eps, var := .var "eps", f_layout := none },
      { shape := .scalar, tensor := fun v => v.2.eps, var := .var "X_ptr"
        f_layout := some (.lit 0), buffer := some "X_ptr" },
      { shape := row n, tensor := fun v => v.2.v, var := fun _ => .var "eps", f_layout := none },
      { shape := matrix m n, tensor := fun v => v.2.x, var := fun _ _ => .var "eps"
        f_layout := none },
      { shape := row n, α := Option ℚ, tensor := fun v j => v.2.bias.map (· j)
        var := fun _ => .var "X_ptr", buffer := some "X_ptr"
        f_layout := some fun j => .ite
          (.and (.lt (.lit 0) (.var "stride")) (.not (.eq (.var "eps") (.lit 1))))
          (.lit (j : ℕ)) (.lit 0) } ]

/-- An output view reads the state after the launch and the outputs. A tolerance pair is
`allclose atol rtol`. A scale may read the state before the launch by `old`. -/
def OutputEntriesExpected : Prop :=
  ∀ m n : ℕ,
    (with (Y_ptr, D, stride)
      [ { tensor := output.y[i, j] tolerance := (1, 2) var := Y_ptr layout := i * stride + j },
        { tensor := state.acc[i, j] var := Y_ptr layout := i * stride + j },
        { tensor := output.total tolerance := (.calcDiff 3) var := Y_ptr layout := 0 },
        { tensor := output.w[j] tolerance := (1, 2) var := D[j] },
        { tensor := output.y[i, j] tolerance := (.scaled 4 5) scale := (old(state).acc)[i, j]
          var := Y_ptr layout := i * stride + j },
        { tensor := output.w[j] tolerance := (.scaled 4 5) scale := (input.v)[j]
          var := Y_ptr layout := j } ] :
      Option (List (TensorLayout (ExampleOutcome m n)))) =
    some [
      { shape := matrix m n, tensor := fun v => v.output.y, var := fun _ _ => .var "Y_ptr"
        f_layout := some rowMajor, buffer := some "Y_ptr", tolerance := some (.allclose 1 2) },
      { shape := matrix m n, tensor := fun v => v.state.acc, var := fun _ _ => .var "Y_ptr"
        f_layout := some rowMajor, buffer := some "Y_ptr" },
      { shape := .scalar, tensor := fun v => v.output.total, var := .var "Y_ptr"
        f_layout := some (.lit 0), buffer := some "Y_ptr", tolerance := some (.calcDiff 3) },
      { shape := row n, tensor := fun v => v.output.w
        var := fun j => .get (.var "D") (.lit (j : ℕ)), f_layout := none
        tolerance := some (.allclose 1 2) },
      { shape := matrix m n, tensor := fun v => v.output.y, var := fun _ _ => .var "Y_ptr"
        f_layout := some rowMajor, buffer := some "Y_ptr", tolerance := some (.scaled 4 5)
        scale := some fun v => v.oldState.acc },
      { shape := row n, tensor := fun v => v.output.w, var := fun _ => .var "Y_ptr"
        f_layout := some fun j => .lit (j : ℕ), buffer := some "Y_ptr"
        tolerance := some (.scaled 4 5), scale := some fun v => v.input.v } ]

/-- `allocated := n` gives the pointer and the count of elements the host allocated. -/
def AllocatedEntriesExpected : Prop :=
  ∀ m n : ℕ,
    (with (P, count, stride)
      [ { tensor := output.y[i, j] var := P allocated := count layout := i * stride + j },
        { tensor := output.y[i, j] tolerance := (1, 2) var := P allocated := count
          layout := i * stride + j },
        { tensor := output.y[i, j] tolerance := (.scaled 4 5) scale := (input.x)[i, j] var := P
          allocated := count layout := i * stride + j } ] :
      Option (List (TensorLayout (ExampleOutcome m n)))) =
    let plain : TensorLayout (ExampleOutcome m n) :=
      { shape := matrix m n, tensor := fun v => v.output.y, var := fun _ _ => .var "P"
        f_layout := some rowMajor, allocated := some (.var "P", .var "count") }
    some [plain, { plain with tolerance := some (.allclose 1 2) },
      { shape := matrix m n, tensor := fun v => v.output.y, var := fun _ _ => .var "P"
        f_layout := some rowMajor, allocated := some (.var "P", .var "count")
        tolerance := some (.scaled 4 5), scale := some fun v => v.input.x }]

/-- A copied tensor lists its box, extents and swizzle in the order written. -/
def BoxEntriesExpected : Prop :=
  ∀ m n : ℕ,
    (with (map, rows, stride)
      [ { tensor := output.y[i, j] var := map box := (64, rows) extent := (stride, 7) swizzle := 128
          layout := i * stride + j },
        { tensor := output.y[i, j] var := map box := (64, rows) swizzle := 128
          layout := i * stride + j },
        { tensor := output.y[i, j] tolerance := (.calcDiff 3) var := map box := (64, rows)
          extent := (stride, 7) swizzle := 128 layout := i * stride + j },
        { tensor := output.y[i, j] tolerance := (.scaled 4 5) scale := (input.x)[i, j] var := map
          box := (64, rows) swizzle := 128 layout := i * stride + j },
        { tensor := output.y[i, j] tolerance := (.scaled 4 5) scale := (input.x)[i, j] var := map
          box := (64, rows) extent := (stride, 7) swizzle := 128 layout := i * stride + j } ] :
      Option (List (TensorLayout (ExampleOutcome m n)))) =
    let plain : TensorLayout (ExampleOutcome m n) :=
      { shape := matrix m n, tensor := fun v => v.output.y, var := fun _ _ => .var "map"
        f_layout := some rowMajor, box := some [.lit 64, .var "rows"], swizzle := some (.lit 128) }
    let scaled : TensorLayout (ExampleOutcome m n) :=
      { shape := matrix m n, tensor := fun v => v.output.y, var := fun _ _ => .var "map"
        f_layout := some rowMajor, box := some [.lit 64, .var "rows"], swizzle := some (.lit 128)
        tolerance := some (.scaled 4 5), scale := some fun v => v.input.x, buffer := some "map" }
    let extent := some [Expr.var "stride", .lit 7]
    some [{ plain with extent }, plain,
      { plain with extent, tolerance := some (.calcDiff 3), buffer := some "map" },
      scaled, { scaled with extent }]

/-- Three conditions that must be true at launch. -/
def launchView (conditions : Fin 3 → Expr) : TensorLayout (Unit × Unit) :=
  { shape := row 3, tensor := fun _ _ => true, var := conditions, f_layout := none }

/-- Launch extents are conditions on the launch's own variables, in the order x, y, z. -/
def LaunchEntriesExpected : Prop :=
  ∃ grid block cluster : Fin 3 → Expr,
    (with (rows, columns)
      [{ grid := (rows, 2, 3) }, { block := (columns, 5, 6) }, { cluster := (7, rows, 9) }] :
      Option (List (TensorLayout (Unit × Unit)))) =
        some [launchView grid, launchView block, launchView cluster] ∧
    grid 0 = .eq (.var "gridDim.x") (.var "rows") ∧ grid 1 = .eq (.var "gridDim.y") (.lit 2) ∧
    grid 2 = .eq (.var "gridDim.z") (.lit 3) ∧
    block 0 = .eq (.var "blockDim.x") (.var "columns") ∧
    block 1 = .eq (.var "blockDim.y") (.lit 5) ∧ block 2 = .eq (.var "blockDim.z") (.lit 6) ∧
    cluster 0 = .eq (.var "clusterDim.x") (.lit 7) ∧
    cluster 1 = .eq (.var "clusterDim.y") (.var "rows") ∧
    cluster 2 = .eq (.var "clusterDim.z") (.lit 9)

/-- A condition is a truth required at every index it quantifies. A workspace cell has a place and
no value. A tensor map stated alone has no element. -/
def ConditionEntriesExpected : Prop :=
  ∀ n : ℕ,
    (with (a, b, sem, map)
      [ { holds := a ≤ b ∨ a ≠ 0 },
        { holds := ∀ j : Fin n, 0 < a[(j : Layout.Expr)] },
        { workspace := sem[2] },
        { workspace := ∀ j : Fin n, sem[(j : Layout.Expr)] },
        { tmap := map box := (b, 1) extent := (a, 2) swizzle := 0 },
        { tmap := map box := (b, 1) swizzle := 0 } ] : Option (List (TensorLayout (Unit × Unit)))) =
    some [
      { shape := .scalar, tensor := fun _ => true, f_layout := none
        var := .or (.le (.var "a") (.var "b")) (.ne (.var "a") (.lit 0)) },
      { shape := row n, tensor := fun _ _ => true, f_layout := none
        var := fun j => .lt (.lit 0) (.get (.var "a") (.lit (j : ℕ))) },
      { shape := .scalar, tensor := fun _ => true, var := .var "sem", f_layout := some (.lit 2)
        workspace := true },
      { shape := row n, tensor := fun _ _ => true, var := fun _ => .var "sem"
        f_layout := some fun j => .lit (j : ℕ), workspace := true },
      { shape := .scalar, α := Option Bool, tensor := fun _ => none, var := .var "map"
        f_layout := none, box := some [.var "b", .lit 1], extent := some [.var "a", .lit 2]
        swizzle := some (.lit 0) },
      { shape := .scalar, α := Option Bool, tensor := fun _ => none, var := .var "map"
        f_layout := none, box := some [.var "b", .lit 1], swizzle := some (.lit 0) } ] ∧
    ({ holds := ∀ j k : Fin n, Expr.ne (j : Expr) (k : Expr) } : TensorLayout (Unit × Unit)) =
      { shape := matrix n n, tensor := fun _ _ _ => true, f_layout := none
        var := fun j k => .ne (.lit (j : ℕ)) (.lit (k : ℕ)) }

/-- Each comparison between two different variables, as a condition and within an `if`. `≥` and `>` are
`≤` and `<` with their sides exchanged. -/
def ComparisonEntriesExpected : Prop :=
  let condition (var : Expr) : TensorLayout (Unit × Unit) :=
    { shape := .scalar, tensor := fun _ => true, var, f_layout := none }
  let a := Expr.var "a"
  let b := Expr.var "b"
  (with (a, b)
    [ { holds := a < b }, { holds := a > b }, { holds := a ≤ b }, { holds := a ≥ b },
      { holds := a = b }, { holds := a ≠ b }, { holds := (if a ≥ b then a else b) = 7 } ] :
    Option (List (TensorLayout (Unit × Unit)))) =
  some [condition (.lt a b), condition (.lt b a), condition (.le a b), condition (.le b a),
    condition (.eq a b), condition (.ne a b), condition (.eq (.ite (.le b a) a b) (.lit 7))] ∧
  ∀ value : String → ℤ, intValue value (.le b a) = if value "a" ≥ value "b" then 1 else 0

/-- `as(p, t)` changes the element type a pointer is read as. `trigger` changes nothing. -/
def ReadAsExpected : Prop :=
  (∀ p : Expr, as(p, e4m3) = Expr.as (.float .e4m3fn) p ∧ as(p, bf16) = Expr.as (.float .bf16) p ∧
    as(p, f32) = Expr.as (.float .fp32) p ∧ as(p, u8) = Expr.as (.int 8 false) p ∧
    as(p, u32) = Expr.as (.int 32 false) p ∧ as(p, u64) = Expr.as (.int 64 false) p ∧
    as(p, i32) = Expr.as (.int 32 true) p) ∧
  ∀ x : ℚ, trigger x = x

/-- Each modifier sets only its own fields. -/
def ModifiersExpected : Prop :=
  ∀ (view : TensorLayout Unit) (name : String) (base count : Expr) (tolerance : Tolerance)
    (box extent : List Expr) (swizzle : Expr),
    view.withBuffer name = { view with buffer := some name } ∧
    view.withAllocation base count = { view with allocated := some (base, count) } ∧
    view.withTolerance tolerance = { view with tolerance := some tolerance } ∧
    view.withBox box swizzle (some extent) =
      { view with box := some box, swizzle := some swizzle, extent := some extent }

/-- A layout that lists nothing has no inputs and no outputs. -/
def LayoutDefaultsExpected : Prop :=
  ∀ In Out State : Type, ({} : Layout State In Out).inputs = [] ∧
    ({} : Layout State In Out).outputs = []

end AMDGPU.Shared
