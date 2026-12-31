import AMDGPU.Lowering.Launch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Rat.Cast.Defs
import Spec.Lowering.Layout

/-!
Where the tensors of a specification are in an AMDGPU launch. For each index `i` of a view

```
memory[⟪var[i] + f_layout[i]⟫] = tensor[i]      ⟪var[i]⟫ = tensor[i]
```

`⟪e⟫` is a source expression's value by C's rules. Memory is read in one of two ways. The bytes of
`Memory` are what the hardware leaves. `ExactMemory` also knows the exact real a float store
computed before rounding, for claims about the exact arithmetic of a kernel.
-/

namespace AMDGPU.Lowering

open Spec Spec.Numerics

/-- `-∞`, a real or `+∞`. -/
abbrev ExtReal (𝕜 : Type) := WithBot (WithTop 𝕜)

variable {𝕜 : Type}

def ExtReal.ofReal (x : 𝕜) : ExtReal 𝕜 := ((x : WithTop 𝕜) : WithBot (WithTop 𝕜))

def ExtReal.toReal? : ExtReal 𝕜 → Option 𝕜
  | some (some x) => some x
  | _ => none

/-! ### Stored values -/

/-- The value of a code of `format`. A NaN has none. Both zeros are zero. -/
def floatValue (format : FloatFormat) (code : ℕ) : Option (ExtReal ℚ) :=
  let mantissa := code % 2 ^ format.mbits
  let exponent := code / 2 ^ format.mbits % 2 ^ format.ebits
  let negative := code / 2 ^ (format.mbits + format.ebits) % 2 = 1
  let top := exponent = 2 ^ format.ebits - 1
  let magnitude : ℚ :=
    if exponent = 0 then mantissa * (2 : ℚ) ^ (1 - (format.bias : ℤ) - format.mbits)
    else (2 ^ format.mbits + mantissa) * (2 : ℚ) ^ ((exponent : ℤ) - format.bias - format.mbits)
  let finite := some (ExtReal.ofReal (if negative then -magnitude else magnitude))
  match format.nonFinite with
  | .ieee => if top then if mantissa = 0 then some (if negative then ⊥ else ⊤) else none else finite
  | .fn => if top ∧ mantissa = 2 ^ format.mbits - 1 then none else finite
  | .fnuz => if negative ∧ exponent = 0 ∧ mantissa = 0 then none else finite
  | .none => finite

/-- A rational value in the specification's field. -/
def ExtReal.cast [RatCast 𝕜] (x : ExtReal ℚ) : ExtReal 𝕜 :=
  WithBot.map (WithTop.map fun q : ℚ => (q : 𝕜)) x

/-- `count` bytes from `address`, little-endian. -/
def loadNat (memory : Memory) (address count : ℕ) : ℕ :=
  (List.range count).foldr (fun k value => (memory (address + k)).toNat + 256 * value) 0

/-- A value as the source sees it. -/
inductive SrcValue (𝕜 : Type) where
  | int (value : ℤ)
  | real (value : ExtReal 𝕜)
  | pointer (address : ℤ) (target : SrcType)
  | str (name : String)

/-- The value of type `type` with the code `code`. -/
def SrcType.decode [RatCast 𝕜] : SrcType → ℕ → Option (SrcValue 𝕜)
  | .float format, code => (floatValue format code).map fun value => .real value.cast
  | .int width true, code =>
    some (.int (if code < 2 ^ (width.bits - 1) then code else (code : ℤ) - 2 ^ width.bits))
  | .int _ false, code => some (.int code)
  | .bool, code => some (.int code)
  | .pointer target, code => some (.pointer code target)

class MemRead (μ 𝕜 : Type) where
  /-- the value of a type at a byte address -/
  load : μ → ℕ → SrcType → Option (SrcValue 𝕜)

instance [RatCast 𝕜] : MemRead Memory 𝕜 where
  load memory address type := type.width?.bind fun width =>
    type.decode (loadNat memory address width.bytes)

/-- Memory in which a float store may leave its exact value, with its format, by address. -/
structure ExactMemory (𝕜 : Type) where
  bytes : Memory
  exact : ℕ → Option (FloatFormat × ExtReal 𝕜)

instance [RatCast 𝕜] : MemRead (ExactMemory 𝕜) 𝕜 where
  load memory address
    | .float format => match memory.exact address with
      | some (stored, value) => if stored = format then some (.real value) else none
      | none => MemRead.load memory.bytes address (.float format)
    | type => MemRead.load memory.bytes address type

def read {μ : Type} [MemRead μ 𝕜] (memory : μ) (address : ℤ) (type : SrcType) :
    Option (SrcValue 𝕜) :=
  if address < 0 then none else MemRead.load memory address.toNat type

/-- The element a pointer points to. -/
def deref {μ : Type} [MemRead μ 𝕜] (memory : μ) : Option (SrcValue 𝕜) → Option (SrcValue 𝕜)
  | some (.pointer address target) => read memory address target
  | _ => none

/-! ### Source arithmetic -/

namespace SrcValue

/-- A pointer moves by elements. -/
def add : SrcValue 𝕜 → SrcValue 𝕜 → Option (SrcValue 𝕜)
  | .int a, .int b => some (.int (a + b))
  | .pointer a target, .int k | .int k, .pointer a target =>
    target.width?.map fun width => .pointer (a + k * width.bytes) target
  | _, _ => none

def sub : SrcValue 𝕜 → SrcValue 𝕜 → Option (SrcValue 𝕜)
  | .int a, .int b => some (.int (a - b))
  | .pointer a target, .int k =>
    target.width?.map fun width => .pointer (a - k * width.bytes) target
  | _, _ => none

/-- An integer, or a pointer's address. -/
def toInt : SrcValue 𝕜 → Option ℤ
  | .int value | .pointer value _ => some value
  | .real _ | .str _ => none

/-- An integer or a finite real, as a real. -/
def toReal? [IntCast 𝕜] : SrcValue 𝕜 → Option 𝕜
  | .real value => value.toReal?
  | .int value => some (value : 𝕜)
  | .pointer _ _ | .str _ => none

def mul [IntCast 𝕜] [Mul 𝕜] : SrcValue 𝕜 → SrcValue 𝕜 → Option (SrcValue 𝕜)
  | .int a, .int b => some (.int (a * b))
  | a, b => do return .real (.ofReal ((← a.toReal?) * (← b.toReal?)))

/-- The same number: equal, or an integer and the real of its value. -/
def Same [IntCast 𝕜] : Option (SrcValue 𝕜) → Option (SrcValue 𝕜) → Prop
  | some (.int k), some (.real r) | some (.real r), some (.int k) => r = .ofReal (k : 𝕜)
  | a, b => a = b

end SrcValue

def intOp (op : ℤ → ℤ → ℤ) (a b : Option (SrcValue 𝕜)) : Option (SrcValue 𝕜) := do
  return .int (op (← (← a).toInt) (← (← b).toInt))

/-- A comparison of integers, or else of finite reals. -/
def compareOp [IntCast 𝕜] (ints : ℤ → ℤ → Bool) (reals : 𝕜 → 𝕜 → Bool)
    (a b : Option (SrcValue 𝕜)) : Option (SrcValue 𝕜) :=
  match intOp (fun x y => (ints x y).toInt) a b with
  | some value => some value
  | none => do return .int (reals (← (← a).toReal?) (← (← b).toReal?)).toInt

/-- The type an element type reads a place as. -/
def elemType : Layout.ElemType → Option SrcType
  | .float format => some (.float format)
  | .int 8 signed => some (.int .w8 signed)
  | .int 16 signed => some (.int .w16 signed)
  | .int 32 signed => some (.int .w32 signed)
  | .int 64 signed => some (.int .w64 signed)
  | .int _ _ => none

def Dispatch.value (L : Dispatch) : DispatchVar → ℤ
  | .groups axis => L.groups.along axis
  | .groupSize axis => L.groupSize.along axis
  | .dispatchId => L.dispatchId.toNat

section
variable [Field 𝕜] (binding : Binding) (L : Dispatch)

/-- A source variable's value in the launch. Arguments are read from the kernarg segment. -/
def srcVar (srcName : String) : Option (SrcValue 𝕜) :=
  match binding srcName with
  | some (.kernarg offset type) => MemRead.load L.kernarg offset type
  | some (.dispatch var) => some (.int (L.value var))
  | some (.compileTime value) => some (.int value)
  | some (.compileTimeReal value) => some (.real (.ofReal (value : 𝕜)))
  | some (.compileTimeString name) => some (.str name)
  | none => none

variable [LinearOrder 𝕜] {μ : Type} [MemRead μ 𝕜] (memory : μ)

/-- `⟪e⟫`. Division truncates and has no value for a zero divisor. `&&`, `||` and `?:` evaluate only
the operands C does. An optional argument the kernel was compiled without is a false condition. -/
def eval : Layout.Expr → Option (SrcValue 𝕜)
  | .var srcName => srcVar binding L srcName
  | .lit k => some (.int k)
  | .get a i =>
    let srcName := (Layout.Expr.get a i).toString
    if (binding srcName).isSome then srcVar binding L srcName
    else deref memory (do (← eval a).add (← eval i))
  | .add a b => do (← eval a).add (← eval b)
  | .sub a b => do (← eval a).sub (← eval b)
  | .mul a b => do (← eval a).mul (← eval b)
  | .div a b => if (eval b).bind (·.toInt) = some 0 then none else intOp Int.tdiv (eval a) (eval b)
  | .mod a b => if (eval b).bind (·.toInt) = some 0 then none else intOp Int.tmod (eval a) (eval b)
  | .ite c a b =>
    match eval c with
    | none => eval b
    | some (.str name) => if name.isEmpty then eval b else eval a
    | some value => do if (← value.toInt) ≠ 0 then eval a else eval b
  | .lt a b => compareOp (fun x y => x < y) (fun x y => x < y) (eval a) (eval b)
  | .le a b => compareOp (fun x y => x ≤ y) (fun x y => x ≤ y) (eval a) (eval b)
  | .eq a b => intOp (fun x y => if x = y then 1 else 0) (eval a) (eval b)
  | .ne a b => intOp (fun x y => if x ≠ y then 1 else 0) (eval a) (eval b)
  | .and a b => do
    if (← (← eval a).toInt) = 0 then return .int 0
    return .int (if (← (← eval b).toInt) ≠ 0 then 1 else 0)
  | .or a b => do
    if (← (← eval a).toInt) ≠ 0 then return .int 1
    return .int (if (← (← eval b).toInt) ≠ 0 then 1 else 0)
  | .not a => do return .int (if (← (← eval a).toInt) = 0 then 1 else 0)
  | .pow a b => do
    let base ← (← eval a).toInt
    let exponent ← (← eval b).toInt
    if 0 ≤ exponent then return .int (base ^ exponent.toNat)
    return .real (.ofReal (((base : ℚ) ^ exponent : ℚ) : 𝕜))
  | .as target p => do
    let .pointer address _ ← eval p | none
    return .pointer address (← elemType target)

/-- The cells evaluating an expression loads, with their widths. -/
def cellsRead : Layout.Expr → List (ℤ × Width)
  | .var _ | .lit _ => []
  | .get a i =>
    if (binding (Layout.Expr.get a i).toString).isSome then [] else
    cellsRead a ++ cellsRead i ++
      match (do (← eval (𝕜 := 𝕜) binding L memory a).add (← eval (𝕜 := 𝕜) binding L memory i) :
          Option (SrcValue 𝕜)) with
      | some (.pointer address target) => (target.width?.map (address, ·)).toList
      | _ => []
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .le a b | .eq a b | .ne a b
  | .pow a b => cellsRead a ++ cellsRead b
  | .as _ p | .not p => cellsRead p
  | .ite c a b =>
    cellsRead c ++ match eval (𝕜 := 𝕜) binding L memory c with
      | none => cellsRead b
      | some (.str name) => if name.isEmpty then cellsRead b else cellsRead a
      | some value => match value.toInt with
        | some z => if z ≠ 0 then cellsRead a else cellsRead b
        | none => []
  | .and a b =>
    cellsRead a ++ match (eval (𝕜 := 𝕜) binding L memory a).bind (·.toInt) with
      | some z => if z = 0 then [] else cellsRead b
      | none => []
  | .or a b =>
    cellsRead a ++ match (eval (𝕜 := 𝕜) binding L memory a).bind (·.toInt) with
      | some z => if z ≠ 0 then [] else cellsRead b
      | none => []

end

/-! ### Entries of a specification -/

/-- The value of a specification's entry. An optional entry not given has none. -/
def entryValue : (type : SpecEntryType) → type.type 𝕜 → Option (SrcValue 𝕜)
  | .real, entry => some (.real (.ofReal (id (α := 𝕜) entry)))
  | .extendedReal, entry =>
    some (.real (WithBot.map (fun x : 𝕜 => (x : WithTop 𝕜)) (id (α := WithBot 𝕜) entry)))
  | .upperExtendedReal, entry => some (.real (WithBot.some (id (α := WithTop 𝕜) entry)))
  | .integer, entry => some (.int (id (α := ℤ) entry))
  | .natural, entry => some (.int (Int.ofNat entry))
  | .index size, entry => some (.int (Int.ofNat (@Fin.val size entry)))
  | .boolean, entry => some (.int (cond entry 1 0))
  | .bits width, entry => some (.int (Int.ofNat (@BitVec.toNat width entry)))
  | .string, entry => some (.str (id (α := String) entry))
  | .optional inner, entry => Option.bind (α := inner.type 𝕜) entry (entryValue inner)

open Classical in
/-- The value of an entry of type `α`, by the type its view records. -/
noncomputable def srcValue {α : Type} [HasSpecEntryType α] (x : α) : Option (SrcValue 𝕜) :=
  let type := HasSpecEntryType.specEntryType (α := α)
  if same : α = type.type 𝕜 then entryValue type (cast same x) else none

/-- Whether an entry belongs to an optional tensor that is not given. -/
noncomputable def absent (𝕜 : Type) {α : Type} [HasSpecEntryType α] (x : α) : Bool :=
  (HasSpecEntryType.specEntryType (α := α) matches .optional _) &&
    (srcValue x : Option (SrcValue 𝕜)).isNone

/-- The indices of a tensor. -/
def Index : Shape → Type
  | .scalar => Unit
  | .dim size rest => (i : Fin size) × Index (rest i)

instance instFintypeIndex : (shape : Shape) → Fintype (Index shape)
  | .scalar => inferInstanceAs (Fintype Unit)
  | .dim size rest =>
    have := fun i => instFintypeIndex (rest i)
    inferInstanceAs (Fintype ((i : Fin size) × Index (rest i)))

def entry {α : Type} : (shape : Shape) → shape.Tensor α → Index shape → α
  | .scalar, x, _ => x
  | .dim _ rest, x, ⟨i, inner⟩ => entry (rest i) (x i) inner

/-! ### Lowering -/

/-- Stored elements are the specification's, to a tolerance. An element with no finite real must be
the same. The others are reals within the bound, `a` stored and `b` specified. -/
def ToleranceHolds [Field 𝕜] [LinearOrder 𝕜] {ι : Type} [Fintype ι] :
    Option Tolerance → (stored exact scale : ι → Option (SrcValue 𝕜)) →
      (format : ι → Option FloatFormat) → Prop
  | none, stored, exact, _, _ => ∀ i, SrcValue.Same (stored i) (exact i)
  | some tolerance, stored, exact, scale, format =>
    let finite i := ((exact i).bind SrcValue.toReal?).isSome
    let a i := if finite i then ((stored i).bind SrcValue.toReal?).getD 0 else 0
    let b i := if finite i then ((exact i).bind SrcValue.toReal?).getD 0 else 0
    let s i := ((scale i).bind SrcValue.toReal?).getD 0
    let kinds : Prop := ∀ i, if finite i then ((stored i).bind SrcValue.toReal?).isSome
      else SrcValue.Same (stored i) (exact i)
    match tolerance with
    | .allclose atol rtol => kinds ∧ ∀ i, |a i - b i| ≤ (atol : 𝕜) + (rtol : 𝕜) * |b i|
    | .relMax maxtol rmstol =>
      let meanSquare : 𝕜 := (∑ i, b i ^ 2) / Fintype.card ι
      kinds ∧ (∀ i, (a i - b i) ^ 2 ≤ (maxtol : 𝕜) ^ 2 * max meanSquare (b i ^ 2)) ∧
        ∑ i, (a i - b i) ^ 2 / max meanSquare (b i ^ 2) ≤ Fintype.card ι * (rmstol : 𝕜) ^ 2
    | .calcDiff δ => kinds ∧ ∑ i, (a i - b i) ^ 2 ≤ (δ : 𝕜) * ∑ i, (a i ^ 2 + b i ^ 2)
    | .scaled tol floor => kinds ∧ ∀ i, |a i - b i| ≤ (tol : 𝕜) * |s i| + (floor : 𝕜)
    | .intermediate => ∀ i, SrcValue.Same (stored i) (exact i)
    | .byFormat choices =>
      kinds ∧ ∀ i, match (format i).bind fun format => choices.lookup format with
        | some (.allclose atol rtol) => |a i - b i| ≤ (atol : 𝕜) + (rtol : 𝕜) * |b i|
        | some (.scaled tol floor) => |a i - b i| ≤ (tol : 𝕜) * |s i| + (floor : 𝕜)
        | some .intermediate | none => a i = b i
        | some _ => False

section
variable [Field 𝕜] [LinearOrder 𝕜] (binding : Binding) (L : Dispatch)

/-- The place of element `i`, or its value where the view has no layout. -/
def elementExpr {T : Type} (view : TensorLayout T) (i : Index view.shape) : Layout.Expr :=
  match view.f_layout with
  | some place => .add (entry _ view.var i) (entry _ place i)
  | none => entry _ view.var i

/-- The format of the pointer an element is stored through. -/
def storedFormat (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] {μ : Type} [MemRead μ 𝕜] (memory : μ) {T : Type} (view : TensorLayout T)
    (i : Index view.shape) : Option FloatFormat :=
  match view.f_layout, eval (𝕜 := 𝕜) binding L memory (elementExpr view i) with
  | some _, some (.pointer _ (.float format)) => some format
  | _, _ => none

/-- What the launch or memory holds for element `i`. -/
def storedValue {μ : Type} [MemRead μ 𝕜] (memory : μ) {T : Type} (view : TensorLayout T)
    (i : Index view.shape) : Option (SrcValue 𝕜) :=
  let value := eval binding L memory (elementExpr view i)
  if view.f_layout.isSome then deref memory value else value

/-- Every view holds the specification's `values` where the layout and the binding put them. -/
def lower {T μ : Type} [MemRead μ 𝕜] (views : List (TensorLayout T)) (values : T) (memory : μ) :
    Prop :=
  ∀ view ∈ views,
    haveI := view.hasSpecEntryType
    ToleranceHolds view.tolerance
      (fun i => if absent 𝕜 (entry _ (view.tensor values) i) then none
        else storedValue (𝕜 := 𝕜) binding L memory view i)
      (fun i => srcValue (𝕜 := 𝕜) (entry _ (view.tensor values) i))
      (fun i => view.scale.bind fun scale => srcValue (entry _ (scale values) i))
      (storedFormat binding L 𝕜 memory view)

end

end AMDGPU.Lowering
