import AMDGPU.Lowering.Contract.LowerSpec
import AMDGPU.Lowering.LoweredSimp
import Mathlib.Basic.Real.Basic

/-!
Expected meaning of the terms `amd_lowered_simp` leaves, and the arithmetic it must reach on a
layout with every feature an attention kernel uses, written without importing proofs.
-/

namespace AMDGPU.Lowering.Contract

open Spec Spec.Tensor Spec.Numerics

/-- Quantifying over indices is quantifying over each dimension below its size. -/
def IndexQuantifiersExpected : Prop :=
  ∀ (m : ℕ) (n : Fin m → ℕ) (P : ℕ → ℕ → Prop),
    let shape : Shape := .dim m fun i => .dim (n i) fun _ => .scalar
    let at' (i : Index shape) : Prop := P i.1.val i.2.1.val
    ((∀ i, at' i) ↔ ∀ (a : ℕ) (inA : a < m) (b : ℕ), b < n ⟨a, inA⟩ → P a b) ∧
    ((∃ i, at' i) ↔ ∃ (a : ℕ) (inA : a < m) (b : ℕ), b < n ⟨a, inA⟩ ∧ P a b)

/-- Integers are an index exactly when each is in its dimension, whose size may depend on the
outer ones. They then name one index. -/
def IndexIntegersExpected : Prop :=
  (∀ (m : ℕ) (n : Fin m → ℕ) (a b c : ℤ),
    let shape : Shape := .dim m fun i => .dim (n i) fun _ => .scalar
    (InShape shape [a, b] ↔ ∃ i : Fin m, a = i ∧ 0 ≤ b ∧ b < n i) ∧
    ¬InShape shape [] ∧ ¬InShape shape [a] ∧ ¬InShape shape [a, b, c]) ∧
  ∀ (shape : Shape) (ints : List ℤ), InShape shape ints ↔ ∃! i : Index shape, i.toInts = ints

/-- An index as integers, for every shape: its place in the outermost dimension, and after it the
integers of the index into that row. A scalar's index has none. -/
def IndexIntsExact : Prop :=
  (∀ i : Index .scalar, i.toInts = []) ∧
  ∀ (size : ℕ) (rest : Fin size → Shape) (i : Fin size) (inner : Index (rest i)),
    Index.toInts (shape := .dim size rest) ⟨i, inner⟩ = (i.val : ℤ) :: inner.toInts

/-- Integers are in a shape exactly where the first is a place in the outermost dimension and the others
are in the shape of that row, for every shape. -/
def InShapeExact : Prop :=
  (∀ ints, InShape .scalar ints ↔ ints = []) ∧
  ∀ (size : ℕ) (rest : Fin size → Shape) (ints : List ℤ),
    InShape (.dim size rest) ints ↔
      ∃ (i : Fin size) (inner : List ℤ), ints = (i.val : ℤ) :: inner ∧ InShape (rest i) inner

/-- Integers of every width, signed in two's complement and unsigned. -/
def LoadIntExpected : Prop :=
  ∀ (memory : Memory) (address : ℕ),
    let low : Word := memory.read address
    let double : BitVec 64 := memory.read (address + 4) ++ low
    let half : BitVec 16 := memory (address + 1) ++ memory address
    loadInt memory address .w8 true = (memory address).toInt ∧
    loadInt memory address .w8 false = (memory address).toNat ∧
    loadInt memory address .w16 true = half.toInt ∧ loadInt memory address .w16 false = half.toNat ∧
    loadInt memory address .w32 true = low.toInt ∧ loadInt memory address .w32 false = low.toNat ∧
    loadInt memory address .w64 true = double.toInt ∧
    loadInt memory address .w64 false = double.toNat

/-- The loads the tactic leaves are those of memory: `loadNat` is the number in the bytes, and with
it, `loadInt` and `floatValue` a value of any type is loaded. -/
def LoadTermsExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] (memory : Memory) (address : ℕ),
    let load (type : SrcType) : Option (SrcValue 𝕜) := MemRead.load memory address type
    (∀ count, loadNat memory address count = littleEndian memory address count) ∧
    (∀ width signed, load (.int width signed) = some (.int (loadInt memory address width signed))) ∧
    load .bool = some (.int (loadNat memory address 1)) ∧
    (∀ target, load (.pointer target) = some (.pointer (loadNat memory address 8) target)) ∧
    ∀ format, load (.float format) = (storedBytes (.float format)).bind fun count =>
      (floatValue format (loadNat memory address count)).map fun value => .real (inField value)

/-- The conditions the tactic leaves for each element are together what a tolerance asks of a tensor,
for every tolerance that compares elements and any choices by format. -/
def ToleranceTermsExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] {ι : Type} [Fintype ι]
    (stored exact scale : ι → Option (SrcValue 𝕜)) (format : ι → Option FloatFormat),
    let holds (tolerance : Option Tolerance) : Prop :=
      ToleranceHolds tolerance stored exact scale format
    let meets (tolerance : Option Tolerance) : Prop := Meets tolerance stored exact scale format
    let every (condition : ι → Prop) (tolerance : Option Tolerance) : Prop :=
      (holds tolerance ↔ ∀ i, condition i) ∧ (meets tolerance ↔ ∀ i, condition i)
    every (fun i => ElementHolds none (stored i) (exact i)) none ∧
    every (fun i => ElementHolds (some .intermediate) (stored i) (exact i)) (some .intermediate) ∧
    (∀ p q, every (fun i => ElementHolds (some (.allclose p q)) (stored i) (exact i))
      (some (.allclose p q))) ∧
    (∀ p q, every (fun i => ScaledHolds p q (stored i) (exact i) (scale i)) (some (.scaled p q))) ∧
    ∀ choices, every (fun i => ChoiceHolds choices (format i) (stored i) (exact i) (scale i))
      (some (.byFormat choices))

/-- One element against `allclose`: a bound relative to the specified real, exact infinities, and no
missing value. Without a tolerance the element is exact. -/
def ElementHoldsExpected : Prop :=
  ∀ (a b : ℝ) (p q : ℚ),
    let real (x : ℝ) : Option (SrcValue ℝ) := some (.real (.ofReal x))
    let close := ElementHolds (𝕜 := ℝ) (some (.allclose p q))
    (close (real a) (real b) ↔ |a - b| ≤ p + q * |b|) ∧
    (close (some (.real ⊤)) (some (.real ⊤)) ↔ 0 ≤ p) ∧ ¬close (some (.real ⊥)) (some (.real ⊤)) ∧
    ¬close (real a) (some (.real ⊤)) ∧ ¬close (some (.real ⊤)) (real b) ∧ ¬close none (real b) ∧
    (ElementHolds none (real a) (real b) ↔ a = b)

/-- One element against a bound relative to its scale. Without a scale the floor is left. In a format
with a choice of its own the element meets that choice, in another it is exact. -/
def ScaledHoldsExpected : Prop :=
  ∀ (a b s : ℝ) (p q : ℚ),
    let real (x : ℝ) : Option (SrcValue ℝ) := some (.real (.ofReal x))
    let choice (format : Option FloatFormat) : Prop := ChoiceHolds (𝕜 := ℝ)
      [(.bf16, .allclose p q), (.fp32, .scaled p q), (.fp16, .calcDiff p)] format
      (real a) (real b) (real s)
    (ScaledHolds p q (real a) (real b) (real s) ↔ |a - b| ≤ p * |s| + q) ∧
    (ScaledHolds p q (real a) (real b) none ↔ |a - b| ≤ q) ∧
    ¬ScaledHolds p q none (real b) (real s) ∧ ¬ScaledHolds p q (some (.real ⊤)) (real b) (real s) ∧
    ¬ScaledHolds p q (real a) (some (.real ⊤)) (real s) ∧
    (choice (some .bf16) ↔ |a - b| ≤ p + q * |b|) ∧ (choice (some .fp32) ↔ |a - b| ≤ p * |s| + q) ∧
    ¬choice (some .fp16) ∧ (choice (some .e4m3fn) ↔ a = b) ∧ (choice none ↔ a = b)

/-- A view for each feature: a BF16 matrix with strides, FP8 behind a cast, a scalar, a grid
extent, an optional tensor and an output to a tolerance. -/
structure Values (m n : ℕ) where
  matrix : Fin m → Fin n → ℝ
  small : ℝ
  length : ℤ
  groups : ℕ
  bias : Option ℝ
  result : Fin m → ℝ

def featureViews (m n : ℕ) (p q : ℚ) : List (TensorLayout (Values m n)) :=
  [{ shape := .dim m fun _ => .dim n fun _ => .scalar, tensor := Values.matrix
     var := fun _ _ => .var "X"
     f_layout := some fun i j => .add (.mul (.lit (i : ℕ)) (.var "stride")) (.lit (j : ℕ)) },
   { shape := .scalar, tensor := Values.small, var := .as (.float .e4m3fn) (.var "X")
     f_layout := some (.lit 5) },
   { shape := .scalar, tensor := Values.length, var := .var "length", f_layout := none },
   { shape := .scalar, tensor := Values.groups, var := .var "gridDim.x", f_layout := none },
   { shape := .scalar, tensor := Values.bias, var := .var "B", f_layout := some (.lit 1) },
   { shape := .dim m fun _ => .scalar, tensor := Values.result, var := fun _ => .var "Y"
     f_layout := some fun i => .lit (i : ℕ), tolerance := some (.allclose p q) }]

def featureBinding : Binding := Binding.ofVars [("X", .kernarg 0 (.pointer (.float .bf16))),
  ("Y", .kernarg 8 (.pointer (.float .fp32))), ("B", .kernarg 16 (.pointer (.float .fp16))),
  ("stride", .kernarg 24 (.int .w32 true)), ("length", .kernarg 28 (.int .w32 true))]

/-- The lowered views say what each cell's code stands for, at an address computed from arguments. -/
def FeatureViewsExpected : Prop :=
  ∀ (m n : ℕ) (p q : ℚ) (values : Values m n) (L : Dispatch) (memory : Memory),
    let pointer (offset : ℕ) : ℤ := loadNat L.kernarg offset 8
    let stride := loadInt L.kernarg 24 .w32 true
    let holds (format : FloatFormat) (count : ℕ) (address : ℤ) (x : ℝ) : Prop :=
      0 ≤ address ∧ ∃ r : ℚ, (r : ℝ) = x ∧
        floatValue format (loadNat memory address.toNat count) = some (.ofReal r)
    lower (𝕜 := ℝ) featureBinding L (featureViews m n p q) values memory ↔
      (∀ (i : Fin m) (j : Fin n), holds .bf16 2 (pointer 0 + 2 * (i * stride + j)) (values.matrix i j)) ∧
      holds .e4m3fn 1 (pointer 0 + 5) values.small ∧
      loadInt L.kernarg 28 .w32 true = values.length ∧ L.groups.x = values.groups ∧
      (∀ x, values.bias = some x → holds .fp16 2 (pointer 16 + 2) x) ∧
      ∀ i : Fin m, ∃ a : ℝ, holds .fp32 4 (pointer 8 + 4 * i) a ∧
        |a - values.result i| ≤ p + q * |values.result i|

/-- A vector behind the pointer argument at offset 0, with a tolerance. -/
def vectorView {α : Type} [HasSpecEntryType α] (n : ℕ) (tolerance : Tolerance) :
    TensorLayout ((Fin n → α) × (Fin n → α)) :=
  { shape := .dim n fun _ => .scalar, tensor := Prod.fst, var := fun _ => .var "Y"
    f_layout := some fun i => .lit (i : ℕ), tolerance := some tolerance, scale := some Prod.snd }

/-- Tolerances of every kind that compares elements, to arithmetic. By format, an intermediate choice
is exact and a test of the whole tensor accepts no element. A scale may be an integer, and so may the
stored elements, here signed 64-bit ones. -/
def ToleranceViewsExpected : Prop :=
  ∀ (n : ℕ) (p q : ℚ) (L : Dispatch) (memory : Memory),
    let binding (type : SrcType) := Binding.ofVars [("Y", .kernarg 0 (.pointer type))]
    let place (bytes : ℕ) (i : Fin n) : ℤ :=
      (L.kernarg.read 4 ++ L.kernarg.read 0).toNat + bytes * (i : ℕ)
    let code (bytes : ℕ) (i : Fin n) : ℕ := littleEndian memory (place bytes i).toNat bytes
    let holds (format : FloatFormat) (bytes : ℕ) (i : Fin n) (x : ℝ) : Prop :=
      ∃ r : ℚ, (r : ℝ) = x ∧ registerValue (FloatCode.decode format (.ofNat _ (code bytes i))) =
        some (.ofReal r)
    (∀ x s : Fin n → ℝ,
      let choices : Tolerance := .byFormat [(.bf16, .intermediate), (.fp16, .relMax p q),
        (.e4m3fn, .byFormat [(.e4m3fn, .allclose p q)]), (.fp32, .scaled p q)]
      let meets (format : FloatFormat) : Prop :=
        lower (𝕜 := ℝ) (binding (.float format)) L [vectorView n choices] (x, s) memory
      (meets .bf16 ↔ ∀ i, holds .bf16 2 i (x i)) ∧ (meets .fp16 ↔ n = 0) ∧ (meets .e4m3fn ↔ n = 0) ∧
      (meets .e5m2 ↔ ∀ i, holds .e5m2 1 i (x i)) ∧
      (meets .fp32 ↔ ∀ i, ∃ a, holds .fp32 4 i a ∧ |a - x i| ≤ p * |s i| + q)) ∧
    ∀ x s : Fin n → ℤ,
      (lower (𝕜 := ℝ) (binding (.float .fp32)) L [vectorView n (.scaled p q)] (x, s) memory ↔
        ∀ i, ∃ a, holds .fp32 4 i a ∧ |a - x i| ≤ p * |(s i : ℝ)| + q) ∧
      (lower (𝕜 := ℝ) (binding (.int .w64 true)) L [vectorView n (.scaled p q)] (x, s) memory ↔
        ∀ i, |((BitVec.ofNat 64 (code 8 i)).toInt : ℝ) - x i| ≤ p * |(s i : ℝ)| + q)

/-- Signed 64-bit arguments, as a value and as a stride. -/
def WideArgumentsExpected : Prop :=
  ∀ (n : ℕ) (k : ℤ) (x : Fin n → ℤ) (L : Dispatch) (memory : Memory),
    let stride : BitVec 64 := L.kernarg.read 12 ++ L.kernarg.read 8
    let place (i : Fin n) : ℤ :=
      (L.kernarg.read 4 ++ L.kernarg.read 0).toNat + 4 * ((i : ℕ) * stride.toInt)
    lower (𝕜 := ℝ) (Binding.ofVars [("X", .kernarg 0 (.pointer (.int .w32 true))),
        ("stride", .kernarg 8 (.int .w64 true))]) L
      [({ shape := .scalar, tensor := Prod.fst, var := .var "stride", f_layout := none } :
          TensorLayout (ℤ × (Fin n → ℤ))),
       { shape := .dim n fun _ => .scalar, tensor := Prod.snd, var := fun _ => .var "X"
         f_layout := some fun i => .mul (.lit (i : ℕ)) (.var "stride") }] (k, x) memory ↔
      stride.toInt = k ∧ ∀ i, 0 ≤ place i ∧ (memory.read (place i).toNat).toInt = x i

structure NotationInput (n : ℕ) where
  allocated : Tensor ℝ [n]
  boxed : Tensor ℝ [n]
  scale : ℝ

/-- Three inputs in the layout notation: one the host allocates, one copied by boxes, and an element
of an array named by a numeral. -/
def notationViews (n : ℕ) : Option (List (TensorLayout (Unit × NotationInput n))) :=
  with (P, Q, V, count)
    [ { tensor := input.allocated[i] var := P allocated := count layout := i },
      { tensor := input.boxed[i] var := Q box := (64, count) swizzle := 128 layout := i },
      { tensor := input.scale var := V[1] } ]

def notationBinding : Binding := Binding.ofVars [("P", .kernarg 0 (.pointer (.float .fp32))),
  ("Q", .kernarg 8 (.pointer (.float .fp32))), ("V", .kernarg 16 (.pointer (.float .fp32))),
  ("count", .kernarg 24 (.int .w32 true))]

/-- The allocation and the box say nothing of the stored elements. Each view gives the cell at its
own pointer. -/
def NotationViewsExpected : Prop :=
  ∀ (n : ℕ) (views : List (TensorLayout (Unit × NotationInput n))) (input : NotationInput n)
    (L : Dispatch) (memory : Memory), notationViews n = some views →
    let holds (address : ℤ) (x : ℝ) : Prop :=
      0 ≤ address ∧ ∃ r : ℚ, (r : ℝ) = x ∧
        floatValue .fp32 (loadNat memory address.toNat 4) = some (.ofReal r)
    let pointer (offset : ℕ) : ℤ := loadNat L.kernarg offset 8
    lower (𝕜 := ℝ) notationBinding L views ((), input) memory ↔
      (∀ i : Fin n, holds (pointer 0 + 4 * i) (input.allocated i)) ∧
      (∀ i : Fin n, holds (pointer 8 + 4 * i) (input.boxed i)) ∧ holds (pointer 16 + 4) input.scale

/-! ### Each rewriting

One statement for each kind of term the tactic must take apart, about a layout that has it. -/

/-- The `bytes` bytes at `address` are the code of the real `x`. -/
def HoldsReal (memory : Memory) (format : FloatFormat) (bytes : ℕ) (address : ℤ) (x : ℝ) : Prop :=
  0 ≤ address ∧ ∃ r : ℚ, (r : ℝ) = x ∧
    floatValue format (loadNat memory address.toNat bytes) = some (.ofReal r)

/-- The address a pointer argument holds. -/
def pointerAt (L : Dispatch) (offset : ℕ) : ℤ := loadNat L.kernarg offset 8

/-- The integers of an index are its components, and integers in a shape are bounded by each
dimension's size, which may depend on the outer ones. -/
def IndexTermsExpected : Prop :=
  (∀ (m : ℕ) (n : Fin m → ℕ) (a b c : ℤ),
    let shape : Shape := .dim m fun i => .dim (n i) fun _ => .scalar
    (InShape shape [a, b] ↔ ∃ inA : 0 ≤ a ∧ a < m, 0 ≤ b ∧ b < n ⟨a.toNat, by omega⟩) ∧
    ¬InShape shape [] ∧ ¬InShape shape [a] ∧ ¬InShape shape [a, b, c]) ∧
  (∀ a : ℤ, InShape (.dim 3 fun _ => .scalar) [a] ↔ 0 ≤ a ∧ a < 3) ∧
  (∀ (m : ℕ) (n : Fin m → ℕ) (i : Fin m) (j : Fin (n i)) (ints : List ℤ),
    Index.toInts (shape := .dim m fun i => .dim (n i) fun _ => .scalar) ⟨i, j, ()⟩ = ints ↔
      [(i : ℤ), (j : ℤ)] = ints) ∧
  ∀ P : Index (.dim 3 fun _ => .dim 2 fun _ => .scalar) → Prop,
    (∃ i, P i) ↔ ∃ (a : Fin 3) (b : Fin 2), P ⟨a, b, ()⟩

/-- Every format a kernel stores, with its size and the name a binding gives it. -/
def storedFormats : List (FloatFormat × ℕ × String) :=
  [(.fp32, 4, "fp32"), (.bf16, 2, "bf16"), (.fp16, 2, "fp16"), (.e4m3fn, 1, "e4m3fn"),
   (.e4m3fnuz, 1, "e4m3fnuz"), (.e5m2, 1, "e5m2"), (e5m2fnuz, 1, "e5m2fnuz")]

structure FormatValues where
  element : ℝ
  argument : ℝ
  name : String
  size : ℕ

/-- In each format: an element behind a pointer, a value given as an argument, and the name and size
of the pointer's elements. -/
def FormatViewsExpected : Prop :=
  ∀ entry ∈ storedFormats, ∀ (values : FormatValues) (L : Dispatch) (memory : Memory),
    lower (𝕜 := ℝ) (Binding.ofVars [("P", .kernarg 0 (.pointer (.float entry.1))),
        ("v", .kernarg 8 (.float entry.1))]) L
      [{ shape := .scalar, tensor := FormatValues.element, var := .var "P", f_layout := some (.lit 3) },
       { shape := .scalar, tensor := FormatValues.argument, var := .var "v", f_layout := none },
       { shape := .scalar, tensor := FormatValues.name, var := .var "P.dtype", f_layout := none },
       { shape := .scalar, tensor := FormatValues.size, var := .var "P.elementBytes"
         f_layout := none }] values memory ↔
      HoldsReal memory entry.1 entry.2.1 (pointerAt L 0 + 3 * entry.2.1) values.element ∧
      (∃ r : ℚ, (r : ℝ) = values.argument ∧
        floatValue entry.1 (loadNat L.kernarg 8 entry.2.1) = some (.ofReal r)) ∧
      entry.2.2 = values.name ∧ entry.2.1 = values.size

structure EntryValues (size width : ℕ) where
  lowest : WithBot ℝ
  highest : WithTop ℝ
  index : Fin size
  bits : BitVec width
  name : String
  flag : Bool
  count : ℕ

/-- An entry of each type of the specification. An extended real may be the infinity its type has. -/
def EntryViewsExpected : Prop :=
  ∀ (size width : ℕ) (values : EntryValues size width) (L : Dispatch) (memory : Memory),
    let holds (address : ℤ) (x : ExtReal ℝ) : Prop :=
      0 ≤ address ∧ ∃ value : ExtReal ℚ,
        floatValue .fp32 (loadNat memory address.toNat 4) = some value ∧ value.cast = x
    lower (𝕜 := ℝ) (Binding.ofVars [("P", .kernarg 0 (.pointer (.float .fp32))),
        ("k", .kernarg 8 (.int .w32 true)), ("b", .kernarg 12 (.int .w8 false)),
        ("name", .compileTimeString "abc"), ("flag", .kernarg 13 .bool),
        ("count", .kernarg 16 (.int .w32 false))]) L
      [{ shape := .scalar, tensor := EntryValues.lowest, var := .var "P", f_layout := some (.lit 0) },
       { shape := .scalar, tensor := EntryValues.highest, var := .var "P", f_layout := some (.lit 1) },
       { shape := .scalar, tensor := EntryValues.index, var := .var "k", f_layout := none },
       { shape := .scalar, tensor := EntryValues.bits, var := .var "b", f_layout := none },
       { shape := .scalar, tensor := EntryValues.name, var := .var "name", f_layout := none },
       { shape := .scalar, tensor := EntryValues.flag, var := .var "flag", f_layout := none },
       { shape := .scalar, tensor := EntryValues.count, var := .var "count", f_layout := none }]
      values memory ↔
      holds (pointerAt L 0) (WithBot.map (fun x : ℝ => (x : WithTop ℝ)) values.lowest) ∧
      holds (pointerAt L 0 + 4) (WithBot.some values.highest) ∧
      loadInt L.kernarg 8 .w32 true = values.index.val ∧
      loadInt L.kernarg 12 .w8 false = values.bits.toNat ∧ "abc" = values.name ∧
      (loadNat L.kernarg 13 1 : ℤ) = (if values.flag then 1 else 0) ∧
      loadInt L.kernarg 16 .w32 false = values.count

def pointerBinding : Binding := Binding.ofVars [("F", .kernarg 0 (.pointer .bool)),
  ("PP", .kernarg 8 (.pointer (.pointer (.float .fp32))))]

/-- Flags behind a pointer are bytes. An element of an array of pointers is the pointer stored
there, and its elements are behind that. Such a flag can also choose a place. -/
def PointerViewsExpected : Prop :=
  ∀ (n : ℕ) (flags : Fin n → Bool) (x : Fin n → ℝ) (L : Dispatch) (memory : Memory),
    let base : ℤ := loadNat memory (pointerAt L 8 + 16).toNat 8
    let flag := loadNat memory (pointerAt L 0 + 5).toNat 1
    (lower (𝕜 := ℝ) pointerBinding L
      [({ shape := .dim n fun _ => .scalar, tensor := Prod.fst, var := fun _ => .var "F"
          f_layout := some fun i => .lit (i : ℕ) } : TensorLayout ((Fin n → Bool) × (Fin n → ℝ))),
       { shape := .dim n fun _ => .scalar, tensor := Prod.snd, var := fun _ => .get (.var "PP") (.lit 2)
         f_layout := some fun i => .lit (i : ℕ) }] (flags, x) memory ↔
      (∀ i : Fin n, (loadNat memory (pointerAt L 0 + i).toNat 1 : ℤ) = if flags i then 1 else 0) ∧
      ∀ i : Fin n, HoldsReal memory .fp32 4 (base + 4 * i) (x i)) ∧
    ∀ z : ℝ, lower (𝕜 := ℝ) pointerBinding L
      [({ shape := .scalar, tensor := id, var := .get (.var "PP") (.lit 2)
          f_layout := some (.ite (.get (.var "F") (.lit 5)) (.lit 7) (.lit 9)) } : TensorLayout ℝ)]
      z memory ↔
      (flag = 0 → HoldsReal memory .fp32 4 (base + 36) z) ∧
      (flag ≠ 0 → HoldsReal memory .fp32 4 (base + 28) z)

structure ExprInput (n : ℕ) where
  row : Tensor ℝ [n]

/-- Every arithmetic operator of the layout notation, a numeral, an index and an array element. -/
def exprViews (n : ℕ) : Option (List (TensorLayout (Unit × ExprInput n))) :=
  with (P, stride, shift, T)
    [ { tensor := input.row[i] var := P
        layout := (i * stride + T[shift]) % 7 + 2 ^ shift - stride / 3 } ]

/-- The place is the operators' arithmetic. A negative `shift` makes the power a real, which is no
place. -/
def ExprViewsExpected : Prop :=
  ∀ (n : ℕ) (views : List (TensorLayout (Unit × ExprInput n))) (input : ExprInput n) (L : Dispatch)
    (memory : Memory), exprViews n = some views →
    let stride := loadInt L.kernarg 8 .w32 true
    let shift := loadInt L.kernarg 12 .w32 true
    let entry := loadInt memory (pointerAt L 16 + 4 * shift).toNat .w32 true
    lower (𝕜 := ℝ) (Binding.ofVars [("P", .kernarg 0 (.pointer (.float .fp32))),
        ("stride", .kernarg 8 (.int .w32 true)), ("shift", .kernarg 12 (.int .w32 true)),
        ("T", .kernarg 16 (.pointer (.int .w32 true)))]) L views ((), input) memory ↔
      ∀ i : Fin n, 0 ≤ shift ∧ HoldsReal memory .fp32 4 (pointerAt L 0 +
        4 * ((i * stride + entry).tmod 7 + 2 ^ shift.toNat - stride.tdiv 3)) (input.row i)

/-- An `i32` at a place that a condition chooses. -/
def chosenView (condition : Layout.Expr) : TensorLayout ℤ :=
  { shape := .scalar, tensor := id, var := .var "X"
    f_layout := some (.ite condition (.lit 1) (.lit 2)) }

def conditionBinding (r s : ℚ) : Binding := Binding.ofVars
  [("X", .kernarg 0 (.pointer (.int .w32 true))), ("Q", .kernarg 8 (.pointer (.int .w32 true))),
   ("a", .kernarg 16 (.int .w32 true)), ("b", .kernarg 20 (.int .w32 true)),
   ("mode", .compileTimeString "causal"), ("empty", .compileTimeString ""),
   ("r", .compileTimeReal r), ("s", .compileTimeReal s)]

/-- `a ? b : 0`. -/
def nestedCondition : Layout.Expr := .ite (.var "a") (.var "b") (.lit 0)

/-- A condition of each kind chooses the place: a comparison, a name, a pointer, a comparison of
reals or of a real and an integer, a variable the kernel was compiled without, a condition that is
itself conditional, and an element of an array that is missing or itself chosen. -/
def ConditionViewsExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] (r s : ℚ) (z : ℤ) (L : Dispatch) (memory : Memory),
    let a := loadInt L.kernarg 16 .w32 true
    let b := loadInt L.kernarg 20 .w32 true
    let holds (condition : Layout.Expr) : Prop :=
      lower (𝕜 := 𝕜) (conditionBinding r s) L [chosenView condition] z memory
    let word (k : ℕ) : Prop := loadInt memory (loadNat L.kernarg 0 8 + 4 * k) .w32 true = z
    let chosen (p : Prop) : Prop := (p → word 1) ∧ (¬p → word 2)
    let third (array : ℕ) : ℤ := loadInt memory (loadNat L.kernarg array 8 + 12) .w32 true
    (holds (.lt (.var "a") (.var "b")) ↔ chosen (a < b)) ∧
    (holds (.var "mode") ↔ word 1) ∧ (holds (.var "empty") ↔ word 2) ∧
    (holds (.var "Q") ↔ chosen (pointerAt L 8 ≠ 0)) ∧
    (holds (.lt (.lit 0) (.var "Q")) ↔ chosen (0 < pointerAt L 8)) ∧
    (holds (.lt (.var "r") (.var "s")) ↔ chosen ((r : 𝕜) < s)) ∧
    (holds (.le (.var "r") (.lit 5)) ↔ chosen ((r : 𝕜) ≤ 5)) ∧
    (holds (.lt (.lit 5) (.var "r")) ↔ chosen (5 < (r : 𝕜))) ∧
    (holds (.var "missing") ↔ word 2) ∧ (holds (.lt (.var "missing") (.lit 1)) ↔ word 2) ∧
    (holds (.le (.lit 1) (.var "missing")) ↔ word 2) ∧
    (holds nestedCondition ↔ chosen (a ≠ 0 ∧ b ≠ 0)) ∧
    (holds (.lt nestedCondition (.lit 4)) ↔ chosen (a ≠ 0 → b < 4)) ∧
    (holds (.le (.lit 4) nestedCondition) ↔ chosen (a ≠ 0 ∧ 4 ≤ b)) ∧
    (holds (.get (.var "missing") (.lit 0)) ↔ word 2) ∧
    (holds (.get (.ite (.var "a") (.var "Q") (.var "X")) (.lit 3)) ↔
      chosen ((a = 0 ∧ third 0 ≠ 0) ∨ (a ≠ 0 ∧ third 8 ≠ 0)))

/-- A byte buffer read as another type, `as(P, e4m3)[3]`, holds an element of that type at a place
that counts such elements. -/
def CastViewsExpected : Prop :=
  let bytes : Binding := .ofVars [("P", .kernarg 0 (.pointer (.int .w8 false)))]
  (∀ entry ∈ [(Layout.ElemType.e4m3, FloatFormat.e4m3fn, 1), (.bf16, .bf16, 2), (.f32, .fp32, 4)],
    ∀ (x : ℝ) (L : Dispatch) (memory : Memory),
      lower (𝕜 := ℝ) bytes L [{ shape := .scalar, tensor := (id : ℝ → ℝ)
                                var := .get (.as entry.1 (.var "P")) (.lit 3), f_layout := none }]
        x memory ↔ HoldsReal memory entry.2.1 entry.2.2 (pointerAt L 0 + 3 * entry.2.2) x) ∧
  ∀ entry ∈ [(Layout.ElemType.u8, Width.w8, false), (.u32, .w32, false), (.u64, .w64, false),
      (.i32, .w32, true)],
    ∀ (k : ℤ) (L : Dispatch) (memory : Memory),
      lower (𝕜 := ℝ) bytes L [{ shape := .scalar, tensor := (id : ℤ → ℤ)
                                var := .get (.as entry.1 (.var "P")) (.lit 2), f_layout := none }]
        k memory ↔
        loadInt memory (loadNat L.kernarg 0 8 + 2 * entry.2.1.bytes) entry.2.1 entry.2.2 = k

/-- A real the kernel was compiled with is the specification's. -/
def CompiledRealExpected : Prop :=
  ∀ (r : ℚ) (x : ℝ) (L : Dispatch) (memory : Memory),
    lower (𝕜 := ℝ) (Binding.ofVars [("r", .compileTimeReal r)]) L
      [{ shape := .scalar, tensor := (id : ℝ → ℝ), var := .var "r", f_layout := none }] x memory ↔
      (r : ℝ) = x

/-- Places written with natural numbers, a scalar written as a tensor without dimensions, and an
optional output behind a pointer that a condition chooses. -/
def WrittenViewsExpected : Prop :=
  ∀ (L : Dispatch) (memory : Memory),
    (∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] (n k : ℕ) (x : Fin n → ℤ),
      lower (𝕜 := 𝕜) (Binding.ofVars [("X", .kernarg 0 (.pointer (.int .w32 true)))]) L
        [{ shape := .dim n fun _ => .scalar, tensor := (id : (Fin n → ℤ) → Fin n → ℤ)
           var := fun _ => .var "X"
           f_layout := some fun i => ((i : ℕ) : Layout.Expr) * (k : Layout.Expr) }] x memory ↔
        ∀ i : Fin n, loadInt memory (loadNat L.kernarg 0 8 + 4 * (i * k)) .w32 true = x i) ∧
    (∀ x : Tensor ℝ [],
      lower (𝕜 := ℝ) (Binding.ofVars [("X", .kernarg 0 (.pointer (.float .fp32)))]) L
        [TensorLayout.of (T := Tensor ℝ []) (fun x : Tensor ℝ [] => x) (Layout.Expr.var "X")
          (some (Layout.Expr.lit 2))] x memory ↔
        HoldsReal memory .fp32 4 (pointerAt L 0 + 8) x) ∧
    ∀ bias : Option ℝ,
      lower (𝕜 := ℝ) (Binding.ofVars [("B", .kernarg 0 (.pointer (.float .fp32))),
          ("C", .kernarg 8 (.pointer (.float .fp32))), ("has", .kernarg 16 (.int .w32 true))]) L
        [{ shape := .scalar, tensor := (id : Option ℝ → Option ℝ)
           var := .ite (.var "has") (.var "B") (.var "C"), f_layout := some (.lit 1) }]
        bias memory ↔
        ∀ y, bias = some y →
          (loadInt L.kernarg 16 .w32 true = 0 → HoldsReal memory .fp32 4 (pointerAt L 8 + 4) y) ∧
          (loadInt L.kernarg 16 .w32 true ≠ 0 → HoldsReal memory .fp32 4 (pointerAt L 0 + 4) y)

/-- A conditional integer argument may stand for a real, to a tolerance. -/
def ConditionalArgumentExpected : Prop :=
  ∀ (x : ℝ) (p q : ℚ) (L : Dispatch) (memory : Memory),
    lower (𝕜 := ℝ) (Binding.ofVars [("a", .kernarg 0 (.int .w32 true)),
        ("b", .kernarg 4 (.int .w32 true))]) L
      [{ shape := .scalar, tensor := (id : ℝ → ℝ), var := .ite (.var "a") (.var "b") (.lit 3)
         f_layout := none, tolerance := some (.allclose p q) }] x memory ↔
      (loadInt L.kernarg 0 .w32 true = 0 → |3 - x| ≤ p + q * |x|) ∧
      (loadInt L.kernarg 0 .w32 true ≠ 0 →
        |(loadInt L.kernarg 4 .w32 true : ℝ) - x| ≤ p + q * |x|)

/-- The library's operations on a vector, each with its arithmetic on an entry. -/
noncomputable def pointwiseOperations (n : ℕ) (c d : ℝ) :
    List ((Tensor ℝ [n] → Tensor ℝ [n]) × (ℝ → ℝ)) :=
  [(fun x => c * x, fun t => c * t), (fun x => x * c, fun t => t * c),
   (fun x => x / c, fun t => t / c), (fun x => x + c, fun t => t + c),
   (fun x => x - c, fun t => t - c),
   (fun x => instScalarMulFun.hMul c x, fun t => c * t),
   (fun x => instDivScalarFun.hDiv x c, fun t => t / c),
   (fun x => exp x, exp), (fun x => log x, log), (fun x => sqrt x, sqrt), (fun x => tanh x, tanh),
   (fun x => erf x, erf), (fun x => cos x, cos), (fun x => sin x, sin),
   (fun _ => (0.5 : Fin n → ℝ), fun _ => 0.5),
   (fun x => relu x, fun t => max t 0), (fun x => clamp c d x, fun t => min (max t c) d),
   (fun x => clamp_min x c, fun t => max t c), (fun x => clamp_max x c, fun t => min t c),
   (fun x => Tensor.sign x, fun t => if 0 < t then 1 else if t < 0 then -1 else 0),
   (fun x => softplus c d x, fun t => if c * t > d then t else log (1 + exp (c * t)) / c),
   (fun x i => rsqrt (x i), fun t => (sqrt t)⁻¹),
   (fun x i => sigmoid (x i), fun t => 1 / (1 + exp (-t))),
   (fun x i => silu (x i), fun t => t * (1 / (1 + exp (-t)))),
   (fun x i => gelu_tanh (x i), fun t =>
     t / 2 * (1 + tanh (sqrt (2 / Transcendental.pi) * (t + 0.044715 * t ^ 3)))),
   (fun x i => gelu (x i), fun t => t / 2 * (1 + erf (t / sqrt 2)))]

/-- A view of such a result holds the arithmetic of each entry. -/
def PointwiseViewsExpected : Prop :=
  ∀ (n : ℕ) (c d : ℝ), ∀ operation ∈ pointwiseOperations n c d,
    ∀ (x : Tensor ℝ [n]) (L : Dispatch) (memory : Memory),
      lower (𝕜 := ℝ) (Binding.ofVars [("Y", .kernarg 0 (.pointer (.float .fp32)))]) L
        [{ shape := .dim n fun _ => .scalar, tensor := operation.1, var := fun _ => .var "Y"
           f_layout := some fun i => .lit (i : ℕ) }] x memory ↔
        ∀ i : Fin n, HoldsReal memory .fp32 4 (pointerAt L 0 + 4 * i) (operation.2 (x i))

end AMDGPU.Lowering.Contract
