import AMDGPU.Lowering.Lower
import AMDGPU.Lowering.Shared.DivmodSpec
import AMDGPU.Semantics.FloatCodeSpec
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Basic.Real.Basic

/-!
Expected meaning of stored codes, source expressions, tolerances and lowered views, written from
IEEE 754, the CDNA numeric formats, C and the layout's documentation without importing proofs.
-/

namespace AMDGPU.Lowering.Contract

open Spec Spec.Numerics Layout

/-! ### Stored values -/

/-- The number a hardware value stands for. A NaN is none. -/
def registerValue : Value → Option (ExtReal ℚ)
  | .nan => none
  | .inf negative => some (if negative then ⊥ else ⊤)
  | .finite negative magnitude => some (.ofReal (if negative then -magnitude else magnitude))

/-- Stored binary32 codes mean what the instruction semantics computes with, for every code. -/
def Binary32Expected : Prop :=
  ∀ word : Word, floatValue .fp32 word.toNat = registerValue (F32.decode word)

/-- Every code of every format means what the instruction semantics decodes it to. -/
def EveryCodeExpected : Prop :=
  ∀ (format : FloatFormat) (code : BitVec (FloatCode.width format)),
    floatValue format code.toNat = registerValue (FloatCode.decode format code)

/-- One, the extremes and the special codes of each narrow format. The FNUZ formats have no
infinity and one NaN, at negative zero. OCP E4M3 has no infinity. -/
def NarrowFormatsExpected : Prop :=
  let value (format : FloatFormat) (code : ℕ) (expected : ℚ) : Prop :=
    floatValue format code = some (.ofReal expected)
  (value .bf16 0x3f80 1 ∧ value .bf16 0xc000 (-2) ∧ value .bf16 0x0001 (2 ^ (-133 : ℤ)) ∧
    floatValue .bf16 0x7f80 = some ⊤ ∧ floatValue .bf16 0xff80 = some ⊥ ∧
    floatValue .bf16 0x7fc0 = none) ∧
  (value .fp16 0x3c00 1 ∧ value .fp16 0x7bff 65504 ∧ value .fp16 0x0001 (2 ^ (-24 : ℤ)) ∧
    floatValue .fp16 0x7c00 = some ⊤ ∧ floatValue .fp16 0x7e00 = none) ∧
  (value .e4m3fn 0x38 1 ∧ value .e4m3fn 0x7e 448 ∧ value .e4m3fn 0x80 0 ∧
    floatValue .e4m3fn 0x7f = none ∧ floatValue .e4m3fn 0xff = none) ∧
  (value .e4m3fnuz 0x40 1 ∧ value .e4m3fnuz 0x7f 240 ∧ value .e4m3fnuz 0xff (-240) ∧
    floatValue .e4m3fnuz 0x80 = none) ∧
  (value .e5m2 0x3c 1 ∧ value .e5m2 0x7b 57344 ∧ floatValue .e5m2 0xfc = some ⊥ ∧
    floatValue .e5m2 0x7d = none) ∧
  value e5m2fnuz 0x40 1 ∧ value e5m2fnuz 0x7f 57344 ∧ floatValue e5m2fnuz 0x80 = none

/-- A stored number is zero or a number of its format's range. A specification need not assume it. -/
def LoadInRange : Prop :=
  ∀ (format : FloatFormat) (code : ℕ) (x : ℚ), 0 < format.ebits →
    (format.nonFinite = .fn → 0 < format.mbits) →
    floatValue format code = some (.ofReal x) →
    x = 0 ∨ (2 : ℚ) ^ (format.emin - format.mbits) ≤ |x| ∧ |x| ≤ format.maxFinite

/-- Memory is little-endian, integers are two's complement, and a NaN is no value. -/
def LoadExpected : Prop :=
  ∀ (memory : Memory) (address : ℕ),
    let load (type : SrcType) : Option (SrcValue ℚ) := MemRead.load memory address type
    let word (k : ℕ) : Word := memory.read (address + 4 * k)
    load (.int .w32 true) = some (.int (word 0).toInt) ∧
    load (.int .w32 false) = some (.int (word 0).toNat) ∧
    load (.int .w8 true) = some (.int (memory address).toInt) ∧
    load (.int .w16 false) = some (.int (memory (address + 1) ++ memory address).toNat) ∧
    load (.pointer .bool) = some (.pointer (word 1 ++ word 0).toNat .bool) ∧
    load (.float .fp32) = (registerValue (F32.decode (word 0))).map (fun x => .real x.cast) ∧
    load (.float .e2m1) = none

/-- A place before address zero holds nothing, and only a pointer can be read through. -/
def DerefExpected : Prop :=
  ∀ (memory : Memory) (address : ℕ) (type : SrcType) (k : ℤ),
    deref memory (some (.pointer address type) : Option (SrcValue ℚ)) =
      MemRead.load memory address type ∧
    (k < 0 → deref memory (some (.pointer k type) : Option (SrcValue ℚ)) = none) ∧
    deref memory (some (.int k) : Option (SrcValue ℚ)) = none ∧
    deref memory (none : Option (SrcValue ℚ)) = none

/-- Exact memory returns the stored real in its own format and otherwise the bytes. -/
def ExactMemoryExpected : Prop :=
  ∀ (memory : ExactMemory ℝ) (address : ℕ) (x : ExtReal ℝ),
    (memory.exact address = some (.fp32, x) →
      MemRead.load memory address (.float .fp32) = some (SrcValue.real x) ∧
      (MemRead.load memory address (.float .bf16) : Option (SrcValue ℝ)) = none) ∧
    (memory.exact address = none → (MemRead.load memory address (.float .fp32) : Option (SrcValue ℝ)) =
      MemRead.load memory.bytes address (.float .fp32)) ∧
    (MemRead.load memory address (.int .w32 true) : Option (SrcValue ℝ)) =
      MemRead.load memory.bytes address (.int .w32 true)

/-! ### Expressions -/

/-- Expressions over integer variables in which every operation is defined. -/
def Defined (value : String → ℤ) : Expr → Prop
  | .var _ | .lit _ => True
  | .add a b | .sub a b | .mul a b | .lt a b | .le a b | .eq a b | .ne a b | .and a b | .or a b =>
    Defined value a ∧ Defined value b
  | .div a b | .mod a b => Defined value a ∧ Defined value b ∧ Shared.intValue value b ≠ 0
  | .pow a b => Defined value a ∧ Defined value b ∧ 0 ≤ Shared.intValue value b
  | .ite c a b => Defined value c ∧ Defined value a ∧ Defined value b
  | .not a => Defined value a
  | .get _ _ | .as _ _ => False

/-- Integer expressions have C's integer value, whatever memory holds. -/
def IntegerExprExpected : Prop :=
  ∀ (value : String → ℤ) (L : Dispatch) (memory : Memory) (e : Expr), Defined value e →
    eval (𝕜 := ℚ) (fun name => some (.compileTime (value name))) L memory e =
      some (.int (Shared.intValue value e))

/-- Each kind of source variable has the value the launch gives it. -/
def SrcVarExpected : Prop :=
  ∀ (binding : Binding) (L : Dispatch) (name : String) (z : ℤ) (q : ℚ) (text : String),
    let value : Option (SrcValue ℚ) := srcVar binding L name
    (∀ offset type, binding name = some (.kernarg offset type) →
      value = MemRead.load L.kernarg offset type) ∧
    (binding name = some (.dispatch (.groups .x)) → value = some (.int L.groups.x)) ∧
    (binding name = some (.dispatch (.groups .y)) → value = some (.int L.groups.y)) ∧
    (binding name = some (.dispatch (.groups .z)) → value = some (.int L.groups.z)) ∧
    (binding name = some (.dispatch (.groupSize .x)) → value = some (.int L.groupSize.x)) ∧
    (binding name = some (.dispatch (.groupSize .y)) → value = some (.int L.groupSize.y)) ∧
    (binding name = some (.dispatch (.groupSize .z)) → value = some (.int L.groupSize.z)) ∧
    (binding name = some (.dispatch .dispatchId) → value = some (.int L.dispatchId.toNat)) ∧
    (binding name = some (.compileTime z) → value = some (.int z)) ∧
    (binding name = some (.compileTimeReal q) → value = some (.real (.ofReal q))) ∧
    (binding name = some (.compileTimeString text) → value = some (.str text)) ∧
    (binding name = none → value = none)

/-- A pointer moves by whole elements, on either side of `+`. Pointers cannot be added. -/
def PointerArithmeticExpected : Prop :=
  ∀ (a b k : ℤ),
    let p : SrcValue ℚ := .pointer a (.float .fp32)
    p.add (.int k) = some (.pointer (a + 4 * k) (.float .fp32)) ∧
    (SrcValue.int k).add p = some (.pointer (a + 4 * k) (.float .fp32)) ∧
    p.sub (.int k) = some (.pointer (a - 4 * k) (.float .fp32)) ∧
    (SrcValue.pointer a (.float .bf16) : SrcValue ℚ).add (.int k) =
      some (.pointer (a + 2 * k) (.float .bf16)) ∧
    p.add (.pointer b (.float .fp32)) = none ∧ p.mul (.int k) = none

/-- C evaluates the second operand of `&&` and `||`, and a branch of `?:`, only where it is needed.
An argument the kernel was compiled without is a false condition. A zero divisor has no value. -/
def EvaluationOrderExpected : Prop :=
  ∀ (binding : Binding) (L : Dispatch) (memory : Memory) (e missing : Expr) (name : String),
    let value (e : Expr) : Option (SrcValue ℚ) := eval binding L memory e
    value missing = none →
    value (.and (.lit 0) missing) = some (.int 0) ∧ value (.and (.lit 3) missing) = none ∧
    value (.or (.lit 3) missing) = some (.int 1) ∧ value (.or (.lit 0) missing) = none ∧
    value (.ite (.lit 3) e missing) = value e ∧ value (.ite (.lit 0) missing e) = value e ∧
    value (.ite missing missing e) = value e ∧
    (binding name = some (.compileTimeString "mean") → value (.ite (.var name) e missing) = value e) ∧
    (binding name = some (.compileTimeString "") → value (.ite (.var name) missing e) = value e) ∧
    value (.div e (.lit 0)) = none ∧ value (.mod e (.lit 0)) = none

/-- Reals from memory multiply and compare as reals, and `2 ^ -k` is a real. -/
def RealExprExpected : Prop :=
  ∀ (binding : Binding) (L : Dispatch) (memory : Memory) (x y : ℚ) (k : ℕ),
    binding "x" = some (.compileTimeReal x) → binding "y" = some (.compileTimeReal y) →
    let value (e : Expr) : Option (SrcValue ℚ) := eval binding L memory e
    value (.mul (.var "x") (.var "y")) = some (.real (.ofReal (x * y))) ∧
    value (.mul (.lit 3) (.var "y")) = some (.real (.ofReal (3 * y))) ∧
    value (.lt (.var "x") (.var "y")) = some (.int (if x < y then 1 else 0)) ∧
    value (.le (.lit 0) (.var "y")) = some (.int (if 0 ≤ y then 1 else 0)) ∧
    value (.pow (.lit 2) (.lit (-((k : ℤ) + 1)))) = some (.real (.ofReal ((2 ^ (k + 1))⁻¹)))

/-- `a[i]` is a bound name of its own or element `i` behind `a`. `as` changes the type alone. -/
def ElementExprExpected : Prop :=
  ∀ (binding : Binding) (L : Dispatch) (memory : Memory) (a k : ℕ) (var : SrcVar),
    let value (e : Expr) : Option (SrcValue ℚ) := eval binding L memory e
    value (.var "p") = some (.pointer a (.int .w32 true)) →
    (binding "p[2]" = none → value (.get (.var "p") (.lit 2)) =
      MemRead.load memory (a + 8) (.int .w32 true)) ∧
    (binding "p[2]" = some var → value (.get (.var "p") (.lit 2)) = srcVar binding L "p[2]") ∧
    value (.as (.float .e4m3fn) (.var "p")) = some (.pointer a (.float .e4m3fn)) ∧
    value (.as (.int 64 false) (.var "p")) = some (.pointer a (.int .w64 false)) ∧
    value (.as (.int 24 false) (.var "p")) = none ∧ value (.as (.float .bf16) (.lit k)) = none

/-- The listed cells are all that an expression's value depends on. -/
def CellsReadComplete : Prop :=
  ∀ (binding : Binding) (L : Dispatch) (one two : Memory) (e : Expr),
    (∀ cell ∈ cellsRead (𝕜 := ℚ) binding L one e, 0 ≤ cell.1 →
      ∀ k < cell.2.bytes, one (cell.1.toNat + k) = two (cell.1.toNat + k)) →
    eval (𝕜 := ℚ) binding L one e = eval binding L two e

/-- Nothing else is listed: an operand C does not evaluate reads no cell. -/
def CellsReadExact : Prop :=
  ∀ (binding : Binding) (L : Dispatch) (memory : Memory) (a : ℕ),
    let element : Expr := .get (.as (.int 32 true) (.var "q")) (.lit 2)
    let cells := cellsRead (𝕜 := ℚ) binding L memory
    eval (𝕜 := ℚ) binding L memory (.var "q") = some (.pointer a .bool) →
    binding "as(q)[2]" = none →
    cells element = [((a : ℤ) + 8, .w32)] ∧ cells (.and (.lit 0) element) = [] ∧
    cells (.or (.lit 1) element) = [] ∧ cells (.ite (.lit 0) element (.lit 7)) = [] ∧
    cells (.ite (.lit 1) element (.lit 7)) = [((a : ℤ) + 8, .w32)] ∧ cells (.var "q") = []

/-! ### Entries -/

/-- The value of each type of entry, over the reals. An entry of an optional tensor that is not
given has no value. -/
def EntryValueExpected : Prop :=
  ∀ (x : ℝ) (z : ℤ) (n : ℕ) (k : Fin 9) (b : BitVec 8) (s : String),
    let value {α : Type} [HasSpecEntryType α] (entry : α) : Option (SrcValue ℝ) := srcValue entry
    value x = some (.real (.ofReal x)) ∧ value (x : WithBot ℝ) = some (.real (.ofReal x)) ∧
    value (⊥ : WithBot ℝ) = some (.real ⊥) ∧ value (x : WithTop ℝ) = some (.real (.ofReal x)) ∧
    value (⊤ : WithTop ℝ) = some (.real ⊤) ∧ value z = some (.int z) ∧ value n = some (.int n) ∧
    value k = some (.int k.val) ∧ value true = some (.int 1) ∧ value false = some (.int 0) ∧
    value b = some (.int b.toNat) ∧ value s = some (.str s) ∧ value (some z) = some (.int z) ∧
    value (none : Option ℤ) = none ∧
    absent ℝ (none : Option ℝ) = true ∧ absent ℝ (some x) = false ∧ absent ℝ x = false

/-- Indices are the tuples below the shape, and an entry is the tensor applied to them. -/
def IndexExpected : Prop :=
  ∀ (m : ℕ) (n : Fin m → ℕ) (x : (i : Fin m) → Fin (n i) → ℚ) (i : Fin m) (j : Fin (n i)),
    entry (.dim m fun i => .dim (n i) fun _ => .scalar) x ⟨i, j, ()⟩ = x i j ∧
    Fintype.card (Index (.dim m fun i => .dim (n i) fun _ => .scalar)) = ∑ i, n i

/-! ### Tolerances -/

/-- An integer and the real of its value are the same number. Nothing else of two kinds is. -/
def SameExpected : Prop :=
  ∀ (k l : ℤ) (x y : ℚ) (type : SrcType),
    let same (a b : SrcValue ℚ) : Prop := SrcValue.Same (some a) (some b)
    (same (.int k) (.int l) ↔ k = l) ∧
    (same (.real (.ofReal x)) (.real (.ofReal y)) ↔ x = y) ∧
    (same (.int k) (.real (.ofReal x)) ↔ x = k) ∧ (same (.real (.ofReal x)) (.int k) ↔ x = k) ∧
    ¬same (.real ⊥) (.real (.ofReal x)) ∧ ¬same (.real ⊥) (.real ⊤) ∧ same (.real ⊥) (.real ⊥) ∧
    ¬same (.pointer k type) (.int k) ∧ ¬SrcValue.Same none (some (.int k : SrcValue ℚ)) ∧
    ¬SrcValue.Same (some (.int k : SrcValue ℚ)) none

/-- Each tolerance over stored reals `a` and specified reals `b` is its test's inequality. -/
def ToleranceExpected : Prop :=
  ∀ (n : ℕ) (a b s : Fin n → ℝ) (p q : ℚ) (formats : Fin n → FloatFormat),
    let real (x : Fin n → ℝ) (i : Fin n) : Option (SrcValue ℝ) := some (.real (.ofReal (x i)))
    let holds (tolerance : Option Tolerance) : Prop :=
      ToleranceHolds tolerance (real a) (real b) (real s) (fun i => some (formats i))
    let meanSquare := (∑ i, b i ^ 2) / n
    (holds none ↔ a = b) ∧ (holds (some .intermediate) ↔ a = b) ∧
    (holds (some (.allclose p q)) ↔ ∀ i, |a i - b i| ≤ p + q * |b i|) ∧
    (holds (some (.scaled p q)) ↔ ∀ i, |a i - b i| ≤ p * |s i| + q) ∧
    (holds (some (.calcDiff p)) ↔ ∑ i, (a i - b i) ^ 2 ≤ p * ∑ i, (a i ^ 2 + b i ^ 2)) ∧
    (holds (some (.relMax p q)) ↔
      (∀ i, (a i - b i) ^ 2 ≤ (p : ℝ) ^ 2 * max meanSquare (b i ^ 2)) ∧
        ∑ i, (a i - b i) ^ 2 / max meanSquare (b i ^ 2) ≤ n * (q : ℝ) ^ 2) ∧
    (holds (some (.byFormat [(.bf16, .allclose p q), (.fp16, .scaled p q), (.e5m2, .calcDiff p)])) ↔
      ∀ i, if formats i = .bf16 then |a i - b i| ≤ p + q * |b i|
        else if formats i = .fp16 then |a i - b i| ≤ p * |s i| + q
        else formats i ≠ .e5m2 ∧ a i = b i)

/-- No tolerance, however wide, accepts a missing or infinite element for a finite one, or a finite
one for an infinite one. -/
def ToleranceRejects : Prop :=
  ∀ (tolerance : Option Tolerance) (x : ℝ)
    (scale : Fin 1 → Option (SrcValue ℝ)) (format : Fin 1 → Option FloatFormat),
    let finite : Option (SrcValue ℝ) := some (.real (.ofReal x))
    let infinite : Option (SrcValue ℝ) := some (.real ⊥)
    let holds (stored exact : Option (SrcValue ℝ)) : Prop :=
      ToleranceHolds tolerance (fun _ : Fin 1 => stored) (fun _ => exact) scale format
    ¬holds none finite ∧ ¬holds infinite finite ∧ ¬holds finite infinite

/-! ### Views -/

/-- A row-major matrix of binary32 behind a pointer argument at offset 0, with an `i32` stride at
offset 8: element `(i, j)` is the word at `X + 4 * (i * stride + j)`. -/
def MatrixViewExpected : Prop :=
  ∀ (m n : ℕ) (x : Fin m → Fin n → ℝ) (L : Dispatch) (memory : Memory),
    let binding := Binding.ofVars [("X", .kernarg 0 (.pointer (.float .fp32))),
      ("stride", .kernarg 8 (.int .w32 true))]
    let view : TensorLayout (Fin m → Fin n → ℝ) :=
      { shape := .dim m fun _ => .dim n fun _ => .scalar, tensor := id, var := fun _ _ => .var "X"
        f_layout := some fun i j => .add (.mul (.lit (i : ℕ)) (.var "stride")) (.lit (j : ℕ)) }
    let address (i : Fin m) (j : Fin n) : ℤ :=
      (L.kernarg.read 4 ++ L.kernarg.read 0).toNat + 4 * (i * (L.kernarg.read 8).toInt + j)
    lower (𝕜 := ℝ) binding L [view] x memory ↔ ∀ i j, 0 ≤ address i j ∧ ∃ q : ℚ, x i j = q ∧
      registerValue (F32.decode (memory.read (address i j).toNat)) = some (.ofReal q)

/-- Every listed view must hold. An argument without a layout is its own value. An optional tensor
that is not given says nothing of memory. -/
def ViewListExpected : Prop :=
  ∀ (L : Dispatch) (memory : Memory) (z : ℤ) (given : Option ℤ),
    let binding := Binding.ofVars [("n", .kernarg 0 (.int .w32 true)),
      ("p", .kernarg 8 (.pointer (.int .w32 true)))]
    let scalar : TensorLayout (ℤ × Option ℤ) :=
      { shape := .scalar, tensor := Prod.fst, var := .var "n", f_layout := none }
    let optional : TensorLayout (ℤ × Option ℤ) :=
      { shape := .scalar, tensor := Prod.snd, var := .var "p", f_layout := some (.lit 1) }
    let address := (L.kernarg.read 12 ++ L.kernarg.read 8).toNat + 4
    (lower (𝕜 := ℚ) binding L [scalar, optional] (z, given) memory ↔
      (L.kernarg.read 0).toInt = z ∧ ∀ y, given = some y → (memory.read address).toInt = y)

/-- Element `i` of a binary32 vector behind the pointer argument at offset 0, as the word there. -/
def StoredWord (L : Dispatch) (memory : Memory) (i : ℕ) (stored : ℚ) : Prop :=
  registerValue (F32.decode (memory.read
    ((L.kernarg.read 4 ++ L.kernarg.read 0).toNat + 4 * i))) = some (.ofReal stored)

/-- A bound relative to a scale takes each element's scale from the specification's values. Without
a scale only the floor is left. The specified value enters the bound nowhere else. -/
def ScaledViewExpected : Prop :=
  ∀ (n : ℕ) (exact scale : Fin n → ℝ) (tol floor : ℚ) (L : Dispatch) (memory : Memory),
    let binding := Binding.ofVars [("Y", .kernarg 0 (.pointer (.float .fp32)))]
    let view (scale : Option ((Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)) :
        TensorLayout ((Fin n → ℝ) × (Fin n → ℝ)) :=
      { shape := .dim n fun _ => .scalar, tensor := Prod.fst, var := fun _ => .var "Y"
        f_layout := some fun i => .lit (i : ℕ), tolerance := some (.scaled tol floor), scale }
    (lower (𝕜 := ℝ) binding L [view (some Prod.snd)] (exact, scale) memory ↔
      ∀ i : Fin n, ∃ stored : ℚ, StoredWord L memory i stored ∧
        |stored - exact i| ≤ tol * |scale i| + floor) ∧
    (lower (𝕜 := ℝ) binding L [view none] (exact, scale) memory ↔
      ∀ i : Fin n, ∃ stored : ℚ, StoredWord L memory i stored ∧ |stored - exact i| ≤ floor)

/-- A tolerance by format is chosen for each element by the pointer it is stored through. Here
element 0 is behind a binary32 pointer and element 1 behind a BF16 pointer. A format without a
choice, here FP16, must hold the value exactly. -/
def ByFormatViewExpected : Prop :=
  ∀ (exact scale : Fin 2 → ℝ) (tol floor atol rtol : ℚ) (L : Dispatch) (memory : Memory),
    let binding (second : FloatFormat) := Binding.ofVars
      [("Y", .kernarg 0 (.pointer (.float .fp32))), ("Z", .kernarg 8 (.pointer (.float second)))]
    let view : TensorLayout ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
      { shape := .dim 2 fun _ => .scalar, tensor := Prod.fst
        var := fun i => if i = 0 then .var "Y" else .var "Z", f_layout := some fun _ => .lit 0
        tolerance := some (.byFormat [(.bf16, .allclose atol rtol), (.fp32, .scaled tol floor)])
        scale := some Prod.snd }
    let half : BitVec 16 :=
      let address := (L.kernarg.read 12 ++ L.kernarg.read 8).toNat
      memory (address + 1) ++ memory address
    let first := ∃ stored : ℚ, StoredWord L memory 0 stored ∧
      |stored - exact 0| ≤ tol * |scale 0| + floor
    (lower (𝕜 := ℝ) (binding .bf16) L [view] (exact, scale) memory ↔ first ∧
      ∃ stored : ℚ, registerValue (FloatCode.decode .bf16 half) = some (.ofReal stored) ∧
        |stored - exact 1| ≤ atol + rtol * |exact 1|) ∧
    (lower (𝕜 := ℝ) (binding .fp16) L [view] (exact, scale) memory ↔ first ∧
      ∃ stored : ℚ, registerValue (FloatCode.decode .fp16 half) = some (.ofReal stored) ∧
        stored = exact 1)

end AMDGPU.Lowering.Contract
