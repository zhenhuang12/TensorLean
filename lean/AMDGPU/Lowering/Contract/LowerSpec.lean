import AMDGPU.Lowering.Contract.BindingSpec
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

/-- What the names of the extended reals stand for, and which of them is a finite real. -/
def ExtRealExpected : Prop :=
  ∀ {𝕜 : Type} (x : 𝕜),
    ExtReal.ofReal x = ((x : WithTop 𝕜) : WithBot (WithTop 𝕜)) ∧
    (ExtReal.ofReal x).toReal? = some x ∧
    ExtReal.toReal? (⊤ : ExtReal 𝕜) = none ∧ ExtReal.toReal? (⊥ : ExtReal 𝕜) = none

/-- A rational number, or an infinity, in the specification's field. -/
def inField {𝕜 : Type} [RatCast 𝕜] : ExtReal ℚ → ExtReal 𝕜
  | none => ⊥
  | some none => ⊤
  | some (some q) => .ofReal (q : 𝕜)

/-- The number in `count` bytes from `address`, the lowest byte first. -/
def littleEndian (memory : Memory) (address : ℕ) : ℕ → ℕ
  | 0 => 0
  | count + 1 => (memory address).toNat + 256 * littleEndian memory (address + 1) count

/-- Every type is loaded from its bytes. Memory is little-endian. Integers of each width are two's
complement or unsigned, a flag is a byte and a pointer 64 bits. A float is the number its code
stands for. A NaN is no value, and neither is a format without a whole number of bytes. -/
def LoadExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] (memory : Memory) (address : ℕ),
    let load (type : SrcType) : Option (SrcValue 𝕜) := MemRead.load memory address type
    let half : BitVec 16 := memory (address + 1) ++ memory address
    let word : Word := memory.read address
    let double : BitVec 64 := memory.read (address + 4) ++ word
    load (.int .w8 true) = some (.int (memory address).toInt) ∧
    load (.int .w8 false) = some (.int (memory address).toNat) ∧
    load (.int .w16 true) = some (.int half.toInt) ∧
    load (.int .w16 false) = some (.int half.toNat) ∧
    load (.int .w32 true) = some (.int word.toInt) ∧
    load (.int .w32 false) = some (.int word.toNat) ∧
    load (.int .w64 true) = some (.int double.toInt) ∧
    load (.int .w64 false) = some (.int double.toNat) ∧
    load .bool = some (.int (memory address).toNat) ∧
    (∀ target, load (.pointer target) = some (.pointer double.toNat target)) ∧
    ∀ format, load (.float format) = (storedBytes (.float format)).bind fun count =>
      (registerValue (FloatCode.decode format (.ofNat _ (littleEndian memory address count)))).map
        fun value => .real (inField value)

/-- A place before address zero holds nothing, and only a pointer can be read through. -/
def DerefExpected : Prop :=
  ∀ {𝕜 μ : Type} [MemRead μ 𝕜] (memory : μ) (address : ℕ) (type : SrcType) (k : ℤ),
    deref memory (some (.pointer address type) : Option (SrcValue 𝕜)) =
      MemRead.load memory address type ∧
    (k < 0 → deref memory (some (.pointer k type) : Option (SrcValue 𝕜)) = none) ∧
    deref memory (some (.int k) : Option (SrcValue 𝕜)) = none ∧
    deref memory (none : Option (SrcValue 𝕜)) = none

/-- In any memory, only a pointer is read through, and only at or after address zero. -/
def DerefExact : Prop :=
  ∀ {𝕜 μ : Type} [MemRead μ 𝕜] (memory : μ),
    (∀ (address : ℕ) type, deref memory (some (.pointer address type) : Option (SrcValue 𝕜)) =
      MemRead.load memory address type) ∧
    (∀ (address : ℤ) type, address < 0 →
      deref memory (some (.pointer address type) : Option (SrcValue 𝕜)) = none) ∧
    ∀ value : Option (SrcValue 𝕜), (∀ address type, value ≠ some (.pointer address type)) →
      deref memory value = none

/-- Exact memory returns the stored real in its own format and nothing in another. A float that has no
exact value, and every value of another type, is read from the bytes. -/
def ExactMemoryExpected : Prop :=
  ∀ (memory : ExactMemory ℝ) (address : ℕ),
    (∀ (stored : FloatFormat) (x : ExtReal ℝ), memory.exact address = some (stored, x) →
      MemRead.load memory address (.float stored) = some (SrcValue.real x) ∧
      ∀ format ≠ stored,
        (MemRead.load memory address (.float format) : Option (SrcValue ℝ)) = none) ∧
    ∀ type : SrcType, memory.exact address = none ∨ (∀ format, type ≠ .float format) →
      (MemRead.load memory address type : Option (SrcValue ℝ)) =
        MemRead.load memory.bytes address type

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
  ∀ {𝕜 μ : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] (value : String → ℤ) (L : Dispatch)
    (memory : μ) (e : Expr), Defined value e →
    eval (𝕜 := 𝕜) (fun name => some (.compileTime (value name))) L memory e =
      some (.int (Shared.intValue value e))

/-- Each kind of source variable has the value the launch gives it. -/
def SrcVarExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] (binding : Binding) (L : Dispatch) (name : String) (z : ℤ) (q : ℚ)
    (text : String),
    let value : Option (SrcValue 𝕜) := srcVar binding L name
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
    (binding name = some (.compileTimeReal q) → value = some (.real (.ofReal (q : 𝕜)))) ∧
    (binding name = some (.compileTimeString text) → value = some (.str text)) ∧
    (binding name = none → value = none)

/-- The pointer `k` elements after address `a`. A target without a size has no elements to count. -/
def movedPointer {𝕜 : Type} (a k : ℤ) (target : SrcType) : Option (SrcValue 𝕜) :=
  (storedBytes target).map fun bytes => .pointer (a + bytes * k) target

/-- A pointer to any type moves by whole elements, on either side of `+`. Integers add as integers.
Any other two values, such as two pointers or a real and an integer, have no sum or difference. -/
def PointerArithmeticExpected : Prop :=
  (∀ {𝕜 : Type} (u v : SrcValue 𝕜), u.add v = match u, v with
    | .int a, .int b => some (.int (a + b))
    | .pointer a target, .int k | .int k, .pointer a target => movedPointer a k target
    | _, _ => none) ∧
  (∀ {𝕜 : Type} (u v : SrcValue 𝕜), u.sub v = match u, v with
    | .int a, .int b => some (.int (a - b))
    | .pointer a target, .int k => movedPointer a (-k) target
    | _, _ => none) ∧
  ∀ {𝕜 μ : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] (binding : Binding) (L : Dispatch)
    (memory : μ) (a b : Expr),
    let value (e : Expr) : Option (SrcValue 𝕜) := eval binding L memory e
    value (.add a b) = (value a).bind (fun u => (value b).bind fun v => u.add v) ∧
    value (.sub a b) = (value a).bind (fun u => (value b).bind fun v => u.sub v)

/-- A value C can use as an integer: an integer, or a pointer by its address. -/
def wholeValue {𝕜 : Type} : Option (SrcValue 𝕜) → Option ℤ
  | some (.int k) | some (.pointer k _) => some k
  | _ => none

/-- A value usable as a real: an integer or a finite real. -/
def realValue {𝕜 : Type} [IntCast 𝕜] : Option (SrcValue 𝕜) → Option 𝕜
  | some (.int k) => some (k : 𝕜)
  | some (.real (some (some x))) => some x
  | _ => none

/-- An operation on two integers, without a value where an operand is none. -/
def onIntegers {𝕜 : Type} (op : ℤ → ℤ → Option (SrcValue 𝕜)) (a b : Option (SrcValue 𝕜)) :
    Option (SrcValue 𝕜) :=
  match wholeValue a, wholeValue b with
  | some x, some y => op x y
  | _, _ => none

/-- A comparison of two integers, or else of two finite reals. -/
def onNumbers {𝕜 : Type} [IntCast 𝕜] (ints : ℤ → ℤ → Bool) (reals : 𝕜 → 𝕜 → Bool)
    (a b : Option (SrcValue 𝕜)) : Option (SrcValue 𝕜) :=
  match wholeValue a, wholeValue b with
  | some x, some y => some (.int (if ints x y then 1 else 0))
  | _, _ => match realValue a, realValue b with
    | some x, some y => some (.int (if reals x y then 1 else 0))
    | _, _ => none

/-- Every operator on operands of any value. `==`, `!=`, `/`, `%`, `!`, `&&` and `||` are for
integers and pointers, and have no value for a real or a name. `<` and `<=` also compare finite
reals. A product with an infinity, a pointer or a name has no value. A negative power is the
rational power of its base. -/
def OperatorsExpected : Prop :=
  ∀ {𝕜 μ : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] (binding : Binding) (L : Dispatch)
    (memory : μ) (a b : Expr),
    let value (e : Expr) : Option (SrcValue 𝕜) := eval binding L memory e
    let truth (holds : Bool) : Option (SrcValue 𝕜) := some (.int (if holds then 1 else 0))
    value (.eq a b) = onIntegers (fun x y => truth (x = y)) (value a) (value b) ∧
    value (.ne a b) = onIntegers (fun x y => truth (x ≠ y)) (value a) (value b) ∧
    value (.lt a b) = onNumbers (fun x y => x < y) (fun x y => x < y) (value a) (value b) ∧
    value (.le a b) = onNumbers (fun x y => x ≤ y) (fun x y => x ≤ y) (value a) (value b) ∧
    value (.div a b) =
      onIntegers (fun x y => if y = 0 then none else some (.int (x.tdiv y))) (value a) (value b) ∧
    value (.mod a b) =
      onIntegers (fun x y => if y = 0 then none else some (.int (x.tmod y))) (value a) (value b) ∧
    value (.pow a b) = onIntegers (fun x y =>
      if 0 ≤ y then some (.int (x ^ y.toNat)) else some (.real (.ofReal (((x : ℚ) ^ y : ℚ) : 𝕜))))
        (value a) (value b) ∧
    value (.not a) = (wholeValue (value a)).bind (fun x => truth (x = 0)) ∧
    value (.and a b) = (wholeValue (value a)).bind (fun x =>
      if x = 0 then truth false else (wholeValue (value b)).bind fun y => truth (y ≠ 0)) ∧
    value (.or a b) = (wholeValue (value a)).bind (fun x =>
      if x ≠ 0 then truth true else (wholeValue (value b)).bind fun y => truth (y ≠ 0)) ∧
    value (.mul a b) = match value a, value b with
      | some (.int x), some (.int y) => some (.int (x * y))
      | u, v => (realValue u).bind fun x => (realValue v).bind fun y => some (.real (.ofReal (x * y)))

/-- A cast keeps a pointer's address and gives it the named type, for every float format and for
integers of each width and sign. No other width has a type, and only a pointer can be cast. -/
def CastExpected : Prop :=
  ∀ {𝕜 μ : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] (binding : Binding) (L : Dispatch)
    (memory : μ) (p : Expr),
    let value (e : Expr) : Option (SrcValue 𝕜) := eval binding L memory e
    let retyped (type : SrcType) : Option (SrcValue 𝕜) :=
      match value p with
      | some (.pointer address _) => some (.pointer address type)
      | _ => none
    (∀ format, value (.as (.float format) p) = retyped (.float format)) ∧
    (∀ signed, value (.as (.int 8 signed) p) = retyped (.int .w8 signed) ∧
      value (.as (.int 16 signed) p) = retyped (.int .w16 signed) ∧
      value (.as (.int 32 signed) p) = retyped (.int .w32 signed) ∧
      value (.as (.int 64 signed) p) = retyped (.int .w64 signed)) ∧
    ∀ bits signed, bits ∉ [8, 16, 32, 64] → value (.as (.int bits signed) p) = none

/-- C evaluates the second operand of `&&` and `||`, and a branch of `?:`, only where it is needed.
An argument the kernel was compiled without is a false condition. A zero divisor has no value. -/
def EvaluationOrderExpected : Prop :=
  ∀ {𝕜 μ : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] (binding : Binding) (L : Dispatch)
    (memory : μ) (e missing : Expr) (name : String),
    let value (e : Expr) : Option (SrcValue 𝕜) := eval binding L memory e
    value missing = none →
    value (.and (.lit 0) missing) = some (.int 0) ∧ value (.and (.lit 3) missing) = none ∧
    value (.or (.lit 3) missing) = some (.int 1) ∧ value (.or (.lit 0) missing) = none ∧
    value (.ite (.lit 3) e missing) = value e ∧ value (.ite (.lit 0) missing e) = value e ∧
    value (.ite missing missing e) = value e ∧
    (binding name = some (.compileTimeString "mean") → value (.ite (.var name) e missing) = value e) ∧
    (binding name = some (.compileTimeString "") → value (.ite (.var name) missing e) = value e) ∧
    value (.div e (.lit 0)) = none ∧ value (.mod e (.lit 0)) = none

/-- The expressions that are no operator, for operands of any value. A condition is a whole number or
a name. A missing one is false, and a real is no condition. An array element that the binding does not
list by name is read through the array's pointer, moved by the index. -/
def ChoiceExact : Prop :=
  ∀ {𝕜 μ : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] (binding : Binding) (L : Dispatch)
    (memory : μ) (a b c : Expr) (name : String) (k : ℤ),
    let value (e : Expr) : Option (SrcValue 𝕜) := eval binding L memory e
    value (.var name) = srcVar binding L name ∧ value (.lit k) = some (.int k) ∧
    value (.ite c a b) = (match value c with
      | none => value b
      | some (.str text) => if text = "" then value b else value a
      | some (.int x) | some (.pointer x _) => if x = 0 then value b else value a
      | some (.real _) => none) ∧
    value (.get a b) = if (binding (Expr.get a b).toString).isSome
      then srcVar binding L (Expr.get a b).toString
      else deref memory ((value a).bind fun u => (value b).bind fun v => u.add v)

/-- Reals from memory multiply and compare as reals, and `2 ^ -k` is a real. -/
def RealExprExpected : Prop :=
  ∀ {𝕜 μ : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] (binding : Binding) (L : Dispatch)
    (memory : μ) (x y : ℚ) (k : ℕ),
    binding "x" = some (.compileTimeReal x) → binding "y" = some (.compileTimeReal y) →
    let value (e : Expr) : Option (SrcValue 𝕜) := eval binding L memory e
    value (.mul (.var "x") (.var "y")) = some (.real (.ofReal ((x : 𝕜) * y))) ∧
    value (.mul (.lit 3) (.var "y")) = some (.real (.ofReal (3 * (y : 𝕜)))) ∧
    value (.lt (.var "x") (.var "y")) = some (.int (if (x : 𝕜) < y then 1 else 0)) ∧
    value (.le (.lit 0) (.var "y")) = some (.int (if (0 : 𝕜) ≤ y then 1 else 0)) ∧
    value (.pow (.lit 2) (.lit (-((k : ℤ) + 1)))) = some (.real (.ofReal (((2 ^ (k + 1))⁻¹ : ℚ) : 𝕜)))

/-- `a[i]` is a bound name of its own or element `i` behind `a`. `as` changes the type alone. -/
def ElementExprExpected : Prop :=
  ∀ {𝕜 μ : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] (binding : Binding) (L : Dispatch)
    (memory : μ) (a k : ℕ) (var : SrcVar),
    let value (e : Expr) : Option (SrcValue 𝕜) := eval binding L memory e
    value (.var "p") = some (.pointer a (.int .w32 true)) →
    (binding "p[2]" = none → value (.get (.var "p") (.lit 2)) =
      MemRead.load memory (a + 8) (.int .w32 true)) ∧
    (binding "p[2]" = some var → value (.get (.var "p") (.lit 2)) = srcVar binding L "p[2]") ∧
    value (.as (.float .e4m3fn) (.var "p")) = some (.pointer a (.float .e4m3fn)) ∧
    value (.as (.int 64 false) (.var "p")) = some (.pointer a (.int .w64 false)) ∧
    value (.as (.int 24 false) (.var "p")) = none ∧ value (.as (.float .bf16) (.lit k)) = none

/-- The listed cells are all that an expression's value depends on: any memory that loads the same from
them, as each type of their width, and memory whose bytes there are the same. -/
def CellsReadComplete : Prop :=
  (∀ {𝕜 μ : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] (binding : Binding) (L : Dispatch)
    (one two : μ) (e : Expr),
    (∀ cell ∈ cellsRead (𝕜 := 𝕜) binding L one e, 0 ≤ cell.1 →
      ∀ type : SrcType, type.width? = some cell.2 →
        (MemRead.load one cell.1.toNat type : Option (SrcValue 𝕜)) =
          MemRead.load two cell.1.toNat type) →
    eval (𝕜 := 𝕜) binding L one e = eval binding L two e) ∧
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] (binding : Binding) (L : Dispatch) (one two : Memory)
    (e : Expr),
    (∀ cell ∈ cellsRead (𝕜 := 𝕜) binding L one e, 0 ≤ cell.1 →
      ∀ k < cell.2.bytes, one (cell.1.toNat + k) = two (cell.1.toNat + k)) →
    eval (𝕜 := 𝕜) binding L one e = eval binding L two e

/-- Which cells C reads to evaluate an expression, with their widths. A bound `a[i]` is an argument
and reads none. An operand that is not evaluated reads none. -/
inductive Reads (𝕜 : Type) {μ : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] (binding : Binding)
    (L : Dispatch) (memory : μ) : Expr → ℤ × Width → Prop
  | array {a i cell} (unbound : binding (Expr.get a i).toString = none)
      (read : Reads 𝕜 binding L memory a cell) : Reads 𝕜 binding L memory (.get a i) cell
  | index {a i cell} (unbound : binding (Expr.get a i).toString = none)
      (read : Reads 𝕜 binding L memory i cell) : Reads 𝕜 binding L memory (.get a i) cell
  | element {a i u v address target width} (unbound : binding (Expr.get a i).toString = none)
      (base : eval (𝕜 := 𝕜) binding L memory a = some u)
      (offset : eval (𝕜 := 𝕜) binding L memory i = some v)
      (place : u.add v = some (.pointer address target)) (sized : target.width? = some width) :
      Reads 𝕜 binding L memory (.get a i) (address, width)
  | operand {a b e x cell} (strict : e ∈ [Expr.add a b, .sub a b, .mul a b, .div a b, .mod a b,
        .lt a b, .le a b, .eq a b, .ne a b, .pow a b]) (either : x = a ∨ x = b)
      (read : Reads 𝕜 binding L memory x cell) : Reads 𝕜 binding L memory e cell
  | cast {type p cell} (read : Reads 𝕜 binding L memory p cell) : Reads 𝕜 binding L memory (.as type p) cell
  | not {a cell} (read : Reads 𝕜 binding L memory a cell) : Reads 𝕜 binding L memory (.not a) cell
  | left {a b e cell} (guarded : e = .and a b ∨ e = .or a b) (read : Reads 𝕜 binding L memory a cell) :
      Reads 𝕜 binding L memory e cell
  | andRight {a b x cell} (first : wholeValue (eval (𝕜 := 𝕜) binding L memory a) = some x) (holds : x ≠ 0)
      (read : Reads 𝕜 binding L memory b cell) : Reads 𝕜 binding L memory (.and a b) cell
  | orRight {a b cell} (first : wholeValue (eval (𝕜 := 𝕜) binding L memory a) = some 0)
      (read : Reads 𝕜 binding L memory b cell) : Reads 𝕜 binding L memory (.or a b) cell
  | condition {c a b cell} (read : Reads 𝕜 binding L memory c cell) :
      Reads 𝕜 binding L memory (.ite c a b) cell
  | whole {c a b x cell} (chosen : wholeValue (eval (𝕜 := 𝕜) binding L memory c) = some x)
      (read : Reads 𝕜 binding L memory (if x ≠ 0 then a else b) cell) :
      Reads 𝕜 binding L memory (.ite c a b) cell
  | named {c a b name cell} (chosen : eval (𝕜 := 𝕜) binding L memory c = some (.str name))
      (read : Reads 𝕜 binding L memory (if name = "" then b else a) cell) :
      Reads 𝕜 binding L memory (.ite c a b) cell
  | absent {c a b cell} (chosen : eval (𝕜 := 𝕜) binding L memory c = none)
      (read : Reads 𝕜 binding L memory b cell) : Reads 𝕜 binding L memory (.ite c a b) cell

/-- The cells listed for any expression are exactly those C reads. -/
def CellsReadExact : Prop :=
  ∀ {𝕜 μ : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] (binding : Binding) (L : Dispatch)
    (memory : μ) (e : Expr) (cell : ℤ × Width),
    cell ∈ cellsRead (𝕜 := 𝕜) binding L memory e ↔ Reads 𝕜 binding L memory e cell

/-- An element through a cast, alone and behind operators that skip it, and where the binding lists
the element by its own name. -/
def CellsReadCases : Prop :=
  ∀ {𝕜 μ : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] (binding : Binding) (L : Dispatch)
    (memory : μ) (a : ℕ) (var : SrcVar),
    let element : Expr := .get (.as (.int 32 true) (.var "q")) (.lit 2)
    let cells := cellsRead (𝕜 := 𝕜) binding L memory
    eval (𝕜 := 𝕜) binding L memory (.var "q") = some (.pointer a .bool) →
    (binding "as(q)[2]" = none →
      cells element = [((a : ℤ) + 8, .w32)] ∧ cells (.and (.lit 0) element) = [] ∧
      cells (.or (.lit 1) element) = [] ∧ cells (.ite (.lit 0) element (.lit 7)) = [] ∧
      cells (.ite (.lit 1) element (.lit 7)) = [((a : ℤ) + 8, .w32)] ∧ cells (.var "q") = []) ∧
    (binding "as(q)[2]" = some var → cells element = [])

/-! ### Entries -/

/-- The value of each type of entry, over the reals. An entry of an optional tensor that is not
given has no value. -/
def EntryValueExpected : Prop :=
  ∀ (x : ℝ) (z : ℤ) (n size width : ℕ) (k : Fin size) (b : BitVec width) (s : String),
    let value {α : Type} [HasSpecEntryType α] (entry : α) : Option (SrcValue ℝ) := srcValue entry
    value x = some (.real (.ofReal x)) ∧ value (x : WithBot ℝ) = some (.real (.ofReal x)) ∧
    value (⊥ : WithBot ℝ) = some (.real ⊥) ∧ value (x : WithTop ℝ) = some (.real (.ofReal x)) ∧
    value (⊤ : WithTop ℝ) = some (.real ⊤) ∧ value z = some (.int z) ∧ value n = some (.int n) ∧
    value k = some (.int k.val) ∧ value true = some (.int 1) ∧ value false = some (.int 0) ∧
    value b = some (.int b.toNat) ∧ value s = some (.str s) ∧ value (some z) = some (.int z) ∧
    value (none : Option ℤ) = none ∧
    absent ℝ (none : Option ℝ) = true ∧ absent ℝ (some x) = false ∧ absent ℝ x = false

/-- The value of an entry by the type its view records, for every type and over any field. An
optional entry has the value of what it holds, however deeply it is nested. -/
def EntryTypesExpected : Prop :=
  ∀ {𝕜 : Type},
    (∀ x : 𝕜, entryValue (𝕜 := 𝕜) .real x = some (.real (.ofReal x))) ∧
    (∀ x : 𝕜, entryValue (𝕜 := 𝕜) .extendedReal (x : WithBot 𝕜) = some (.real (.ofReal x))) ∧
    entryValue (𝕜 := 𝕜) .extendedReal (⊥ : WithBot 𝕜) = some (.real ⊥) ∧
    (∀ x : 𝕜, entryValue (𝕜 := 𝕜) .upperExtendedReal (x : WithTop 𝕜) = some (.real (.ofReal x))) ∧
    entryValue (𝕜 := 𝕜) .upperExtendedReal (⊤ : WithTop 𝕜) = some (.real ⊤) ∧
    (∀ k : ℤ, entryValue (𝕜 := 𝕜) .integer k = some (.int k)) ∧
    (∀ k : ℕ, entryValue (𝕜 := 𝕜) .natural k = some (.int k)) ∧
    (∀ size (k : Fin size), entryValue (𝕜 := 𝕜) (.index size) k = some (.int k.val)) ∧
    (entryValue (𝕜 := 𝕜) .boolean true = some (.int 1) ∧
      entryValue (𝕜 := 𝕜) .boolean false = some (.int 0)) ∧
    (∀ width (b : BitVec width), entryValue (𝕜 := 𝕜) (.bits width) b = some (.int b.toNat)) ∧
    (∀ text : String, entryValue (𝕜 := 𝕜) .string text = some (.str text)) ∧
    ∀ inner : SpecEntryType,
      entryValue (𝕜 := 𝕜) (.optional inner) (none : Option (inner.type 𝕜)) = none ∧
      ∀ x : inner.type 𝕜, entryValue (𝕜 := 𝕜) (.optional inner) (some x : Option (inner.type 𝕜)) =
        entryValue inner x

/-- An entry has the value of its recorded type, if it is of that type, and else none. It is absent
exactly where that type is optional and the entry has no value. -/
def RecordedEntryExpected : Prop :=
  ∀ {𝕜 α : Type} [HasSpecEntryType α] (x : α),
    let type : SpecEntryType := HasSpecEntryType.specEntryType (α := α)
    (∀ same : α = type.type 𝕜, srcValue (𝕜 := 𝕜) x = entryValue type (cast same x)) ∧
    (α ≠ type.type 𝕜 → srcValue (𝕜 := 𝕜) x = none) ∧
    (absent 𝕜 x = true ↔ (∃ inner, type = .optional inner) ∧ srcValue (𝕜 := 𝕜) x = none)

/-- An optional of any type a specification can hold, itself optional or not. -/
def OptionalEntryExpected : Prop :=
  ∀ {𝕜 α : Type} [HasSpecEntryType α], α = (HasSpecEntryType.specEntryType (α := α)).type 𝕜 →
    srcValue (𝕜 := 𝕜) (none : Option α) = none ∧ absent 𝕜 (none : Option α) = true ∧
    ∀ x : α, srcValue (𝕜 := 𝕜) (some x) = srcValue x ∧
      (absent 𝕜 (some x) = true ↔ srcValue (𝕜 := 𝕜) x = none)

/-- An index is an element's place in each dimension, and a tensor has as many as its rows together. -/
def EveryIndexExpected : Prop :=
  ∀ {α : Type} (size : ℕ) (rest : Fin size → Shape),
    (∀ x : α, entry .scalar x () = x) ∧
    (∀ (x : (i : Fin size) → (rest i).Tensor α) (i : Fin size) (inner : Index (rest i)),
      entry (.dim size rest) x ⟨i, inner⟩ = entry (rest i) (x i) inner) ∧
    Fintype.card (Index .scalar) = 1 ∧
    Fintype.card (Index (.dim size rest)) = ∑ i, Fintype.card (Index (rest i))

/-- Indices are the tuples below the shape, and an entry is the tensor applied to them. -/
def IndexExpected : Prop :=
  ∀ {α : Type} (m : ℕ) (n : Fin m → ℕ) (x : (i : Fin m) → Fin (n i) → α) (i : Fin m) (j : Fin (n i)),
    entry (.dim m fun i => .dim (n i) fun _ => .scalar) x ⟨i, j, ()⟩ = x i j ∧
    Fintype.card (Index (.dim m fun i => .dim (n i) fun _ => .scalar)) = ∑ i, n i

/-! ### Tolerances -/

/-- Two values are the same when they are equal, or an integer and the real of its value. This holds
for every two values, so a name is the same only as itself and an infinity only as itself. A missing
value is the same only as a missing one. -/
def SameExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜],
    (∀ u v : SrcValue 𝕜, SrcValue.Same (some u) (some v) ↔ u = v ∨
      ∃ k : ℤ, (u = .int k ∧ v = .real (.ofReal (k : 𝕜))) ∨
        (u = .real (.ofReal (k : 𝕜)) ∧ v = .int k)) ∧
    (∀ u : SrcValue 𝕜, ¬SrcValue.Same none (some u) ∧ ¬SrcValue.Same (some u) none) ∧
    SrcValue.Same (none : Option (SrcValue 𝕜)) none

section
variable {𝕜 : Type} [Field 𝕜]

/-- Equal values, or an integer and the real of its value. -/
def SameNumber (u v : Option (SrcValue 𝕜)) : Prop :=
  u = v ∨ ∃ k : ℤ, (u = some (.int k) ∧ v = some (.real (.ofReal (k : 𝕜)))) ∨
    (u = some (.real (.ofReal (k : 𝕜))) ∧ v = some (.int k))

/-- The number a value is: an integer or a finite real. -/
def numberIn : Option (SrcValue 𝕜) → Option 𝕜
  | some (.int k) => some (k : 𝕜)
  | some (.real (some (some x))) => some x
  | _ => none

/-- A stored element is compared with the specified one as the numbers `a` and `b`, if the
specification has a number. Otherwise the two are the same and do not differ. -/
def Compared (stored exact : Option (SrcValue 𝕜)) (a b : 𝕜) : Prop :=
  (numberIn exact = some b ∧ numberIn stored = some a) ∨
    (numberIn exact = none ∧ SameNumber stored exact ∧ a = 0 ∧ b = 0)

/-- An element's scale is a number, and 0 where it has none. -/
def ScaleIs (scale : Option (SrcValue 𝕜)) (s : 𝕜) : Prop :=
  numberIn scale = some s ∨ (numberIn scale = none ∧ s = 0)

variable [LinearOrder 𝕜]

/-- Each test's inequality between stored numbers `a` and specified numbers `b`. By format, an element
has the first choice of the format it is stored in and is exact without one. A choice that is a test
of the whole tensor, or by format again, accepts nothing. -/
def Within {ι : Type} [Fintype ι] (tolerance : Tolerance) (a b s : ι → 𝕜)
    (format : ι → Option FloatFormat) : Prop :=
  match tolerance with
  | .allclose atol rtol => ∀ i, |a i - b i| ≤ (atol : 𝕜) + (rtol : 𝕜) * |b i|
  | .relMax maxtol rmstol =>
    let meanSquare : 𝕜 := (∑ i, b i ^ 2) / Fintype.card ι
    (∀ i, (a i - b i) ^ 2 ≤ (maxtol : 𝕜) ^ 2 * max meanSquare (b i ^ 2)) ∧
      ∑ i, (a i - b i) ^ 2 / max meanSquare (b i ^ 2) ≤ Fintype.card ι * (rmstol : 𝕜) ^ 2
  | .calcDiff δ => ∑ i, (a i - b i) ^ 2 ≤ (δ : 𝕜) * ∑ i, (a i ^ 2 + b i ^ 2)
  | .scaled tol floor => ∀ i, |a i - b i| ≤ (tol : 𝕜) * |s i| + (floor : 𝕜)
  | .intermediate => ∀ i, a i = b i
  | .byFormat choices => ∀ i, match (format i).bind fun format => choices.lookup format with
    | none | some .intermediate => a i = b i
    | some (.allclose atol rtol) => |a i - b i| ≤ (atol : 𝕜) + (rtol : 𝕜) * |b i|
    | some (.scaled tol floor) => |a i - b i| ≤ (tol : 𝕜) * |s i| + (floor : 𝕜)
    | some (.relMax _ _) | some (.calcDiff _) | some (.byFormat _) => False

/-- Stored elements meet the specified ones. Without a tolerance, and for an intermediate result,
each is the same. -/
def Meets {ι : Type} [Fintype ι] (tolerance : Option Tolerance)
    (stored exact scale : ι → Option (SrcValue 𝕜)) (format : ι → Option FloatFormat) : Prop :=
  match tolerance with
  | none | some .intermediate => ∀ i, SameNumber (stored i) (exact i)
  | some tolerance => ∃ a b s : ι → 𝕜, (∀ i, Compared (stored i) (exact i) (a i) (b i)) ∧
      (∀ i, ScaleIs (scale i) (s i)) ∧ Within tolerance a b s format

end

/-- Every tolerance, with any choices by format, over stored, specified and scale values of any kind:
integers, reals, infinities, pointers, names and missing values. -/
def ToleranceExact : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] {ι : Type} [Fintype ι] (tolerance : Option Tolerance)
    (stored exact scale : ι → Option (SrcValue 𝕜)) (format : ι → Option FloatFormat),
    ToleranceHolds tolerance stored exact scale format ↔ Meets tolerance stored exact scale format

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

/-- The format of the elements a pointer to floats points to. -/
def pointedFormat {𝕜 : Type} : Option (SrcValue 𝕜) → Option FloatFormat
  | some (.pointer _ (.float format)) => some format
  | _ => none

/-- An element's format is that of the pointer it is stored through. An element of a view without a
layout is an argument and has none, whatever the argument is. -/
def StoredFormatExact : Prop :=
  ∀ {𝕜 μ T : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] (binding : Binding) (L : Dispatch)
    (memory : μ) (view : TensorLayout T) (i : Index view.shape),
    (view.f_layout = none → storedFormat binding L 𝕜 memory view i = none) ∧
    ∀ place, view.f_layout = some place → storedFormat binding L 𝕜 memory view i =
      pointedFormat (eval (𝕜 := 𝕜) binding L memory (.add (entry _ view.var i) (entry _ place i)))

/-- A lowered layout is one condition for each of its views, however many there are: the elements
behind `var + f_layout`, or the arguments `var`, meet the specification's tensor to the view's
tolerance. An entry that is not given has nothing stored. -/
def LowerExact : Prop :=
  ∀ {𝕜 μ T : Type} [Field 𝕜] [LinearOrder 𝕜] [MemRead μ 𝕜] (binding : Binding) (L : Dispatch)
    (views : List (TensorLayout T)) (values : T) (memory : μ),
    lower (𝕜 := 𝕜) binding L views values memory ↔ ∀ view ∈ views,
      haveI := view.hasSpecEntryType
      let value (e : Expr) : Option (SrcValue 𝕜) := eval binding L memory e
      let specified (i : Index view.shape) : view.α := entry _ (view.tensor values) i
      Meets view.tolerance
        (fun i => if absent 𝕜 (specified i) then none else match view.f_layout with
          | some place => deref memory (value (.add (entry _ view.var i) (entry _ place i)))
          | none => value (entry _ view.var i))
        (fun i => srcValue (specified i))
        (fun i => view.scale.bind fun scale => srcValue (entry _ (scale values) i))
        (fun i => view.f_layout.bind fun place =>
          pointedFormat (value (.add (entry _ view.var i) (entry _ place i))))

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
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] (L : Dispatch) (memory : Memory) (z : ℤ) (given : Option ℤ),
    let binding := Binding.ofVars [("n", .kernarg 0 (.int .w32 true)),
      ("p", .kernarg 8 (.pointer (.int .w32 true)))]
    let scalar : TensorLayout (ℤ × Option ℤ) :=
      { shape := .scalar, tensor := Prod.fst, var := .var "n", f_layout := none }
    let optional : TensorLayout (ℤ × Option ℤ) :=
      { shape := .scalar, tensor := Prod.snd, var := .var "p", f_layout := some (.lit 1) }
    let address := (L.kernarg.read 12 ++ L.kernarg.read 8).toNat + 4
    (lower (𝕜 := 𝕜) binding L [scalar, optional] (z, given) memory ↔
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
