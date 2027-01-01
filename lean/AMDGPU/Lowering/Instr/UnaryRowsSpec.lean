import AMDGPU.Lowering.Instr.HalfOrderSpec

/-!
Rows with one operand for `.f16`, `.bf16`, `.f16x2` and `.bf16x2`: `cvt` between these types, `.f32` and the integer types
of up to 32 bits, and the approximate functions. An operand is widened to binary32, which is exact, the instruction for
`.f32` computes there, and the result is rounded to its type. `cvt` between float types without an integer rounding rounds
once.
-/

namespace AMDGPU.Lowering.Rows

open F32 (decode)

/-- `code` writes one register. `result` holds for the active lanes. -/
def TypedResult (code : List Instr) (r : Regs) (dst : Nat) (temps sregs : List Nat) (result : Fin 64 → Word → Prop) : Prop :=
  ∃ (r' : Regs) (value : Fin 64 → Word), Run code r r' ∧ Writes r r' dst value ∧
    (∀ lane : Fin 64, r.exec[lane] = true → result lane (value lane)) ∧ Keeps r r' (dst :: temps) sregs

/-- An element of `source` as a binary32 number. Only the types of 16 bits have an upper element. -/
def loadElement (target : Target) (element : Element) (dst : Nat) (source : VSrc) (high : Bool) : List Instr :=
  match element with
  | .f32 => [.vop1 .mov dst source]
  | _ => widenHalf target element dst source high

/-- The binary32 number in `source` rounded to the type. Five temporaries start at `temp`. -/
def storeElement (target : Target) (element : Element) (dst source temp p : Nat) : List Instr :=
  match element with
  | .f16 => [.fop1 target .cvtF16F32 dst ⟨.vgpr source, false⟩]
  | .bf16 => (roundPlacement dst source temp p).instrs roundCode
  | _ => [.vop1 .mov dst (.vgpr source)]

/-- `value` is the binary32 number `word` in the type, rounded once. -/
def Element.Rounds (element : Element) (word value : Word) : Prop :=
  match element with
  | .f16 => F16.decode (half value false) = F16.roundValue (decode word)
  | .bf16 => RoundsToBf16 word (half value false)
  | _ => value = word

/-- What happens to the binary32 number. `integral` is `cvt` with `.rni`, `.rzi`, `.rmi` or `.rpi` to a float type. -/
inductive WordOp
  | copy
  | integral (mode : IntegerRound)
  | approx (op : ApproxOp)
  deriving DecidableEq, Repr

def WordOp.code (op : WordOp) (target : Target) (register : Nat) : List Instr :=
  match op with
  | .copy => []
  | .integral mode => [.fop1 target mode.opcode register ⟨.vgpr register, false⟩]
  | .approx op => [.approx target op register (.vgpr register)]

/-- The relations of `FloatIntegralExpected` and `FloatApproxExpected`. -/
def WordOp.Takes (op : WordOp) (target : Target) (operand value : Word) : Prop :=
  match op with
  | .copy => value = operand
  | .integral mode =>
    (∀ x, F32.number? operand = some x → ∃ z : ℤ, mode.Takes x z ∧ F32.number? value = some (z : ℚ)) ∧
      (∀ negative, decode operand = .inf negative → decode value = .inf negative) ∧ (decode operand = .nan → decode value = .nan)
  | .approx op => Approximate (device target) → ∀ x, NormalValue operand x → match op with
    | .exp => WithinUlp ((2 : ℝ) ^ (x : ℝ)) value
    | .log => 0 < x → x ≠ 1 → WithinUlp (Real.logb 2 x) value
    | .rcp => WithinUlp (1 / (x : ℝ)) value
    | .sqrt => ApproximateRoot (device target) → 0 < x → WithinUlp (Real.sqrt (x : ℝ)) value
    | .rsq => ApproximateRoot (device target) → 0 < x → WithinUlp (1 / Real.sqrt (x : ℝ)) value
    | .rcpIflag => ApproximateInteger (device target) → WithinUlp (1 / (x : ℝ)) value

def unaryCode (target : Target) (op : WordOp) (source result : Element) (high : Bool) (dst : Nat) (a : VSrc) (temp p : Nat) :
    List Instr :=
  loadElement target source temp a high ++ (op.code target temp ++ storeElement target result dst temp (temp + 1) p)

/-- What a lane gets from one element: the operand `x` in binary32 is exact, `y` is the result in binary32, and `value` is
`y` in the type of the result. -/
def UnaryValue (target : Target) (op : WordOp) (source result : Element) (high : Bool) (operand value : Word) : Prop :=
  ∃ x y : Word, decode x = halfValue source operand high ∧ op.Takes target x y ∧ result.Rounds y value

/-- Six temporaries from `temp` and two SGPR pairs from `p`. The result may be the operand. -/
def UnaryElementExpected : Prop :=
  ∀ (target : Target) (op : WordOp) (source result : Element) (high : Bool) (dst : Nat) (a : VSrc) (temp p : Nat) (r : Regs),
    source ≠ .f64 → result ≠ .f64 → (source = .f32 → high = false) → p + 4 ≤ execReg → (dst < temp ∨ temp + 6 ≤ dst) →
    TypedResult (unaryCode target op source result high dst a temp p) r dst ((List.range 6).map (temp + ·))
      ((List.range 4).map (p + ·)) fun lane value => UnaryValue target op source result high (r.vsrc lane a) value

/-- Both halves of `.f16x2` or `.bf16x2`, and then the two results are joined. -/
def packedUnaryCode (target : Target) (op : WordOp) (source result : Element) (dst : Nat) (a : VSrc) (temp p : Nat) :
    List Instr :=
  unaryCode target op source result false (temp + 6) a temp p ++ (unaryCode target op source result true (temp + 7) a temp p ++
    [.vop2 .and (temp + 6) (.scalar (.lit 0xffff)) (.vgpr (temp + 6)),
      .vop3 .lshlOr dst (.vgpr (temp + 7)) (.scalar (.lit 16)) (.vgpr (temp + 6))])

def PackedUnaryExpected : Prop :=
  ∀ (target : Target) (op : WordOp) (source result : Element) (dst : Nat) (a : VSrc) (temp p : Nat) (r : Regs),
    source = .f16 ∨ source = .bf16 → result = .f16 ∨ result = .bf16 → p + 4 ≤ execReg → (dst < temp ∨ temp + 8 ≤ dst) →
    (∀ index : Nat, a = .vgpr index → index < temp ∨ temp + 8 ≤ index) →
    (∀ index : Nat, a = .scalar (.reg index) → index < p ∨ p + 4 ≤ index) →
    TypedResult (packedUnaryCode target op source result dst a temp p) r dst ((List.range 8).map (temp + ·))
      ((List.range 4).map (p + ·)) fun lane value =>
        ∀ high, UnaryValue target op source result high (r.vsrc lane a) (halfWord value high)

/-! ### Integers -/

inductive ShortWidth | w8 | w16 | w32
  deriving DecidableEq, Repr

def ShortWidth.bits : ShortWidth → Nat | .w8 => 8 | .w16 => 16 | .w32 => 32

/-- The range of an integer type. -/
def ShortWidth.low (width : ShortWidth) (signed : Bool) : ℤ := if signed then -2 ^ (width.bits - 1) else 0
def ShortWidth.high (width : ShortWidth) (signed : Bool) : ℤ := if signed then 2 ^ (width.bits - 1) - 1 else 2 ^ width.bits - 1

/-- `cvt{.rni|.rzi|.rmi|.rpi}` from a float type to `.s8`, `.u8`, `.s16`, `.u16`, `.s32` and `.u32`. The 32-bit integer is
clamped to the narrower range. -/
def toIntegerCode (target : Target) (source : Element) (mode : IntegerRound) (width : ShortWidth) (signed : Bool) (dst : Nat)
    (a : VSrc) (temp : Nat) : List Instr :=
  let low : VSrc := .scalar (.lit (BitVec.ofInt 32 (width.low signed)))
  let high : VSrc := .scalar (.lit (BitVec.ofInt 32 (width.high signed)))
  loadElement target source temp a false ++ (integerFromFloat target mode signed temp (.vgpr temp) ++
    [.vop2 (if signed then .minI32 else .minU32) temp high (.vgpr temp),
      .vop2 (if signed then .maxI32 else .maxU32) dst low (.vgpr temp)])

/-- The integer of the mode clamped to the type. The register is filled with copies of the sign or with zeros. A NaN gives 0,
where `PtxSem` is undefined. -/
def ToIntegerExpected : Prop :=
  ∀ (target : Target) (source : Element) (mode : IntegerRound) (width : ShortWidth) (signed : Bool) (dst : Nat) (a : VSrc)
    (temp : Nat) (r : Regs), source ≠ .f64 → dst ≠ temp →
    TypedResult (toIntegerCode target source mode width signed dst a temp) r dst [temp] [] fun lane value =>
      let operand := halfValue source (r.vsrc lane a) false
      let clamped (z : ℤ) : Word := BitVec.ofInt 32 (max (width.low signed) (min (width.high signed) z))
      (∀ negative magnitude, operand = .finite negative magnitude →
        ∃ z : ℤ, mode.Takes (F32.signed negative magnitude) z ∧ value = clamped z) ∧
      (∀ negative, operand = .inf negative →
        value = BitVec.ofInt 32 (if negative then width.low signed else width.high signed)) ∧
      (operand = .nan → value = 0)

/-- `cvt.rn` from `.s32` or `.u32` to `.f32` or `.f16`. It rounds to binary32 and then to the type. For `.f16` this is the same as
one rounding: integers of up to 24 bits are exact in binary32, and larger ones overflow. For `.bf16` it is not, as
`0x80800001` shows, so `FromShortExpected` has that conversion. -/
def fromIntegerCode (target : Target) (signed : Bool) (result : Element) (dst : Nat) (a : VSrc) (temp p : Nat) : List Instr :=
  .fop1 target (if signed then .cvtF32I32 else .cvtF32U32) temp ⟨a, false⟩ :: storeElement target result dst temp (temp + 1) p

def FromIntegerExpected : Prop :=
  ∀ (target : Target) (signed : Bool) (result : Element) (dst : Nat) (a : VSrc) (temp p : Nat) (r : Regs), result ≠ .f64 →
    result ≠ .bf16 → p + 4 ≤ execReg → (dst < temp ∨ temp + 6 ≤ dst) →
    TypedResult (fromIntegerCode target signed result dst a temp p) r dst ((List.range 6).map (temp + ·))
      ((List.range 4).map (p + ·)) fun lane value => ∃ y : Word,
        let exact : ℤ := if signed then (r.vsrc lane a).toInt else (r.vsrc lane a).toNat
        F32.number? y = some (Spec.Numerics.FloatFormat.fp32.round (exact : ℚ)) ∧ result.Rounds y value

/-- `cvt` from `.s8` or `.u8` to a wider integer type, and from a wider type to `.s8` or `.u8`: the low byte, extended by its
type to the register of the result. -/
def convertByte (signed : Bool) (result : RegWidth) : Code :=
  let low : Step := if signed then .op3 .bfeI32 (.src 0) (.lit 0) (.lit 8) else .op2 .and (.lit 0xff) (.src 0)
  let high : Step := if signed then .op2 .ashrrev (.lit 31) (.tmp 0) else .op1 .mov (.lit 0)
  match result with
  | .w64 => { steps := [low, high], words := [.tmp 0, .tmp 1] }
  | _ => { steps := [low], words := [.tmp 0] }

/-- The low byte of a register, read by its type. -/
def byteValue (signed : Bool) (register : Nat) : ℤ :=
  if signed then if 2 ^ 7 ≤ register % 2 ^ 8 then (register % 2 ^ 8 : ℕ) - 2 ^ 8 else (register % 2 ^ 8 : ℕ)
  else (register % 2 ^ 8 : ℕ)

def ConvertByteExpected : Prop :=
  ∀ (signed : Bool) (result : RegWidth), Implements (convertByte signed result) [.w32] 0 [result] fun operands _ =>
    match operands with
    | [a] => some ([result.wrap (byteValue signed a)], [])
    | _ => none

end AMDGPU.Lowering.Rows
