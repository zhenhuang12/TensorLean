import AMDGPU.Lowering.Instr.ConvertFloatSpec
import AMDGPU.Lowering.Instr.ConvertSatSpec
import AMDGPU.Lowering.Instr.DivideSpec

/-!
`cvt` between the 128-bit integers and the float types. An integer to a float rounds once, to nearest even. A float to an
integer takes the integer of the mode and clamps it. Together with `ConvertSatExpected` this covers `.w128` of `PtxSem.cvt`.
-/

namespace AMDGPU.Lowering.Rows

def lit (word : Word) : VSrc := .scalar (.lit word)

/-! ### From an integer -/

/-- The magnitude is in the words `temp + 12` to `temp + 15`, and `temp + 20` counts the bits it was moved up, as a negative
number. If the top word is 0, move the words up by one. -/
def wordShift (temp p : Nat) : List Instr :=
  let x (k : Nat) : Nat := temp + 12 + k
  [.vcmp (.u32 .eq) (p + 2) (lit 0) (.vgpr (x 3)),
    .vcndmask (x 3) (.vgpr (x 3)) (.vgpr (x 2)) (p + 2),
    .vcndmask (x 2) (.vgpr (x 2)) (.vgpr (x 1)) (p + 2),
    .vcndmask (x 1) (.vgpr (x 1)) (.vgpr (x 0)) (p + 2),
    .vcndmask (x 0) (.vgpr (x 0)) (lit 0) (p + 2),
    .vop2 .addU32 (temp + 21) (lit (-32)) (.vgpr (temp + 20)),
    .vcndmask (temp + 20) (.vgpr (temp + 20)) (.vgpr (temp + 21)) (p + 2)]

/-- Move the top bit of the magnitude to bit 127. `temp + 14` and `temp + 15` get the upper 64 bits, and `temp + 13` gets 1 if a
lower bit is set, and 0 otherwise. -/
def bitShift (temp : Nat) : List Instr :=
  let x (k : Nat) : Nat := temp + 12 + k
  [.vop1 .ffbhU32 (temp + 21) (.vgpr (x 3)),
    .shift64 .lshl (x 2) (.vgpr (temp + 21)) (.vgpr (x 2)),
    .vop2 .lshrrev (temp + 16) (lit 1) (.vgpr (x 1)),
    .vop1 .not (temp + 17) (.vgpr (temp + 21)),
    .vop2 .lshrrev (temp + 16) (.vgpr (temp + 17)) (.vgpr (temp + 16)),
    .vop2 .or (x 2) (.vgpr (x 2)) (.vgpr (temp + 16)),
    .vop2 .lshlrev (x 1) (.vgpr (temp + 21)) (.vgpr (x 1)),
    .vop2 .or (x 1) (.vgpr (x 1)) (.vgpr (x 0)),
    .vop2 .minU32 (x 1) (lit 1) (.vgpr (x 1)),
    .vop2 .subU32 (temp + 18) (.vgpr (temp + 20)) (.vgpr (temp + 21))]

/-- The pair `temp` gets the number with the sign of `temp + 8`. For `.f64` the sum rounds, and it gets all upper 64 bits. For the
other types the sum is exact: the top word and one bit for everything below. -/
def scaledSum (target : Target) (double : Bool) (temp : Nat) : List Instr :=
  let x (k : Nat) : Nat := temp + 12 + k
  [.vop2 .or (x 2) (.vgpr (x 2)) (.vgpr (x 1)),
    .vop2 .minU32 (x 1) (lit 1) (.vgpr (x 2)),
    .cvtF64Int false (temp + 4) (.vgpr (x 3)),
    .vop2 .addU32 (temp + 19) (lit 96) (.vgpr (temp + 18)),
    .f64Ldexp target (temp + 4) (doubleRegister (temp + 4)) (.vgpr (temp + 19)),
    .cvtF64Int false (temp + 6) (.vgpr (if double then x 2 else x 1)),
    .vop2 .addU32 (temp + 19) (lit (if double then 64 else 95)) (.vgpr (temp + 18)),
    .f64Ldexp target (temp + 6) (doubleRegister (temp + 6)) (.vgpr (temp + 19)),
    .f64 target .add temp (doubleRegister (temp + 4)) (doubleRegister (temp + 6)) (doubleLiteral 0),
    .vop2 .xor (temp + 1) (.vgpr (temp + 8)) (.vgpr (temp + 1))]

/-- The sign and the magnitude of an integer. -/
def quadMagnitude (signed : Bool) (a temp p : Nat) : List Instr :=
  copyWords (temp + 12) [.vgpr a, .vgpr (a + 1), .vgpr (a + 2), .vgpr (a + 3)] ++
    [.vop2 .and (temp + 8) (lit (if signed then 0x80000000 else 0)) (.vgpr (a + 3)),
      .vcmp (.u32 .ne) p (lit 0) (.vgpr (temp + 8)), .vop1 .mov (temp + 20) (lit 0)] ++
    negateWhere p (temp + 12) (temp + 16) (p + 2) 4

/-- The integer in the four words from `a` on, with its modifiers applied in binary64, in the pair `temp`. -/
def quadToDouble (target : Target) (signed double : Bool) (a temp p : Nat) : List Instr :=
  quadMagnitude signed a temp p ++ wordShift temp p ++ wordShift temp p ++ wordShift temp p ++ bitShift temp ++
    scaledSum target double temp

/-- The integer of four consecutive words. -/
def quadInteger (signed : Bool) (r : Regs) (lane : Fin 64) (a : Nat) : ℤ :=
  satWords signed (r.vgpr a)[lane] (r.vgpr (a + 1))[lane] (r.vgpr (a + 2))[lane] (r.vgpr (a + 3))[lane]

/-- `cvt.rn` from `.s128` and `.u128`. A result of `.f64` is the pair `temp`. There are 22 temporaries. -/
def FromQuadExpected : Prop :=
  ∀ (target : Target) (signed : Bool) (a temp p : Nat) (r : Regs), p + 4 ≤ execReg → a + 4 ≤ temp →
    (∀ (result : Element) (dst : Nat), result ≠ .f64 → (dst < temp ∨ temp + 22 ≤ dst) →
      TypedResult (quadToDouble target signed false a temp p ++ narrowOnce target result dst temp p) r dst
        ((List.range 22).map (temp + ·)) ((List.range 4).map (p + ·)) fun lane value =>
          result.HoldsOnce (integerValue (quadInteger signed r lane a)) value) ∧
    ∃ r', Run (quadToDouble target signed true a temp p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        F64.number? (r'.vsrc64 lane (.vgpr temp)) = some (F64.format.round (quadInteger signed r lane a : ℚ))) ∧
      Keeps r r' ((List.range 22).map (temp + ·)) ((List.range 4).map (p + ·))

/-! ### To an integer -/

/-- `-2 ^ c` in binary64. -/
def negativePower (c : Nat) : Double := BitVec.ofNat 64 ((2 ^ 11 + 1023 + c) * 2 ^ 52)

/-- `2 ^ 127` or `2 ^ 128` in binary64. -/
def quadLimit (signed : Bool) : Double := if signed then 0x47e0000000000000 else 0x47f0000000000000

/-- The pair `temp + 2` is not negative. `word` gets its quotient by `2 ^ c`, and the pair the remainder. Both are exact. -/
def takeWord (target : Target) (c temp word : Nat) : List Instr :=
  [.vop1 .mov (temp + 8) (lit (-BitVec.ofNat 32 c)),
    .f64Ldexp target (temp + 4) (doubleRegister (temp + 2)) (.vgpr (temp + 8)),
    .f64 target .floor (temp + 4) (doubleRegister (temp + 4)) (doubleLiteral 0) (doubleLiteral 0),
    .cvtIntF64 false word (doubleRegister (temp + 4))] ++
  loadDouble (temp + 6) (negativePower c) ++
  [.f64 target .fma (temp + 2) (doubleRegister (temp + 4)) (doubleRegister (temp + 6)) (doubleRegister (temp + 2))]

/-- The integer of the mode in the pair `temp`, its magnitude in the pair `temp + 2`, its sign in `p`, and in `p + 2` the lanes
whose magnitude is out of range. -/
def quadStart (target : Target) (mode : IntegerRound) (signed : Bool) (a temp p : Nat) : List Instr :=
  [.f64 target mode.opcode64 temp (doubleRegister a) (doubleLiteral 0) (doubleLiteral 0),
    .vop1 .mov (temp + 2) (.vgpr temp),
    .vop2 .and (temp + 3) (lit 0x7fffffff) (.vgpr (temp + 1)),
    .vop2 .ashrrev (temp + 9) (lit 31) (.vgpr (temp + 1)),
    .vcmp (.u32 .ne) p (lit 0) (.vgpr (temp + 9))] ++
  loadDouble (temp + 6) (quadLimit signed) ++
  [.vcmpF64 6 (p + 2) (doubleRegister (temp + 2)) (doubleRegister (temp + 6))]

/-- The sign and the lanes out of range. The words of the magnitude are in `temp + 10` to `temp + 13`. -/
def quadFinish (signed : Bool) (dst temp p : Nat) : List Instr :=
  let x (k : Nat) : Nat := temp + 10 + k
  if signed then
    negateWhere p (temp + 10) (temp + 14) (p + 4) 4 ++
      [.vop2 .xor (temp + 8) (lit 0x7fffffff) (.vgpr (temp + 9)), .vop1 .not (temp + 9) (.vgpr (temp + 9)),
        .vcndmask dst (.vgpr (x 0)) (.vgpr (temp + 9)) (p + 2),
        .vcndmask (dst + 1) (.vgpr (x 1)) (.vgpr (temp + 9)) (p + 2),
        .vcndmask (dst + 2) (.vgpr (x 2)) (.vgpr (temp + 9)) (p + 2),
        .vcndmask (dst + 3) (.vgpr (x 3)) (.vgpr (temp + 8)) (p + 2)]
  else
    [.vcndmask (x 0) (.vgpr (x 0)) (lit (-1)) (p + 2), .vcndmask (x 1) (.vgpr (x 1)) (lit (-1)) (p + 2),
      .vcndmask (x 2) (.vgpr (x 2)) (lit (-1)) (p + 2), .vcndmask (x 3) (.vgpr (x 3)) (lit (-1)) (p + 2),
      .vcndmask dst (.vgpr (x 0)) (lit 0) p, .vcndmask (dst + 1) (.vgpr (x 1)) (lit 0) p,
      .vcndmask (dst + 2) (.vgpr (x 2)) (lit 0) p, .vcndmask (dst + 3) (.vgpr (x 3)) (lit 0) p]

def doubleToQuad (target : Target) (mode : IntegerRound) (signed : Bool) (dst a temp p : Nat) : List Instr :=
  quadStart target mode signed a temp p ++ takeWord target 96 temp (temp + 13) ++ takeWord target 64 temp (temp + 12) ++
    takeWord target 32 temp (temp + 11) ++ .cvtIntF64 false (temp + 10) (doubleRegister (temp + 2)) :: quadFinish signed dst temp p

/-- `code` writes the four registers from `dst`. `result` holds for the active lanes. -/
def QuadResult (code : List Instr) (r : Regs) (dst : Nat) (temps sregs : List Nat) (result : Fin 64 → BitVec 128 → Prop) : Prop :=
  ∃ (r' : Regs) (value : Fin 64 → BitVec 128), Run code r r' ∧
    (∀ k : Nat, k < 4 → Writes r r' (dst + k) fun lane => (value lane).extractLsb' (32 * k) 32) ∧
    (∀ lane : Fin 64, r.exec[lane] = true → result lane (value lane)) ∧
    Keeps r r' ((List.range 4).map (dst + ·) ++ temps) sregs

/-- `cvt{.rni|.rzi|.rmi|.rpi}.{s128|u128}` from `.f64`, with 18 temporaries, and from the other types, which are widened first. -/
def ToQuadExpected : Prop :=
  (∀ (target : Target) (mode : IntegerRound) (signed : Bool) (dst a temp p : Nat) (r : Regs), p + 6 ≤ execReg →
    (dst + 4 ≤ temp ∨ temp + 18 ≤ dst) →
    QuadResult (doubleToQuad target mode signed dst a temp p) r dst ((List.range 18).map (temp + ·)) ((List.range 6).map (p + ·))
      fun lane value => ClampedInteger mode (integerLow signed 128) (integerHigh signed 128) (r.vsrc64 lane (.vgpr a)) value) ∧
  ∀ (target : Target) (source : Element) (mode : IntegerRound) (signed : Bool) (dst : Nat) (low high : VSrc) (temp p : Nat)
    (r : Regs), p + 6 ≤ execReg → high ≠ .vgpr (temp + 18) → (dst + 4 ≤ temp ∨ temp + 20 ≤ dst) →
    QuadResult (widenElement target source (temp + 18) low high ++ doubleToQuad target mode signed dst (temp + 18) temp p) r dst
      ((List.range 20).map (temp + ·)) ((List.range 6).map (p + ·)) fun lane value =>
        ∃ operand : Double, F64.decode operand = source.value (r.vsrc lane low) (r.vsrc lane high) ∧
          ClampedInteger mode (integerLow signed 128) (integerHigh signed 128) operand value

end AMDGPU.Lowering.Rows
