import AMDGPU.Lowering.Instr.Ops

/-!
What the opcodes of `Ops` have to compute for the PTX instructions they stand for. These statements are
about values. They reach a program only once the decoder and `Instr.effect` use the same functions.
-/

namespace AMDGPU.Lowering.Ops

/-- `sub`, `neg` and `abs` of 32-bit types, modulo `2 ^ 32`. `abs` of the least integer is itself. -/
def SubExpected : Prop :=
  ∀ a b : Word,
    (subU32 a b).toInt = (a.toInt - b.toInt).bmod (2 ^ 32) ∧
    (subU32 0 a).toInt = (-a.toInt).bmod (2 ^ 32) ∧
    (maxI32 a (subU32 0 a)).toNat = a.toInt.natAbs

/-- `not.b32`, `not.pred` and `xor.pred`, bit by bit. -/
def NotExpected : Prop :=
  (∀ (a : Word) (i : Nat), i < 32 → (notB32 a).getLsbD i = !a.getLsbD i) ∧
  (∀ (a : BitVec 64) (i : Nat), i < 64 → (sNotB64 a).getLsbD i = !a.getLsbD i) ∧
  ∀ (a b : BitVec 64) (i : Nat), (sXorB64 a b).getLsbD i = (a.getLsbD i ^^ b.getLsbD i)

/-- `min` and `max` of `.s32` and `.u32`. -/
def MinMaxExpected : Prop :=
  ∀ a b : Word,
    (minI32 a b).toInt = min a.toInt b.toInt ∧ (maxI32 a b).toInt = max a.toInt b.toInt ∧
    (minU32 a b).toNat = min a.toNat b.toNat ∧ (maxU32 a b).toNat = max a.toNat b.toNat

/-- `setp` of `.s32` and `.u32`. -/
def CompareExpected : Prop :=
  ∀ a b : Word,
    cmpI32 .lt a b = decide (a.toInt < b.toInt) ∧ cmpI32 .eq a b = decide (a.toInt = b.toInt) ∧
    cmpI32 .le a b = decide (a.toInt ≤ b.toInt) ∧ cmpI32 .gt a b = decide (b.toInt < a.toInt) ∧
    cmpI32 .ne a b = decide (a.toInt ≠ b.toInt) ∧ cmpI32 .ge a b = decide (b.toInt ≤ a.toInt) ∧
    cmpU32 .lt a b = decide (a.toNat < b.toNat) ∧ cmpU32 .eq a b = decide (a.toNat = b.toNat) ∧
    cmpU32 .le a b = decide (a.toNat ≤ b.toNat) ∧ cmpU32 .gt a b = decide (b.toNat < a.toNat) ∧
    cmpU32 .ne a b = decide (a.toNat ≠ b.toNat) ∧ cmpU32 .ge a b = decide (b.toNat ≤ a.toNat)

/-- `shr.s32` for every amount: limiting the amount to 31 first gives the sign from 32 on. The bare
opcode does not. -/
def ShrSignedExpected : Prop :=
  (∀ a amount : Word,
    (ashrrevI32 (minU32 amount 31) a).toInt = a.toInt / 2 ^ amount.toNat) ∧
  ashrrevI32 32 (-2) = -2

/-- 64-bit shifts for amounts below 64. From 64 on the opcodes use the amount modulo 64, so `shl` and
`shr.u64` need a comparison and a select, and `shr.s64` a limit of 63. -/
def WideShiftExpected : Prop :=
  (∀ (amount : Word) (a : BitVec 64), amount.toNat < 64 →
    (lshlrevB64 amount a).toNat = a.toNat * 2 ^ amount.toNat % 2 ^ 64 ∧
    (lshrrevB64 amount a).toNat = a.toNat / 2 ^ amount.toNat) ∧
  (∀ (amount : Word) (a : BitVec 64),
    (ashrrevI64 (minU32 amount 63) a).toInt = a.toInt / 2 ^ amount.toNat) ∧
  lshlrevB64 64 1 = 1 ∧ lshrrevB64 64 1 = 1

/-- `mul.hi`, `mul.wide` and `mad.wide` of 32-bit types. The low word is `v_mul_lo_u32`. -/
def WideMultiplyExpected : Prop :=
  ∀ a b : Word,
    (mulHiU32 a b).toNat = a.toNat * b.toNat / 2 ^ 32 ∧
    (mulHiI32 a b).toInt = a.toInt * b.toInt / 2 ^ 32 ∧
    (mulHiU32 a b ++ VOp2.mulLoU32.eval a b).toNat = a.toNat * b.toNat ∧
    ∀ c : BitVec 64, (madI64I32 a b c).toInt = (a.toInt * b.toInt + c.toInt).bmod (2 ^ 64)

/-- `add.cc` and `addc.cc`, `sub.cc` and `subc.cc`: the exact sum and difference with the flag. -/
def CarryExpected : Prop :=
  ∀ (a b : Word) (flag : Bool),
    (addcU32 a b flag).1.toNat + 2 ^ 32 * (addcU32 a b flag).2.toNat =
      a.toNat + b.toNat + flag.toNat ∧
    ((subbU32 a b flag).1.toNat : Int) - 2 ^ 32 * (subbU32 a b flag).2.toNat =
      a.toNat - b.toNat - flag.toNat

/-- `add` of 64-bit types from two steps. -/
def WideAddExpected : Prop :=
  ∀ aHigh aLow bHigh bLow : Word,
    (addcU32 aHigh bHigh (addcU32 aLow bLow false).2).1 ++ (addcU32 aLow bLow false).1 =
      (aHigh ++ aLow) + (bHigh ++ bLow)

/-- `popc.b32`. Adding the count of the low word to that of the high word gives `popc.b64`. -/
def PopcExpected : Prop :=
  ∀ a high : Word,
    (bcntU32B32 a 0).toNat = (List.range 32).countP a.getLsbD ∧
    (bcntU32B32 high (bcntU32B32 a 0)).toNat =
      (List.range 32).countP a.getLsbD + (List.range 32).countP high.getLsbD

/-- `clz.b32`, `bfind.u32` and `bfind.shiftamt.u32`. `Nat.log2` is the highest one bit. Without a one bit
`v_ffbh_u32` gives -1, as `bfind` does, and the minimum with 32 gives `clz`. -/
def LeadingZerosExpected : Prop :=
  ∀ a : Word,
    (minU32 (ffbhU32 a) 32).toNat = (if a = 0 then 32 else 31 - a.toNat.log2) ∧
    (ffbhU32 a).toNat = (if a = 0 then 0xffffffff else 31 - a.toNat.log2)

/-- `bfind.shiftamt.s32`: the same search on the bits that differ from the sign. -/
def LeadingSignsExpected : Prop :=
  ∀ a : Word, ffbhI32 a = ffbhU32 (if a.getLsbD 31 then ~~~a else a)

/-- `bfe.u32` while offset and size are below 32. PTX takes both modulo 256, so a field of all 32 bits
is outside: the opcode gives 0 for it. -/
def BfeExpected : Prop :=
  (∀ a offset size : Word, offset.toNat < 32 → size.toNat < 32 →
    (bfeU32 a offset size).toNat = a.toNat / 2 ^ offset.toNat % 2 ^ size.toNat) ∧
  bfeU32 1 0 32 = 0

/-- `bfi.b32`, given the mask of the field and `a` shifted to it. -/
def BfiExpected : Prop :=
  ∀ (mask a b : Word) (position length : Nat),
    (∀ i < 32, mask.getLsbD i = decide (position ≤ i ∧ i < position + length)) →
    ∀ i < 32, (bfiB32 mask (a <<< position) b).getLsbD i =
      if position ≤ i ∧ i < position + length then a.getLsbD (i - position) else b.getLsbD i

/-- `shf.r.wrap.b32`, and `shf.l.wrap.b32` by the opposite amount unless it is a multiple of 32. -/
def FunnelExpected : Prop :=
  ∀ low high amount : Word,
    (alignbitB32 high low amount).toNat =
      (high.toNat * 2 ^ 32 + low.toNat) / 2 ^ (amount.toNat % 32) % 2 ^ 32 ∧
    (amount.toNat % 32 ≠ 0 → (alignbitB32 high low (subU32 0 amount)).toNat =
      (high.toNat * 2 ^ 32 + low.toNat) * 2 ^ (amount.toNat % 32) / 2 ^ 32 % 2 ^ 32)

/-- `add.u16x2` and `sub.u16x2`: the halves wrap on their own. -/
def HalvesExpected : Prop :=
  ∀ a b : Word,
    (pkAddU16 a b).extractLsb' 0 16 = a.extractLsb' 0 16 + b.extractLsb' 0 16 ∧
    (pkAddU16 a b).extractLsb' 16 16 = a.extractLsb' 16 16 + b.extractLsb' 16 16 ∧
    (pkSubU16 a b).extractLsb' 0 16 = a.extractLsb' 0 16 - b.extractLsb' 0 16 ∧
    (pkSubU16 a b).extractLsb' 16 16 = a.extractLsb' 16 16 - b.extractLsb' 16 16

/-- `min.f32` without subnormal flushing. A NaN gives way to a number, -0 is below +0, and otherwise
the result is an operand that no operand is below. In IEEE mode a signaling NaN gives a NaN, whose
bits are not specified. PTX has no such case. -/
def MinFloatExpected : Prop :=
  (∀ b : Word, isNaN b = false → ∀ a : Word, isNaN a = true →
    minF32 false a b = b ∧ minF32 false b a = b) ∧
  (∀ ieee, minF32 ieee 0 negativeZero = negativeZero ∧ minF32 ieee negativeZero 0 = negativeZero) ∧
  (∀ (ieee : Bool) (a b : Word), isNaN a = false → isNaN b = false →
    (minF32 ieee a b = a ∨ minF32 ieee a b = b) ∧
    Value.less (F32.decode a) (F32.decode (minF32 ieee a b)) = false ∧
    Value.less (F32.decode b) (F32.decode (minF32 ieee a b)) = false) ∧
  ∀ a b : Word, isSignalingNaN a = true ∨ isSignalingNaN b = true → isNaN (minF32 true a b) = true

end AMDGPU.Lowering.Ops
