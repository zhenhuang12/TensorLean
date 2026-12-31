import AMDGPU.Symbolic.SymTerm

/-!
Expected meaning of symbolic terms. Every operation on integers is stated as arithmetic on integers, and
every symbol as the part of the launch environment it names.
-/

namespace AMDGPU.Symbolic.Contracts

/-- The 32-bit operations are arithmetic modulo `2 ^ 32`. Shifts use the low five bits of their amount. -/
def WordOperationsExpected : Prop := ∀ a b : Word,
  (BinOp.add.eval a b).toNat = (a.toNat + b.toNat) % 2 ^ 32 ∧
  (BinOp.mul.eval a b).toNat = a.toNat * b.toNat % 2 ^ 32 ∧
  BinOp.sub.eval a b = BitVec.ofInt 32 (a.toInt - b.toInt) ∧
  (BinOp.and.eval a b).toNat = a.toNat &&& b.toNat ∧
  (BinOp.or.eval a b).toNat = a.toNat ||| b.toNat ∧
  (BinOp.xor.eval a b).toNat = a.toNat ^^^ b.toNat ∧
  (BinOp.shl.eval a b).toNat = a.toNat * 2 ^ (b.toNat % 32) % 2 ^ 32 ∧
  (BinOp.shr.eval a b).toNat = a.toNat / 2 ^ (b.toNat % 32) ∧
  (BinOp.sar.eval a b).toInt = a.toInt / 2 ^ (b.toNat % 32)

/-- The 64-bit operations on pairs of words. -/
def WideOperationsExpected : Prop := ∀ a b : BitVec 64,
  (WideOp.add.eval a b).toNat = (a.toNat + b.toNat) % 2 ^ 64 ∧
  (WideOp.shl.eval a b).toNat = a.toNat * 2 ^ (b.toNat % 64) % 2 ^ 64 ∧
  (WideOp.shr.eval a b).toNat = a.toNat / 2 ^ (b.toNat % 64) ∧
  (WideOp.sar.eval a b).toInt = a.toInt / 2 ^ (b.toNat % 64)

/-- A 64-bit value and its two halves. -/
def HalvesExpected : Prop :=
  (∀ low high : Word, (pair low high).toNat = low.toNat + high.toNat * 2 ^ 32) ∧
  (∀ value : BitVec 64, (half false value).toNat = value.toNat % 2 ^ 32 ∧
    (half true value).toNat = value.toNat / 2 ^ 32)

/-- Division truncates towards zero, for operands of either sign. -/
def DivisionExpected : Prop := ∀ a b : Word,
  DivOp.quotient.eval a b = BitVec.ofInt 32 (a.toInt.tdiv b.toInt) ∧
  DivOp.remainder.eval a b = BitVec.ofInt 32 (a.toInt.tmod b.toInt)

/-- The symbols stand for the launch state. A scalar has the same word in every lane. -/
def SymbolsExpected : Prop := ∀ (env : Env) (index : Nat) (lane : Fin 64),
  (Op.sgpr index).eval env [] lane = env.regs.sgpr index ∧
  (Op.vgpr index).eval env [] lane = (env.regs.vgpr index)[lane] ∧
  Op.scc.eval env [] lane = (if env.regs.scc then 1 else 0) ∧
  Op.lane.eval env [] lane = BitVec.ofNat 32 lane ∧
  (Op.param index).eval env [] lane = env.param index ∧
  (Op.laneParam index).eval env [] lane = env.laneParam index lane

/-- A read takes the word at the address that its operands give in the lane. -/
def ReadsExpected : Prop := ∀ (env : Env) (low high offset records : LaneWord) (interval delta : Nat)
    (lane : Fin 64),
  (Op.readGlobal false delta).eval env [low, high, offset] lane =
    env.global.read ((low lane).toNat + (high lane).toNat * 2 ^ 32 + (offset lane).toNat + delta) ∧
  (Op.readGlobal true delta).eval env [low, high, offset] lane =
    env.final.read ((low lane).toNat + (high lane).toNat * 2 ^ 32 + (offset lane).toNat + delta) ∧
  (Op.readBuffer false delta).eval env [low, high, offset, records] lane =
    (if (offset lane).toNat + delta < (records lane).toNat then
      env.global.read ((low lane).toNat + (high lane).toNat * 2 ^ 32 + (offset lane).toNat + delta)
    else 0) ∧
  (Op.readLds interval delta).eval env [offset] lane =
    (env.lds (env.start + interval)).read ((offset lane).toNat + delta)

/-- An operation on lanes combines the words of one lane. -/
def LanewiseExpected : Prop := ∀ (env : Env) (op : LaneOp) (args : List LaneWord) (lane : Fin 64),
  (Op.lanes op).eval env args lane = op.eval (args.map fun arg => arg lane)

end AMDGPU.Symbolic.Contracts
