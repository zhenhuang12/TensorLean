import AMDGPU.Reconstruct.Lanes

/-! Expected results of arithmetic on all lanes at once: every operation on packed words is the
operation of the instruction set in each of the 64 lanes, for all words. -/

namespace AMDGPU.Lanes

open Symbolic

/-- Packing keeps every lane. -/
def ReadExpected : Prop := ∀ (words : LaneWord) (index : Fin 64),
  lane (ofWords words) index = (words index).toNat

/-- `op` on packed words computes `word` in every lane. -/
def Computes₂ (op : Nat → Nat → Nat) (word : Word → Word → Word) : Prop :=
  ∀ a b : LaneWord, op (ofWords a) (ofWords b) = ofWords fun index => word (a index) (b index)

def BitwiseExpected : Prop :=
  Computes₂ (· &&& ·) (BinOp.and.eval) ∧ Computes₂ (· ||| ·) (BinOp.or.eval) ∧
    Computes₂ (· ^^^ ·) (BinOp.xor.eval)

def ArithmeticExpected : Prop :=
  Computes₂ add BinOp.add.eval ∧ Computes₂ sub BinOp.sub.eval ∧ Computes₂ mul BinOp.mul.eval

def ShiftExpected : Prop := Computes₂ shl BinOp.shl.eval ∧ Computes₂ shr BinOp.shr.eval

def CompareExpected : Prop :=
  Computes₂ eq (fun a b => flag (a == b)) ∧ Computes₂ slt (fun a b => flag (a.slt b)) ∧
    Computes₂ ult (fun a b => flag (a.ult b)) ∧
    ∀ a : LaneWord, nonzero (ofWords a) = ofWords fun index => flag (a index != 0)

def SelectExpected : Prop := ∀ c a b : LaneWord,
  select (ofWords c) (ofWords a) (ofWords b) = ofWords
      fun index => if c index = 0 then b index else a index

/-- `V_BITOP3_B32`. -/
def TableExpected : Prop := ∀ (table : BitVec 8) (a b c : LaneWord),
  table3 table.toNat (ofWords a) (ofWords b) (ofWords c) =
    ofWords fun index => bitop3 table (a index) (b index) (c index)

/-- A mask is read from operands that hold the same halves in every lane. -/
def MaskExpected : Prop := ∀ (low high : LaneWord) (mask : Nat),
  mask? (ofWords low) (ofWords high) = some mask → ∀ index, mask = (pair (low index)
      (high index)).toNat

end AMDGPU.Lanes
