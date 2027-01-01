import AMDGPU.Reconstruct.LanesMany

/-! Expected results of arithmetic on any number of lanes at once. -/

namespace AMDGPU.Lanes.Many

open Symbolic

/-- Packing keeps every lane. -/
def ReadExpected (count : Nat) : Prop := ∀ (words : Words count) (index : Fin count),
  lane (ofWords count words) index = (words index).toNat

/-- `op` on packed words computes `word` in every lane. -/
def Computes₂ (count : Nat) (op : Nat → Nat → Nat) (word : Word → Word → Word) : Prop :=
  ∀ a b : Words count, op (ofWords count a) (ofWords count b) = ofWords count fun index => word (a index) (b index)

def BitwiseExpected (count : Nat) : Prop :=
  Computes₂ count (· &&& ·) (BinOp.and.eval) ∧ Computes₂ count (· ||| ·) (BinOp.or.eval) ∧
    Computes₂ count (· ^^^ ·) (BinOp.xor.eval)

def ArithmeticExpected (count : Nat) : Prop :=
  Computes₂ count (add count) BinOp.add.eval ∧ Computes₂ count (sub count) BinOp.sub.eval ∧ Computes₂ count (mul count) BinOp.mul.eval

def ShiftExpected (count : Nat) : Prop := Computes₂ count (shl count) BinOp.shl.eval ∧ Computes₂ count (shr count) BinOp.shr.eval ∧
  Computes₂ count (sar count) BinOp.sar.eval

def CompareExpected (count : Nat) : Prop :=
  Computes₂ count (eq count) (fun a b => flag (a == b)) ∧ Computes₂ count (slt count) (fun a b => flag (a.slt b)) ∧
    Computes₂ count (ult count) (fun a b => flag (a.ult b)) ∧
    ∀ a : Words count, nonzero count (ofWords count a) = ofWords count fun index => flag (a index != 0)

def SelectExpected (count : Nat) : Prop := ∀ c a b : Words count,
  select count (ofWords count c) (ofWords count a) (ofWords count b) = ofWords count
      fun index => if c index = 0 then b index else a index

/-- `V_BITOP3_B32`. -/
def TableExpected (count : Nat) : Prop := ∀ (table : BitVec 8) (a b c : Words count),
  table3 count table.toNat (ofWords count a) (ofWords count b) (ofWords count c) =
    ofWords count fun index => bitop3 table (a index) (b index) (c index)

/-- The numbers of the work-items from `first` on. -/
def ItemsExpected (count : Nat) : Prop := ∀ first, first + count ≤ 2 ^ 32 → items count first = ofWords count fun index => BitVec.ofNat 32 (first + index)

/-- A mask is read from operands that hold the same halves in every lane. -/
def MaskExpected (count : Nat) : Prop := ∀ (low high : Words count) (mask : Nat),
  mask? count (ofWords count low) (ofWords count high) = some mask → ∀ index, mask = (pair (low index)
      (high index)).toNat

/-- All of it, for every number of lanes, and that the functions of `Lanes` are those at 64. -/
structure AllLanes (count : Nat) : Prop where
  read : ReadExpected count
  bitwise : BitwiseExpected count
  arithmetic : ArithmeticExpected count
  shift : ShiftExpected count
  compare : CompareExpected count
  select : SelectExpected count
  table : TableExpected count
  items : ItemsExpected count
  mask : MaskExpected count

def AnyCountExpected : Prop := ∀ count, AllLanes count

def SameExpected : Prop :=
  ofWords 64 = Lanes.ofWords ∧ add 64 = Lanes.add ∧ sub 64 = Lanes.sub ∧ mul 64 = Lanes.mul ∧ shl 64 = Lanes.shl ∧ shr 64 = Lanes.shr ∧
    eq 64 = Lanes.eq ∧ slt 64 = Lanes.slt ∧ ult 64 = Lanes.ult ∧ nonzero 64 = Lanes.nonzero ∧ select 64 = Lanes.select ∧
    table3 64 = Lanes.table3 ∧ mask? 64 = Lanes.mask?

end AMDGPU.Lanes.Many
