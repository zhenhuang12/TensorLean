import AMDGPU.Symbolic.SymTerm

/-! Arithmetic on all lanes of a wave at once. One natural number holds the word of lane `t` in its
bits `64 * t` to `64 * t + 31`, and zeros between the words. The kernel evaluates natural number
operations natively, so an operation on 64 lanes costs a few steps. This is the AMDGPU counterpart
of `Reconstruct/DlfDrf/SimdVec.lean`. The expected results are in `LanesSpec`. -/

namespace AMDGPU.Lanes

open Symbolic

/-- The words of `count` lanes in one number. -/
def pack : (count : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | count + 1, value => value 0 + 2 ^ 64 * pack count fun lane => value (lane + 1)

/-- The word of a lane. -/
def lane (packed index : Nat) : Nat := (packed >>> (64 * index)) % 2 ^ 32

/-- What a term stands for, as one number. -/
def ofWords (words : LaneWord) : Nat :=
  pack 64 fun index => if inside : index < 64 then (words ⟨index, inside⟩).toNat else 0

/-- 1 in every lane. -/
def ones : Nat := (2 ^ 4096 - 1) / (2 ^ 64 - 1)

/-- The largest word in every lane. -/
def full : Nat := (2 ^ 32 - 1) * ones

/-- The sign bit in every lane. -/
def signs : Nat := 2 ^ 31 * ones

/-- The word that every lane holds, if they hold the same. -/
def uniform? (a : Nat) : Option Nat := bif a.beq (a % 2 ^ 32 * ones) then some
    (a % 2 ^ 32) else none

def map2 (op : Nat → Nat → Nat) (a b : Nat) : Nat :=
    pack 64 fun index => op (lane a index) (lane b index)

def add (a b : Nat) : Nat := (a + b) &&& full

def sub (a b : Nat) : Nat := a + 2 ^ 32 * ones - b &&& full

def scale (a factor : Nat) : Nat := a * factor &&& full

def mul (a b : Nat) : Nat :=
  match uniform? b with
  | some factor => scale a factor
  | none => match uniform? a with
    | some factor => scale b factor
    | none => map2 (fun x y => x * y % 2 ^ 32) a b

def shl (a b : Nat) : Nat :=
  match uniform? b with
  | some amount => scale a (2 ^ (amount % 32))
  | none => map2 (fun x y => x * 2 ^ (y % 32) % 2 ^ 32) a b

def shr (a b : Nat) : Nat :=
  match uniform? b with
  | some amount => a >>> (amount % 32) &&& full
  | none => map2 (fun x y => x / 2 ^ (y % 32)) a b

/-- 1 in the lanes that do not hold 0. -/
def nonzero (a : Nat) : Nat := (a + full) >>> 32 &&& ones

/-- 1 in the lanes where the words are equal. -/
def eq (a b : Nat) : Nat := ones ^^^ nonzero (a ^^^ b)

/-- 1 in the lanes where the first word is less as an unsigned number. -/
def ult (a b : Nat) : Nat := (b + full - a) >>> 32 &&& ones

/-- 1 in the lanes where the first word is less as a signed number. -/
def slt (a b : Nat) : Nat := ult (a ^^^ signs) (b ^^^ signs)

/-- The second number in the lanes where the first is not 0, else the third. -/
def select (condition a b : Nat) : Nat :=
  let chosen := nonzero condition * (2 ^ 32 - 1)
  (a &&& chosen) ||| (b &&& (full ^^^ chosen))

/-- One product of a truth table over three operands. -/
def minterm (a b c : Nat) (index : Nat) : Nat :=
  (bif index.testBit 2 then a else full ^^^ a) &&& (bif index.testBit 1 then b else full ^^^ b) &&&
    (bif index.testBit 0 then c else full ^^^ c)

def table3 (table a b c : Nat) : Nat :=
  (List.range 8).foldl (fun result index =>
    bif table.testBit index then result ||| minterm a b c index else result) 0

/-- The mask with these halves, if they are the same in every lane. -/
def mask? (low high : Nat) : Option Nat :=
  match uniform? low, uniform? high with
  | some low, some high => some (low + 2 ^ 32 * high)
  | _, _ => none

/-- The bits of a 64-bit mask, one in each lane. -/
def bits (mask : Nat) : Nat := pack 64 fun index => mask >>> index % 2

/-- The first lane of a mask, or 0. -/
def firstOf (mask : Nat) : Nat := ((List.range 64).find? mask.testBit).getD 0

end AMDGPU.Lanes
