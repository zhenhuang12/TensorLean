import AMDGPU.Reconstruct.Lanes

/-! The arithmetic of `Lanes` for any number of lanes, so that one number can hold a word of every work-item of a workgroup or of a grid. `SimdVec` of PTX
takes the number of threads in the same way. At 64 lanes these are the functions of `Lanes`. -/

namespace AMDGPU.Lanes.Many

/-- A word of each lane. -/
abbrev Words (count : Nat) := Fin count → Word

variable (count : Nat)

/-- What a term stands for, as one number. -/
def ofWords (words : Words count) : Nat :=
  pack count fun index => if inside : index < count then (words ⟨index, inside⟩).toNat else 0

/-- 1 in every lane. -/
def ones : Nat := (2 ^ (64 * count) - 1) / (2 ^ 64 - 1)

/-- The largest word in every lane. -/
def full : Nat := (2 ^ 32 - 1) * ones count

/-- The sign bit in every lane. -/
def signs : Nat := 2 ^ 31 * ones count

/-- The word that every lane holds, if they hold the same. -/
def uniform? (a : Nat) : Option Nat := bif a.beq (a % 2 ^ 32 * ones count) then some
    (a % 2 ^ 32) else none

def map2 (op : Nat → Nat → Nat) (a b : Nat) : Nat :=
    pack count fun index => op (lane a index) (lane b index)

def add (a b : Nat) : Nat := (a + b) &&& full count

def sub (a b : Nat) : Nat := a + 2 ^ 32 * ones count - b &&& full count

def scale (a factor : Nat) : Nat := a * factor &&& full count

def mul (a b : Nat) : Nat :=
  match uniform? count b with
  | some factor => scale count a factor
  | none => match uniform? count a with
    | some factor => scale count b factor
    | none => map2 count (fun x y => x * y % 2 ^ 32) a b

def shl (a b : Nat) : Nat :=
  match uniform? count b with
  | some amount => scale count a (2 ^ (amount % 32))
  | none => map2 count (fun x y => x * 2 ^ (y % 32) % 2 ^ 32) a b

def shr (a b : Nat) : Nat :=
  match uniform? count b with
  | some amount => a >>> (amount % 32) &&& full count
  | none => map2 count (fun x y => x / 2 ^ (y % 32)) a b

/-- The shift that keeps the sign, by the same amount in every lane if it can. -/
def sar (a b : Nat) : Nat :=
  match uniform? count b with
  | some amount => ((a ^^^ signs count) >>> (amount % 32) &&& full count) + 2 ^ 32 * ones count - 2 ^ (31 - amount % 32) * ones count &&& full count
  | none => map2 count (fun x y => ((x ^^^ 2 ^ 31) >>> (y % 32) + 2 ^ 32 - 2 ^ (31 - y % 32)) % 2 ^ 32) a b

/-- The numbers of the work-items from `first` on. -/
def items (first : Nat) : Nat := pack count fun index => first + index

/-- 1 in the lanes that do not hold 0. -/
def nonzero (a : Nat) : Nat := (a + full count) >>> 32 &&& ones count

/-- 1 in the lanes where the words are equal. -/
def eq (a b : Nat) : Nat := ones count ^^^ nonzero count (a ^^^ b)

/-- 1 in the lanes where the first word is less as an unsigned number. -/
def ult (a b : Nat) : Nat := (b + full count - a) >>> 32 &&& ones count

/-- 1 in the lanes where the first word is less as a signed number. -/
def slt (a b : Nat) : Nat := ult count (a ^^^ signs count) (b ^^^ signs count)

/-- The second number in the lanes where the first is not 0, else the third. -/
def select (condition a b : Nat) : Nat :=
  let chosen := nonzero count condition * (2 ^ 32 - 1)
  (a &&& chosen) ||| (b &&& (full count ^^^ chosen))

/-- One product of a truth table over three operands. -/
def minterm (a b c : Nat) (index : Nat) : Nat :=
  (bif index.testBit 2 then a else full count ^^^ a) &&& (bif index.testBit 1 then b else full count ^^^ b) &&&
    (bif index.testBit 0 then c else full count ^^^ c)

def table3 (table a b c : Nat) : Nat :=
  (List.range 8).foldl (fun result index =>
    bif table.testBit index then result ||| minterm count a b c index else result) 0

/-- The mask with these halves, if they are the same in every lane. -/
def mask? (low high : Nat) : Option Nat :=
  match uniform? count low, uniform? count high with
  | some low, some high => some (low + 2 ^ 32 * high)
  | _, _ => none

end AMDGPU.Lanes.Many
