import AMDGPU.Symbolic.Simplify.Engine

/-!
Rules that need the range of a term or its low zero bits. A disjoint `or` becomes a sum, a
signed shift of a value that is not negative an unsigned one, and a mask or a shift that has no effect
or leaves nothing is removed.
-/

namespace AMDGPU.Symbolic.Simplify

open Term (bin)

/-- How deep the analyses below look into a term. -/
def analysisDepth : Nat := 5

/-- A `width` with every lane below `2 ^ width`, at most 32. -/
def width (G : Graph) : (depth : Nat) → Id → Nat
  | 0, _ => 32
  | depth + 1, id =>
    match G.get id with
    | some ⟨.const value, []⟩ => bif value.beq 0 then 0 else Nat.min 32 (value.log2 + 1)
    | some ⟨.lane, []⟩ => 6
    | some ⟨.laneBit, _⟩ => 1
    | some ⟨.lanes op, args⟩ =>
      match op, args with
      | .bin op, [a, b] =>
        match op with
        | .and => Nat.min (width G depth a) (width G depth b)
        | .or | .xor => Nat.max (width G depth a) (width G depth b)
        | .add => Nat.min 32 (Nat.max (width G depth a) (width G depth b) + 1)
        | .mul => Nat.min 32 (width G depth a + width G depth b)
        | .shl =>
          match G.const? b with
          | some c => Nat.min 32 (width G depth a + c)
          | none => 32
        | .shr =>
          match G.const? b with
          | some c => bif c.blt 32 then width G depth a - c else 32
          | none => 32
        | .sub | .sar => 32
      | .select, [_, a, b] => Nat.max (width G depth a) (width G depth b)
      | .eq, _ | .slt, _ | .nonzero, _ | .carry _, _ | .scmp _, _ | .vcmp _, _ => 1
      | _, _ => 32
    | _ => 32

/-- The largest `count` up to `limit` with `2 ^ count` dividing the value. -/
def trailingZeros : (limit : Nat) → Nat → Nat
  | 0, _ => 0
  | limit + 1, value => bif (value % 2).beq 0 then trailingZeros limit (value / 2) + 1 else 0

/-- A number of low bits that are 0 in every lane, at most 32. -/
def lowZeros (G : Graph) : (depth : Nat) → Id → Nat
  | 0, _ => 0
  | depth + 1, id =>
    match G.get id with
    | some ⟨.const value, []⟩ => trailingZeros 32 value
    | some ⟨.lanes op, args⟩ =>
      match op, args with
      | .bin op, [a, b] =>
        match op with
        | .and => Nat.max (lowZeros G depth a) (lowZeros G depth b)
        | .or | .xor | .add | .sub => Nat.min (lowZeros G depth a) (lowZeros G depth b)
        | .mul => Nat.min 32 (lowZeros G depth a + lowZeros G depth b)
        | .shl =>
          match G.const? b with
          | some c => bif c.blt 32 then Nat.min 32 (lowZeros G depth a + c) else 0
          | none => 0
        | .shr | .sar => 0
      | .select, [_, a, b] => Nat.min (lowZeros G depth a) (lowZeros G depth b)
      | _, _ => 0
    | _ => 0

/-- The `count` of a mask `2 ^ count - 1` of low bits. -/
def lowMask? (value : Nat) : Option Nat :=
  let count := (value + 1).log2
  bif (2 ^ count).beq (value + 1) then some count else none

/-- `a & (2 ^ count - 1)`, where `mask` is the node of the constant. -/
def maskLow (G : Graph) (a mask : Id) (count : Nat) : Option Term :=
  bif (width G analysisDepth a).ble count then some (.ref a)
  else bif count.ble (lowZeros G analysisDepth a) then some (.app0 (.const 0))
  else match G.get a with
    | some ⟨.lanes (.bin .add), [x, y]⟩ =>
      bif count.ble (lowZeros G analysisDepth x) then some (bin .and (.ref y) (.ref mask))
      else bif count.ble (lowZeros G analysisDepth y) then some (bin .and (.ref x) (.ref mask))
      else none
    | _ => none

def lowBits : Rule
  | G, .lanes (.bin .and), [a, b] =>
    match G.const? b with
    | none => none
    | some value =>
      match lowMask? value with
      | none => none
      | some count => bif count.ble 32 then maskLow G a b count else none
  | G, .lanes (.bin .shr), [a, b] =>
    match G.const? b with
    | none => none
    | some c =>
      bif c.blt 32 && (width G analysisDepth a).ble c then some (.app0 (.const 0)) else none
  | G, .lanes (.bin .or), [a, b] =>
    bif (width G analysisDepth a).ble (lowZeros G analysisDepth b) ||
      (width G analysisDepth b).ble (lowZeros G analysisDepth a) then
      some (bin .add (.ref a) (.ref b))
    else none
  | G, .lanes (.bin .sar), [a, b] =>
    bif (width G analysisDepth a).ble 31 then some (bin .shr (.ref a) (.ref b)) else none
  | _, _, _ => none

def bitRules : List Rule := [lowBits]

end AMDGPU.Symbolic.Simplify
