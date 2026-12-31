import AMDGPU.Lowering.Instr.ConvertOnceSpec

/-!
`cvt.sat` from an integer of 8 to 128 bits to any float type. An integer clamped to [0, 1] is 1 when it is positive and 0
otherwise, so the row is a comparison.
-/

namespace AMDGPU.Lowering.Rows

/-- The word of 1, or the high word for `.f64`, whose low word is 0. -/
def Element.oneWord (element : Element) : Word := match element with
  | .f32 => 0x3f800000 | .f16 => 0x3c00 | .bf16 => 0x3f80 | .f64 => 0x3ff00000

/-- `sources` are the words of the integer from the lowest on. A shorter integer has one word, shifted to the top
by `above` bits. `temp` gets all bits, and `temp + 1` the highest word. -/
def positiveCode (signed : Bool) (above : Nat) (a b c d : VSrc) (temp p : Nat) : List Instr :=
  [.vop2 .lshlrev (temp + 1) (.scalar (.lit (BitVec.ofNat 32 above))) d,
    .vop3 .or3 temp a b c, .vop2 .or temp (.vgpr temp) (.vgpr (temp + 1)),
    .vcmp (.u32 .ne) p (.scalar (.lit 0)) (.vgpr temp),
    .vcmp (if signed then .i32 .le else .u32 .le) (p + 2) (.scalar (.lit 0)) (.vgpr (temp + 1)),
    .sand64 p (.reg p) (.reg (p + 2))]

/-- The integer of the four words. A shorter integer has zeros in the low words. -/
def satWords (signed : Bool) (a b c d : Word) : ℤ :=
  if signed then (d ++ c ++ b ++ a : BitVec 128).toInt else (d ++ c ++ b ++ a : BitVec 128).toNat

/-- The result is exactly the clamped integer in every float type. For `.f64` the word is the high one. Integers of 64 bits use the
words `c` and `d` and zeros for the others, and integers of up to 32 bits use `d` with the shift `32 - bits`. The scale
of the four words does not matter for the sign. -/
def ConvertSatExpected : Prop :=
  (∀ (result : Element) (signed : Bool) (above : Nat) (dst : Nat) (a b c d : VSrc) (temp p : Nat) (r : Regs), above < 32 →
    p + 4 ≤ execReg → dst ≠ temp → dst ≠ temp + 1 → (∀ source ∈ [a, b, c, d], source ≠ .vgpr temp ∧ source ≠ .vgpr (temp + 1)) →
    TypedResult (positiveCode signed above a b c d temp p ++ [.vcndmask dst (.scalar (.lit 0)) (.scalar (.lit result.oneWord)) p])
      r dst [temp, temp + 1] ((List.range 4).map (p + ·)) fun lane value =>
        value = if 0 < satWords signed (r.vsrc lane a) (r.vsrc lane b) (r.vsrc lane c) (r.vsrc lane d <<< above) then result.oneWord
          else 0) ∧
  (∀ (width : ShortWidth) (signed : Bool) (x : Word),
    0 < satWords signed 0 0 0 (x <<< (32 - width.bits)) ↔ 0 < width.read signed x) ∧
  (∀ (signed : Bool) (x : BitVec 64), 0 < satWords signed 0 0 (x.extractLsb' 0 32) (x.extractLsb' 32 32) ↔ 0 < readWide signed x) ∧
  ∀ result : Element, result.value (if result = .f64 then 0 else result.oneWord) (if result = .f64 then result.oneWord else 0) =
      .finite false 1 ∧ result.value 0 0 = .finite false 0

end AMDGPU.Lowering.Rows
