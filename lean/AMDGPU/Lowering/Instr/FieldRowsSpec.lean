import AMDGPU.Lowering.Instr.IntegerRowsSpec

/-!
The PTX bit-field and byte instructions `bfe`, `bfi` and `prmt`. As in `IntegerRowsSpec`, every
statement gives the result as a function of the unsigned operand values, as `PtxSem.Semantics.exec`
does.
-/

namespace AMDGPU.Lowering.Rows

/-- `bfe`: `length` bits of `a` from `position`, within the width. For a signed type the bits above
are copies of the top bit of the field, or of the sign of `a` for a field past the top. -/
def fieldValue (type : IntType) (a position length : Nat) : Int :=
  let width := type.width.bits
  let count := min length (width - position)
  let sign := type.signed ∧ length ≠ 0 ∧ a.testBit (min (position + length - 1) (width - 1))
  ((a / 2 ^ position % 2 ^ count : Nat) : Int) - (if sign then 2 ^ count else 0)

/-- The field is moved to the bottom, then up against the top and back, so the last shift extends it.
The shift opcodes take amounts modulo the width. A length of 0 and, for unsigned types, a position past
the top are therefore selected. -/
def bfeCode (type : IntType) : Code :=
  match type.width with
  | .w64 =>
    { steps := [.op2 .and (.lit 255) (.src 2), .op2 .and (.lit 255) (.src 3), .op2 .minU32 (.tmp 1) (.lit 64),
          .op2 .subU32 (.lit 64) (.tmp 2), .op1 .mov (.src 0), .op1 .mov (.src 1),
          .op2 .minU32 (.tmp 0) (.lit 63)] ++
        (if type.signed then [.shift .ashr (.tmp 6) 4] else [.shift .lshr (.tmp 0) 4]) ++
        [.cmp (.u32 .lt) (.tmp 0) (.lit 64),
          .select (if type.signed then .tmp 7 else .lit 0) (.tmp 7) (.tmp 0),
          .select (if type.signed then .tmp 8 else .lit 0) (.tmp 8) (.tmp 0),
          .shift .lshl (.tmp 3) 9,
          .shift (if type.signed then .ashr else .lshr) (.tmp 3) 11,
          .cmp (.u32 .eq) (.tmp 1) (.lit 0),
          .select (.tmp 13) (.lit 0) (.tmp 1), .select (.tmp 14) (.lit 0) (.tmp 1)]
      words := [.tmp 15, .tmp 16] }
  | _ =>
    { steps := [.op2 .and (.lit 255) (.src 1), .op2 .and (.lit 255) (.src 2), .op2 .minU32 (.tmp 1) (.lit 32),
          .op2 .subU32 (.lit 32) (.tmp 2), .op2 .minU32 (.tmp 0) (.lit 31),
          if type.signed then .op2 .ashrrev (.tmp 4) (.src 0) else .op2 .lshrrev (.tmp 0) (.src 0),
          .cmp (.u32 .lt) (.tmp 0) (.lit 32),
          .select (if type.signed then .tmp 5 else .lit 0) (.tmp 5) (.tmp 0),
          .op2 .lshlrev (.tmp 3) (.tmp 6),
          .op2 (if type.signed then .ashrrev else .lshrrev) (.tmp 3) (.tmp 7),
          .cmp (.u32 .eq) (.tmp 1) (.lit 0), .select (.tmp 8) (.lit 0) (.tmp 1)]
      words := [.tmp 9] }

/-- For every position and length, both of which PTX takes modulo 256. The PTX ISA has 32-bit and
64-bit `bfe`. -/
def FieldExtractExpected : Prop :=
  ∀ type : IntType, type.width ≠ .w16 →
    Implements (bfeCode type) [type.width, .w32, .w32] 0 [type.width] fun operands _ =>
      match operands with
      | [a, position, length] =>
        word (type.width.wrap (fieldValue type a (position % 256) (length % 256)))
      | _ => none

/-- A mask of the field and `a` moved to it, then `v_bfi_b32` for each word. -/
def bfiCode : RegWidth → Code
  | .w64 =>
    { steps := [.op2 .and (.lit 255) (.src 4), .op2 .and (.lit 255) (.src 5), .op2 .minU32 (.tmp 1) (.lit 64),
        .op2 .subU32 (.lit 64) (.tmp 2), .op1 .mov (.lit (-1)), .op1 .mov (.lit (-1)),
        .shift .lshr (.tmp 3) 4, .cmp (.u32 .eq) (.tmp 1) (.lit 0),
        .select (.tmp 6) (.lit 0) (.tmp 0), .select (.tmp 7) (.lit 0) (.tmp 0),
        .shift .lshl (.tmp 0) 8, .op1 .mov (.src 0), .op1 .mov (.src 1), .shift .lshl (.tmp 0) 12,
        .cmp (.u32 .lt) (.tmp 0) (.lit 64), .select (.lit 0) (.tmp 10) (.tmp 1),
        .select (.lit 0) (.tmp 11) (.tmp 1), .op3 .bfi (.tmp 16) (.tmp 14) (.src 2),
        .op3 .bfi (.tmp 17) (.tmp 15) (.src 3)]
      words := [.tmp 18, .tmp 19] }
  | _ =>
    { steps := [.op2 .and (.lit 255) (.src 2), .op2 .and (.lit 255) (.src 3), .op2 .minU32 (.tmp 1) (.lit 32),
        .op2 .subU32 (.lit 32) (.tmp 2), .op2 .lshrrev (.tmp 3) (.lit (-1)),
        .cmp (.u32 .eq) (.tmp 1) (.lit 0), .select (.tmp 4) (.lit 0) (.tmp 0),
        .op2 .lshlrev (.tmp 0) (.tmp 5), .op2 .lshlrev (.tmp 0) (.src 0),
        .cmp (.u32 .lt) (.tmp 0) (.lit 32), .select (.lit 0) (.tmp 6) (.tmp 1),
        .op3 .bfi (.tmp 8) (.tmp 7) (.src 1)]
      words := [.tmp 9] }

/-- `b` with the bits from `position` on taken from `a`, for every position and length modulo 256. -/
def FieldInsertExpected : Prop :=
  ∀ width : RegWidth, width ≠ .w16 →
    Implements (bfiCode width) [width, width, .w32, .w32] 0 [width] fun operands _ =>
      match operands with
      | [a, b, position, length] => word (ofBits width.bits fun i =>
          if position % 256 ≤ i ∧ i < position % 256 + length % 256 then a.testBit (i - position % 256)
          else b.testBit i)
      | _ => none

/-- Four selectors of 4 bits become bytes. `v_perm_b32` fetches the bytes by their low 3 bits. Where
bit 3 is set, `v_bfi_b32` takes the sign of the byte instead. -/
def prmtCode : Code :=
  { steps := [.op2 .and (.lit 0xf) (.src 2), .op2 .and (.lit 0xf0) (.src 2), .op2 .and (.lit 0xf00) (.src 2),
      .op2 .and (.lit 0xf000) (.src 2), .op3 .lshlOr (.tmp 1) (.lit 4) (.tmp 0),
      .op3 .lshlOr (.tmp 2) (.lit 8) (.tmp 4), .op3 .lshlOr (.tmp 3) (.lit 12) (.tmp 5),
      .op2 .and (.lit 0x07070707) (.tmp 6), .op3 .perm (.src 1) (.src 0) (.tmp 7),
      .op2 .lshrrev (.lit 3) (.tmp 6), .op2 .and (.lit 0x01010101) (.tmp 9),
      .op2 .lshlrev (.lit 8) (.tmp 10), .op2 .subU32 (.tmp 11) (.tmp 10),
      .op2 .lshrrev (.lit 7) (.tmp 8), .op2 .and (.lit 0x01010101) (.tmp 13),
      .op2 .lshlrev (.lit 8) (.tmp 14), .op2 .subU32 (.tmp 15) (.tmp 14),
      .op3 .bfi (.tmp 12) (.tmp 16) (.tmp 8)]
    words := [.tmp 17] }

/-- The default mode of `prmt`: byte `i` is byte `s % 8` of `b:a` for selector `s`, or its sign in all
bits where `s` is 8 or more. -/
def PermuteBytesExpected : Prop :=
  Implements prmtCode [.w32, .w32, .w32] 0 [.w32] fun operands _ =>
    match operands with
    | [a, b, c] => word ((List.range 4).foldl (init := 0) fun sum i =>
        let select := c / 16 ^ i % 16
        let byte := (b * 2 ^ 32 + a) / 256 ^ (select % 8) % 256
        sum + (if select ≥ 8 then (if byte ≥ 128 then 255 else 0) else byte) * 256 ^ i)
    | _ => none

end AMDGPU.Lowering.Rows
