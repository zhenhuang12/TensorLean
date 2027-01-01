import AMDGPU.Semantics.FloatFormat
import AMDGPU.Semantics.Float32
import AMDGPU.Semantics.FloatCodeSpec

/-!
Conversions between binary32 and the FP8 format of a target (section 7.3 of both manuals). gfx950 also has
forms that divide or multiply by a power of two, the exponent field of a binary32 operand.
-/

namespace AMDGPU.Fp8

open Spec.Numerics

/-- The exponent of a scale. The field 255 stands for a NaN. -/
def exponent? (scale : Word) : Option ℤ :=
  let field := (scale.extractLsb' 23 8).toNat
  if field = 255 then none else some (field - 127)

/-- The code of a finite value of the format. -/
def encode (target : Target) (negative : Bool) (magnitude : ℚ) : BitVec 8 :=
  (FloatCode.encode target.fp8 negative magnitude).setWidth 8

/-- The code of a NaN. gfx942 has one, gfx950 has one for each sign. -/
def nan (target : Target) (operand : Word) : BitVec 8 :=
  match target with
  | .gfx942 => 0x80
  | .gfx950 => if (device target).fp8NanNegative operand then 0xff else 0x7f

/-- `f32_to_fp8` and `f32_to_fp8_scale`, rounded to nearest even. `clamp` is `FP16_OVFL`. It puts the largest
finite value in place of a larger one. -/
def ofF32 (target : Target) (clamp : Bool) (scale : Option Word) (bits : Word) : BitVec 8 :=
  match scale.elim (some 0) exponent?, F32.decode bits with
  | none, _ | _, .nan => nan target bits
  | _, .inf negative =>
    if !clamp then nan target bits
    else if scale.isSome then encode target negative target.fp8.maxFinite
    else (device target).fp8Infinity negative
  | some exponent, .finite negative magnitude =>
    let rounded := target.fp8.round (magnitude * (2 : ℚ) ^ (-exponent))
    if rounded ≤ target.fp8.maxFinite then encode target negative rounded
    else if clamp then encode target negative target.fp8.maxFinite
    else nan target bits

/-- `f32_to_bf8`, rounded to nearest even. A number beyond the finite range becomes an infinity, or the largest
finite value with `clamp`. gfx942 has no code for an infinity and returns its NaN. -/
def bf8OfF32 (target : Target) (clamp : Bool) (bits : Word) : BitVec 8 :=
  let code (negative : Bool) (magnitude : ℚ) : BitVec 8 :=
    (FloatCode.encode target.bf8 negative magnitude).setWidth 8
  let infinite (negative : Bool) : BitVec 8 :=
    match target with
    | .gfx942 => 0x80
    | .gfx950 => if negative then 0xfc else 0x7c
  match F32.decode bits with
  | .nan => match target with
    | .gfx942 => 0x80
    | .gfx950 => ((device target).bf8NaN bits).val
  | .inf negative => if clamp then (device target).bf8Infinity negative else infinite negative
  | .finite negative magnitude =>
    let rounded := target.bf8.round magnitude
    if rounded ≤ target.bf8.maxFinite then code negative rounded
    else if clamp then code negative target.bf8.maxFinite
    else infinite negative

/-- `fp8_to_f32` and `fp8_to_f32_scale`. The result is exact unless it leaves the range of binary32. -/
def toF32 (target : Target) (scale : Option Word) (code : BitVec 8) : Word :=
  F32.withNaN target .cvtF32Fp8 [code.setWidth 32, scale.getD 0] <| F32.ofValue <|
    match scale.elim (some 0) exponent?, FloatCode.decode target.fp8 (code.setWidth _) with
    | some exponent, .finite negative magnitude => .finite negative (magnitude * (2 : ℚ) ^ exponent)
    | none, _ => .nan
    | _, value => value

end AMDGPU.Fp8
