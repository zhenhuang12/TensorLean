import AMDGPU.Lowering.Instr.HalfOrderSpec
import AMDGPU.Lowering.Instr.UnaryRowsSpec

/-!
`fmax3` of `.f64`, `.f16`, `.bf16`, `.f16x2` and `.bf16x2`. PTX has no result for a NaN here (`FP.bin`). For numbers and
infinities the result is the largest operand. `FloatMax3Expected` is the row for `.f32`.
-/

namespace AMDGPU.Lowering.Rows

open F32 (order)

/-- The largest of three register pairs. -/
def doubleMax3 (target : Target) (dst a b c temp : Nat) : List Instr :=
  [.f64 target .max temp ⟨.vgpr a, false⟩ ⟨.vgpr b, false⟩ ⟨.scalar (.lit 0), false⟩,
    .f64 target .max dst ⟨.vgpr temp, false⟩ ⟨.vgpr c, false⟩ ⟨.scalar (.lit 0), false⟩]

def DoubleMax3Expected : Prop :=
  ∀ (target : Target) (dst a b c temp : Nat) (r : Regs), (c + 1 < temp ∨ temp + 1 < c) →
    DoubleResult (doubleMax3 target dst a b c temp) r dst [temp, temp + 1] fun lane value => r.exec[lane] = true →
      ∀ p q s, order (F64.decode (r.vsrc64 lane (.vgpr a))) = some p → order (F64.decode (r.vsrc64 lane (.vgpr b))) = some q →
        order (F64.decode (r.vsrc64 lane (.vgpr c))) = some s → order (F64.decode value) = some (p ⊔ q ⊔ s)

/-- Binary16 has a packed maximum. A bf16 half is the upper half of its binary32 code, with zeros below. The
maximum of the upper halves is masked, because a NaN there may have other bits below. -/
def halfMax3 (target : Target) (element : Element) (dst a b c temp : Nat) : List Instr :=
  let both (register : Nat) : HalfSrc × HalfSrc := (⟨.vgpr register, false, false⟩, ⟨.vgpr register, true, false⟩)
  let zero : HalfSrc := ⟨.scalar (.lit 0), false, false⟩
  let read (register : Nat) : FSrc := ⟨.vgpr register, false⟩
  match element with
  | .f16 => [.pkF16 target .max temp (both a) (both b) (zero, zero), .pkF16 target .max dst (both temp) (both c) (zero, zero)]
  | _ =>
    [.vop2 .lshlrev temp (.scalar (.lit 16)) (.vgpr a), .vop2 .lshlrev (temp + 1) (.scalar (.lit 16)) (.vgpr b),
      .vop2 .lshlrev (temp + 2) (.scalar (.lit 16)) (.vgpr c),
      .fop3 target .max3 (temp + 3) (read temp) (read (temp + 1)) (read (temp + 2)),
      .vop2 .and temp (.scalar (.lit 0xffff0000)) (.vgpr a), .vop2 .and (temp + 1) (.scalar (.lit 0xffff0000)) (.vgpr b),
      .vop2 .and (temp + 2) (.scalar (.lit 0xffff0000)) (.vgpr c),
      .fop3 target .max3 (temp + 4) (read temp) (read (temp + 1)) (read (temp + 2)),
      .vop2 .lshrrev (temp + 3) (.scalar (.lit 16)) (.vgpr (temp + 3)),
      .vop2 .and (temp + 4) (.scalar (.lit 0xffff0000)) (.vgpr (temp + 4)), .vop2 .or dst (.vgpr (temp + 4)) (.vgpr (temp + 3))]

/-- Both halves. The types of one element use the lower one. -/
def HalfMax3Expected : Prop :=
  ∀ (target : Target) (element : Element) (dst a b c temp : Nat) (r : Regs), element = .f16 ∨ element = .bf16 →
    (∀ index ∈ [a, b, c], index < temp ∨ temp + 5 ≤ index) →
    TypedResult (halfMax3 target element dst a b c temp) r dst ((List.range 5).map (temp + ·)) [] fun lane value =>
      ∀ high p q s, order (halfValue element (r.vgpr a)[lane] high) = some p → order (halfValue element (r.vgpr b)[lane] high) = some q →
        order (halfValue element (r.vgpr c)[lane] high) = some s → order (halfValue element value high) = some (p ⊔ q ⊔ s)

end AMDGPU.Lowering.Rows
