import AMDGPU.Lowering.Instr.Sequence

/-!
Operands that the encodings accept. VOP3 instructions of gfx942 and gfx950 take no literal and read one scalar register
or mask at most (CDNA3 and CDNA4 manuals, section 6.2). The theorems of the rows allow any operand. `encodable` first moves
such an operand to a VGPR with `v_mov_b32`, which takes every one of them. A pair of VGPRs has to start at an even number,
so a 64-bit shift of other pairs works on a pair of temporaries. The results do not change.
-/

namespace AMDGPU.Lowering.Rows

/-- The integers from -16 to 64 and the inline constants 0.5, 1, 2, 4, of both signs, and 1/(2π). -/
def inlineWord (value : Word) : Bool :=
  value.toNat ≤ 64 || 2 ^ 32 - 16 ≤ value.toNat || value ∈ ([0x3f000000, 0xbf000000, 0x3f800000, 0xbf800000, 0x40000000,
    0xc0000000, 0x40800000, 0xc0800000, 0x3e22f983] : List Word)

/-- A VGPR or an inline constant. -/
def direct : VSrc → Bool
  | .vgpr _ => true
  | .scalar (.lit value) => inlineWord value
  | .scalar (.reg _) => false

/-- The operand itself, or the VGPR `t` after a move. -/
def held (t : Nat) (source : VSrc) : List Instr × VSrc :=
  if direct source then ([], source) else ([.vop1 .mov t source], .vgpr t)

/-- An operand for a place that an instruction does not have. -/
def noOperand : VSrc := .scalar (.lit 0)

/-- Moves for up to three operands, and an instruction that reads the results. -/
def withHeld (t : Nat) (a b c : VSrc) (instr : VSrc → VSrc → VSrc → Instr) : List Instr :=
  (held t a).1 ++ ((held (t + 1) b).1 ++ ((held (t + 2) c).1 ++ [instr (held t a).2 (held (t + 1) b).2 (held (t + 2) c).2]))

/-- A 64-bit shift. The pair `t + 4` is even when `t` is. -/
def alignedShift (t : Nat) (op : VShift64) (dst : Nat) (amount : VSrc) (value : VSrc64) : List Instr :=
  match value with
  | .scalar _ => [.shift64 op dst amount value]
  | .vgpr low =>
    if dst % 2 = 0 ∧ low % 2 = 0 then [.shift64 op dst amount value]
    else [.vop1 .mov (t + 4) (.vgpr low), .vop1 .mov (t + 5) (.vgpr (low + 1)), .shift64 op (t + 4) amount (.vgpr (t + 4)),
      .vop1 .mov dst (.vgpr (t + 4)), .vop1 .mov (dst + 1) (.vgpr (t + 5))]

/-- The instructions of the rows that have a VOP3 encoding and take operands of 32 bits. The temporaries are the six VGPRs
from `t` on. -/
def encodableInstr (t : Nat) (instr : Instr) : List Instr :=
  match instr with
  | .vop2 op dst a b => withHeld t a b noOperand fun a b _ => .vop2 op dst a b
  | .vop3 op dst a b c => withHeld t a b c fun a b c => .vop3 op dst a b c
  | .vcndmask dst a b mask => withHeld t a b noOperand fun a b _ => .vcndmask dst a b mask
  | .vcmp op dst a b => withHeld t a b noOperand fun a b _ => .vcmp op dst a b
  | .addCarry subtract dst carryOut a b carryIn => withHeld t a b noOperand fun a b _ => .addCarry subtract dst carryOut a b carryIn
  | .shift64 op dst amount value => (held t amount).1 ++ alignedShift t op dst (held t amount).2 value
  | .fop1 target op dst a => withHeld t a.source noOperand noOperand fun x _ _ => .fop1 target op dst ⟨x, a.negative⟩
  | .fop2 target op dst a b => withHeld t a.source b.source noOperand fun x y _ => .fop2 target op dst ⟨x, a.negative⟩ ⟨y, b.negative⟩
  | .fop3 target op dst a b c =>
    withHeld t a.source b.source c.source fun x y z => .fop3 target op dst ⟨x, a.negative⟩ ⟨y, b.negative⟩ ⟨z, c.negative⟩
  | _ => [instr]

def encodable (t : Nat) (code : List Instr) : List Instr := code.flatMap (encodableInstr t)

/-- The operands of these instructions are VGPRs and inline constants, and pairs of a shift are even. -/
def DirectOperands : Instr → Prop
  | .vop2 _ _ a b | .vcndmask _ a b _ | .vcmp _ _ a b | .addCarry _ _ _ a b _ => direct a = true ∧ direct b = true
  | .vop3 _ _ a b c => direct a = true ∧ direct b = true ∧ direct c = true
  | .shift64 _ dst amount value => direct amount = true ∧ ∀ low : Nat, value = .vgpr low → dst % 2 = 0 ∧ low % 2 = 0
  | .fop1 _ _ _ a => direct a.source = true
  | .fop2 _ _ _ a b => direct a.source = true ∧ direct b.source = true
  | .fop3 _ _ _ a b c => direct a.source = true ∧ direct b.source = true ∧ direct c.source = true
  | _ => True

/-- The sequence gives the same registers, `SCC` included, except the six temporaries. -/
def EncodableExpected : Prop :=
  ∀ (t : Nat) (code : List Instr) (r r' : Regs), t % 2 = 0 → Run code r r' → (∀ instr ∈ code, ∀ k < 6, t + k ∉ instr.vregs) →
    (∃ r'', Run (encodable t code) r r'' ∧ Keeps r' r'' ((List.range 6).map (t + ·)) [] ∧ r''.scc = r'.scc) ∧
      ∀ instr ∈ encodable t code, DirectOperands instr

end AMDGPU.Lowering.Rows
