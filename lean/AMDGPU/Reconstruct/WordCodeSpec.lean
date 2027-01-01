import AMDGPU.Lowering.Instr.SwapLoopSpec
import AMDGPU.Reconstruct.NumberedCodeSpec

/-! Code of one lane on words at constant addresses, which the sequences between workgroups share. -/

namespace AMDGPU.Lowering.Rows

/-- A byte of the word at a place of one of the spaces. -/
def WordAt (space : Space) (place : Nat) (space' : Space) (byte : Nat) : Prop := space' = space ∧ place ≤ byte ∧ byte < place + 4

/-- The registers: `blank` holds 0, `addr` and `addr + 1` get addresses, `value` gets what is read, and the SGPR `t` what a wait has seen. The
SGPR `want` is what a wait is for. -/
structure WordRegs where
  blank : Nat
  addr : Nat
  value : Nat
  t : Nat
  want : Nat

namespace WordRegs

variable (c : WordRegs)

structure Apart : Prop where
  value : c.value ∉ [c.blank, c.addr, c.addr + 1]
  blank : c.blank ∉ [c.addr, c.addr + 1]
  want : c.want ≠ c.t
  below : c.t < execReg

/-- `addr` gets an address. -/
def aim (space : Space) (place : Nat) : List Instr :=
  match space with
  | .lds => [.vop1 .mov c.addr (.scalar (.lit (BitVec.ofNat 32 place)))]
  | .global => [.vop1 .mov c.addr (.scalar (.lit (BitVec.ofNat 32 place))), .vop1 .mov (c.addr + 1) (.scalar (.lit (BitVec.ofNat 32 (place / 2 ^ 32))))]

/-- `addr` can hold the address. -/
def Fits (space : Space) (place : Nat) : Prop := place < match space with | .lds => 2 ^ 32 | .global => 2 ^ 64

/-- Read by adding 0, which is not answered from a cache. -/
def load (space : Space) (place : Nat) : List Instr :=
  c.aim space place ++ [.atomic .add (some c.value) (wordAddress space c.addr) c.blank 0, waitAll]

/-- Write a register to a word. -/
def store (space : Space) (place register : Nat) : List Instr :=
  c.aim space place ++ [.atomic .swap none (wordAddress space c.addr) register 0, waitAll]

/-- Copy `words` words, one after the other. -/
def copy (from' to' : Space × Nat) (words : Nat) : List Instr :=
  (List.range words).flatMap fun k => c.load from'.1 (from'.2 + 4 * k) ++ c.store to'.1 (to'.2 + 4 * k) c.value

/-- Wait until a word of global memory is at least `want`. -/
def turn : List Instr :=
  [.atomic .add (some c.value) (.global c.addr 0) c.blank 0, waitAll] ++ [.readfirstlane c.t c.value, .scmp .ltU32 (.reg c.t) (.reg c.want)]

def Waits (program : Program) (place pc stop : Nat) : Prop := ∃ top, PlacedAt program pc (c.aim .global place) top ∧ LoopAt program top c.turn stop

/-- One lane acts for the warp. -/
structure Ready (r : Regs) (lane : Fin 64) : Prop where
  one : ∀ other : Fin 64, r.exec[other] = decide (other = lane)
  blank : (r.vgpr c.blank)[lane] = 0

end WordRegs

end AMDGPU.Lowering.Rows
