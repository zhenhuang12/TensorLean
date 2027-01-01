import AMDGPU.Lowering.Instr.SwapLoopSpec
import AMDGPU.Lowering.Instr.ArriveRowSpec
import AMDGPU.Lowering.Instr.PollSpec

/-! Code of one lane on words at constant addresses, which the sequences between workgroups share. -/

namespace AMDGPU.Lowering.Rows

/-- Instructions take space, as all decoded ones do. -/
def Positive (program : Program) : Prop := ∀ pc entry, program pc = some entry → 0 < entry.2

/-- The wave has not yet been at the end of the code after step `k`. -/
def NotYet {Group : Type} {waves : Nat} (g : Group) (i : Fin waves) (run : Nat → Machine Group waves) (k stop : Nat) (q : Nat) : Prop :=
  ∀ b, k < b → b ≤ q → ¬Rests g i stop (run b)

/-- The bytes of a word belong to `own`. -/
def Owns (own : Space → Nat → Prop) (space : Space) (place : Nat) : Prop := ∀ k < 4, own space (place + k)

/-- A byte of the word at a place of one of the spaces. -/
def WordAt (space : Space) (place : Nat) (space' : Space) (byte : Nat) : Prop := space' = space ∧ place ≤ byte ∧ byte < place + 4

/-- `total` counts without a bound what the word at `place` of global memory counts modulo `2 ^ 32`. It never decreases, and no step adds `2 ^ 32`. -/
structure Totals {Group : Type} {waves : Nat} (run : Nat → Machine Group waves) (place : Nat) (total : Nat → Nat) : Prop where
  word : ∀ k, counter (run k) place = total k % 2 ^ 32
  rises : ∀ k, total k ≤ total (k + 1)
  slow : ∀ k, total (k + 1) < total k + 2 ^ 32
  /-- Only atomic operations change the word, so every workgroup finds its last value. -/
  settled : ∀ k, ∀ b < 4, (run k).Settled (place + b)

/-- The two numbers are close enough to be compared by the sign of the difference of their words. -/
def NearCount (a b : Nat) : Prop := a < b + 2 ^ 31 ∧ b < a + 2 ^ 31

/-- The registers: `blank` holds 0, `addr` and `addr + 1` get addresses, `value` gets what is read, and the SGPR `t` how far a word that ended a wait was past `want`. The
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

/-- Wait until a word of global memory has come to `want`. The word may wrap: the test is the sign of the difference, which `t` has at the end. -/
def turn : List Instr :=
  [.atomic .add (some c.value) (.global c.addr 0) c.blank 0, waitAll] ++
    [.readfirstlane c.t c.value, .sop2 .subU32 c.t (.reg c.t) (.reg c.want), .scmp .ltI32 (.reg c.t) (.lit 0)]

def Waits (program : Program) (place pc stop : Nat) : Prop := ∃ top, PlacedAt program pc (c.aim .global place) top ∧ LoopAt program top c.turn stop

/-- One lane acts for the warp. -/
structure Ready (r : Regs) (lane : Fin 64) : Prop where
  one : ∀ other : Fin 64, r.exec[other] = decide (other = lane)
  blank : (r.vgpr c.blank)[lane] = 0

end WordRegs

end AMDGPU.Lowering.Rows
