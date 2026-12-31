import AMDGPU.Lowering.Instr.StraightSpec

/-!
Registers whose lanes take words from any registers and lanes, in an order that is known when the code is written.
`v_readlane_b32` and `v_writelane_b32` ignore `EXEC`, so the lanes that give a word may be inactive.
-/

namespace AMDGPU.Lowering.Rows

/-- The source of a word: a register of a lane, or a constant. -/
inductive Origin | of (register : Nat) (lane : Fin 64) | word (value : Word)

def Origin.value (r : Regs) : Origin → Word
  | .of register lane => (r.vgpr register)[lane]
  | .word value => value

/-- Lane `lane` of `dst` gets the word of `origin`. -/
def gatherLane (s dst : Nat) (lane : Fin 64) : Origin → List Instr
  | .of register from' => [.readlane s register (.lit (BitVec.ofNat 32 from')), .writelane dst (.reg s) (.lit (BitVec.ofNat 32 lane))]
  | .word value => [.smov s (.lit value), .writelane dst (.reg s) (.lit (BitVec.ofNat 32 lane))]

/-- `count` registers from `first`. -/
def gather (s first count : Nat) (origin : Nat → Fin 64 → Origin) : List Instr :=
  (List.range count).flatMap fun index => (List.finRange 64).flatMap fun lane => gatherLane s (first + index) lane (origin index lane)

/-- All lanes of the registers get their words, also the inactive ones. -/
def GatherExpected : Prop :=
  ∀ (s first count : Nat) (origin : Nat → Fin 64 → Origin) (r : Regs),
    (∀ index < count, ∀ lane register from', origin index lane = .of register from' →
      register < first ∨ first + count ≤ register) →
    ∃ r', Run (gather s first count origin) r r' ∧
      (∀ index < count, ∀ lane : Fin 64, (r'.vgpr (first + index))[lane] = (origin index lane).value r) ∧
      Keeps r r' ((List.range count).map (first + ·)) [s]

end AMDGPU.Lowering.Rows
