import AMDGPU.Lowering.Instr.Sequence
import AMDGPU.Semantics.WaitStates

/-!
Wait states for the sequences of the PTX rows. `padded` inserts `s_nop` after each instruction, as many
states as any later instruction of the sequence needs by `Instr.requiredStates`. The register results do
not change, so every statement about a `Run` holds for a sequence that the hardware executes as modeled.
-/

namespace AMDGPU.Lowering.Rows

/-- `s_nop` waits for at most 16 states. -/
def idle (states : Nat) : List Instr :=
  if states = 0 then []
  else if states ≤ 16 then [.nop states]
  else [.nop 16, .nop (states - 16)]

/-- The states that any instruction of `rest` requires after `first`. -/
def statesAfter (target : Target) (first : Instr) (rest : List Instr) : Nat :=
  rest.foldr (fun second states => max (Instr.requiredStates target first second) states) 0

def padded (target : Target) : List Instr → List Instr
  | [] => []
  | first :: rest => first :: (idle (statesAfter target first rest) ++ padded target rest)

/-- Padding keeps the result of a sequence and gives it all its wait states. -/
def PaddedExpected : Prop :=
  ∀ (target : Target) (code : List Instr) (r r' : Regs), Run code r r' →
    Run (padded target code) r r' ∧ Instr.wellSpaced target (padded target code) = true ∧
      ∀ instr ∈ padded target code, instr ∈ code ∨ ∃ states ≤ 16, instr = .nop states

/-- Sequences with all their wait states can follow each other after `maxStates` idle states. -/
def JoinedExpected : Prop :=
  ∀ (target : Target) (before after : List Instr), Instr.wellSpaced target before = true →
    Instr.wellSpaced target after = true →
    Instr.wellSpaced target (before ++ idle Instr.maxStates ++ after) = true

end AMDGPU.Lowering.Rows
