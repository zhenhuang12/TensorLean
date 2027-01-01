import AMDGPU.Symbolic.Meaning.Steps

/-!
The start of the symbolic runs of `Contracts.LdsUse`, and the bounds of the nodes that they use. The modules that
evaluate these runs import no proofs, which keeps their memory small.
-/

namespace AMDGPU.Symbolic.Contracts

namespace LdsUse

/-- Every register is a symbol except `EXEC`, which enables all lanes. The first 64 words only load the arguments
that the firmware did not preload. -/
def start : SymPoint := { regs := .launch [(execReg, 0xffffffff), (execReg + 1, 0xffffffff)], pc := 64 }

/-- One more than the largest node that the operations of each barrier interval use. -/
def bounds (events : List Event) (intervals : Nat) : List Nat :=
  (List.range intervals).map fun interval => events.foldl (fun bound event => match event with
    | .access at_ op => bif at_.beq interval then op.ids.foldl (fun bound id => max bound (id + 1)) bound else bound
    | _ => bound) 0

end LdsUse

end AMDGPU.Symbolic.Contracts
