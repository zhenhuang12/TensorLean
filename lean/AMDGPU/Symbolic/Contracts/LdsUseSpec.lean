import AMDGPU.Frontend.DecodeMode
import AMDGPU.Symbolic.MetaTheory.LdsTables

/-!
Expected use of LDS by captured code: its symbolic run ends, and for every launch of a workgroup with 256
work-items the accesses are safe and each interval leaves what the tables say.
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

/-- The run of the code that takes its open branches as in `decisions` ends, and `LdsTables.Facts` holds for its
operations in every workgroup of 4 waves that starts with its work-item numbers in `v0`. In the intervals of
`tables.assumed` this needs that lanes that store the same word store the same value. -/
def LdsUseExpected (target : AMDGPU.Target) (words : List Nat) (decisions : List Bool)
    (tables : LdsTables) : Prop :=
  ∃ entries last events, Decode.codeInMode target Decode.Mode.standard words = .ok entries ∧
    run (Code.ofEntries entries) [] 60000 decisions LdsUse.start = .ok (last, events) ∧ last.finished = true ∧
    ∀ (Group : Type) (launch : Launch Group tables.waves) (access : Access) (g : Group),
      access.ldsBytes = tables.bytes →
      (∀ i (lane : Fin 64), ((launch.regs g i).vgpr 0)[lane] = BitVec.ofNat 32 (64 * i + lane)) →
      (∀ interval ∈ tables.assumed,
        CanonHolds last.regs.graph events (tables.canon interval) interval (storedEnv launch last.regs.graph events g)) →
      tables.Facts last.regs.graph events launch access g

end AMDGPU.Symbolic.Contracts
