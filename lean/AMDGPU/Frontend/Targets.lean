import AMDGPU.Frontend.Registers
import AMDGPU.Semantics.WaitStates

/-!
Execution stays inside the code. Every instruction up to the last branch or `s_endpgm` continues at the
start of another one, or ends the program. The words behind that are the padding a compiler adds for
instruction prefetch.
-/

namespace AMDGPU.Frontend

/-- Execution always continues with the next instruction. -/
def isPlain : Instr → Bool
  | .endpgm | .branch _ | .cbranch .. => false
  | _ => true

/-- The word a branch at `pc` names. The semantics continue at word 0 when it is negative, so such a
branch must be rejected before they apply. -/
def branchTarget? (instr : Instr) (next : Nat) : Option Int :=
  match instr with
  | .branch offset | .cbranch _ offset => some (next + offset)
  | _ => none

theorem isPlain_cases {instr : Instr} (plain : isPlain instr = true) (next : Nat) :
    instr.successors next = [next] ∧ branchTarget? instr next = none := by
  cases instr <;> first | exact ⟨rfl, rfl⟩ | cases plain

theorem successors_of_plain {instr : Instr} (plain : isPlain instr = true) (next : Nat) :
    instr.successors next = [next] := (isPlain_cases plain next).1

/-- The table up to the last branch or `s_endpgm`. -/
def withoutPadding (table : Table) : Table :=
  (table.reverse.dropWhile fun entry => entry.all fun (instr, _) => isPlain instr).reverse

theorem withoutPadding_prefix (table : Table) : ∃ padding, table = withoutPadding table ++ padding := by
  unfold withoutPadding
  generalize (fun entry : Option (Instr × Nat) => entry.all fun (instr, _) => isPlain instr) = plain
  refine ⟨(table.reverse.takeWhile plain).reverse, ?_⟩
  rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]

def isInstruction (table : Table) (pc : Nat) : Bool := (Decode.program table pc).isSome

/-- Check where the instructions in the tail `rest` of `code` continue. -/
def checkTargets (code : Table) : (rest : Table) → Result Unit
  | [] => .ok ()
  | none :: rest => checkTargets code rest
  | some (instr, size) :: rest =>
    if isPlain instr then
      if (rest.drop (size - 1)).head?.join.isSome then checkTargets code rest
      else .error s!"word {code.length - (rest.length + 1)}: does not continue at an instruction"
    else
      let pc := code.length - (rest.length + 1)
      if (branchTarget? instr (pc + size)).any (· < 0) then
        .error s!"word {pc}: branches in front of the code"
      else match (instr.successors (pc + size)).find? (!isInstruction code ·) with
      | some target => .error s!"word {pc}: continues at word {target}, which is not an instruction"
      | none => checkTargets code rest

end AMDGPU.Frontend
