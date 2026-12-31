import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.TranslateSpec

/-!
Expected structure of the captured kernels, and statements and code that must be rejected. The general
statements are in `TranslateSpec`. No proofs are imported.
-/

namespace AMDGPU.Frontend

/-! ### The captured kernels -/

/-- The structured program of a file's kernel, from an entry point on. -/
def File.structured (file : File) (entry : Nat) : Result (Table × Stmt) := do
  let table ← (← file.onlyKernel).checkedCode
  return (table, ← translate table entry)

/-- The loop heads of the structured program from each entry point. -/
def loopHeads (file : File) : Result (List (Nat × List Nat)) := do
  let k ← file.onlyKernel
  let table ← k.checkedCode
  k.entryPoints.mapM fun entry => return (entry, (← translate table entry).heads)

/-- Both firmware entry points of every captured kernel have a structured program. The heads are the
targets of the backward branches in the recorded disassembly. -/
def CapturedStructuresExpected : Prop :=
  loopHeads Captures.attnFwd950 = .ok [(0, []), (64, [])] ∧
  loopHeads Captures.bwdPreprocess950 = .ok [(0, []), (64, [])] ∧
  loopHeads Captures.bwdNoncausal950 = .ok [(0, [780, 2632]), (64, [780, 2632])] ∧
  loopHeads Captures.attnFwd942 = .ok [(0, [581]), (64, [581])] ∧
  loopHeads Captures.bwdPreprocess942 = .ok [(0, []), (64, [])] ∧
  loopHeads Captures.bwdNoncausal942 = .ok [(0, [893, 3830]), (64, [893, 3830])]

/-! ### Wrong edits -/

/-- The statements that differ from `s` in one place: the sides of a conditional exchanged, a block
left one level further out, straight code one word shorter, or a loop that is not repeated. -/
def Stmt.edits : Stmt → List Stmt
  | .skip | .jump _ | .exit _ => []
  | .code start stop => [.code start (stop - 1)]
  | .seq first second => first.edits.map (.seq · second) ++ second.edits.map (.seq first ·)
  | .ite pc taken otherwise => .ite pc otherwise taken ::
      (taken.edits.map (.ite pc · otherwise) ++ otherwise.edits.map (.ite pc taken ·))
  | .block body => body.edits.map .block
  | .loop head body => .block body :: body.edits.map (.loop head ·)
  | .leave depth => [.leave (depth + 1)]

/-- No such statement matches the captured code, and there is at least one of them. -/
def WrongStatementsExpected : Prop :=
  ∀ file ∈ [Captures.attnFwd950, Captures.bwdPreprocess950, Captures.bwdNoncausal950,
      Captures.attnFwd942, Captures.bwdPreprocess942, Captures.bwdNoncausal942],
    ((file.structured 0).map fun (table, s) =>
      !s.edits.isEmpty && s.edits.all fun edited => !decide (edited.Matches table 0)) = .ok true

/-- One changed branch in the file that enters a loop beside its head is rejected at a branch. The code
starts at byte 0xd00. The branch at word 102 or 104 gets another offset. -/
def WrongStructuresExpected : Prop :=
  errorOf ((Captures.bwdNoncausal950.patch (0xd00 + 4 * 102) 2 3370).structured 64) =
    some "word 3473: branch into a loop at word 2632" ∧
  errorOf ((Captures.bwdNoncausal950.patch (0xd00 + 4 * 104) 2 1811).structured 64) =
    some "word 780: branch into a loop at word 1916" ∧
  errorOf ((Captures.bwdNoncausal942.patch (0xd00 + 4 * 102) 2 4646).structured 64) =
    some "word 4749: branch into a loop at word 3830" ∧
  errorOf ((Captures.bwdNoncausal942.patch (0xd00 + 4 * 104) 2 2560).structured 64) =
    some "word 893: branch into a loop at word 2665"

end AMDGPU.Frontend
