import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Structured
import AMDGPU.Semantics.MachineRun

/-!
Expected behaviour of `translate`, the counterpart of `Frontend/Translate.lean` for PTX: the
structured program has exactly the executions of the machine code it was found in. Written from the
branch targets of the ISA (`Instr.successors`) and the meaning of structured statements, without
importing proofs.
-/

namespace AMDGPU.Frontend

open Machine (Agent)

/-- A finite execution of the machine code from word `pc`: the instructions it issues, by their word,
and the word it is at afterwards, `none` when it has ended. Both outcomes of a branch count. -/
inductive Flow (program : Program) : (pc : Nat) → List Nat → Option Nat → Prop where
  | here (pc) : Flow program pc [] (some pc)
  | exit {pc size} (fetch : program pc = some (.endpgm, size)) : Flow program pc [pc] none
  | step {pc instr size next rest stop} (fetch : program pc = some (instr, size))
      (successor : next ∈ instr.successors (pc + size)) (flow : Flow program next rest stop) :
      Flow program pc (pc :: rest) stop

/-- How an execution of a statement ends. `cut` is an execution that has not finished it. -/
inductive Outcome where
  | next
  | leave (depth : Nat)
  | ended
  | cut
  deriving DecidableEq

/-- A finite execution of a statement: the instructions it issues, and how it ends. -/
inductive Stmt.Run (program : Program) : Stmt → List Nat → Outcome → Prop where
  | cut (s) : Run program s [] .cut
  | skip : Run program .skip [] .next
  | code_done (pc) : Run program (.code pc pc) [] .next
  | code_step {pc stop instr size rest outcome} (before : pc ≠ stop)
      (fetch : program pc = some (instr, size))
      (run : Run program (.code (pc + size) stop) rest outcome) :
      Run program (.code pc stop) (pc :: rest) outcome
  | jump (pc) : Run program (.jump pc) [pc] .next
  | seq_next {first second before after outcome} (run : Run program first before .next)
      (later : Run program second after outcome) :
      Run program (.seq first second) (before ++ after) outcome
  | seq_stop {first second before outcome} (run : Run program first before outcome)
      (stops : outcome ≠ .next) : Run program (.seq first second) before outcome
  | taken {pc taken otherwise rest outcome} (run : Run program taken rest outcome) :
      Run program (.ite pc taken otherwise) (pc :: rest) outcome
  | otherwise {pc taken otherwise rest outcome} (run : Run program otherwise rest outcome) :
      Run program (.ite pc taken otherwise) (pc :: rest) outcome
  | block_next {body list outcome} (run : Run program body list outcome)
      (finishes : outcome = .next ∨ outcome = .leave 0) : Run program (.block body) list .next
  | block_leave {body list depth} (run : Run program body list (.leave (depth + 1))) :
      Run program (.block body) list (.leave depth)
  | block_stop {body list outcome} (run : Run program body list outcome)
      (stops : outcome = .ended ∨ outcome = .cut) : Run program (.block body) list outcome
  | loop_again {head body before after outcome middle} (run : Run program body before middle)
      (again : middle = .next ∨ middle = .leave 0)
      (later : Run program (.loop head body) after outcome) :
      Run program (.loop head body) (before ++ after) outcome
  | loop_leave {head body list depth} (run : Run program body list (.leave (depth + 1))) :
      Run program (.loop head body) list (.leave depth)
  | loop_stop {head body list outcome} (run : Run program body list outcome)
      (stops : outcome = .ended ∨ outcome = .cut) : Run program (.loop head body) list outcome
  | leave (depth) : Run program (.leave depth) [] (.leave depth)
  | exit (pc) : Run program (.exit pc) [pc] .ended

/-- The structured program and the machine code have the same executions, finished or not. -/
def TranslateExpected : Prop :=
  ∀ (table : Table) (entry : Nat) (s : Stmt), translate table entry = .ok s →
    let program := Decode.program table
    (∀ list, s.Run program list .ended ↔ Flow program entry list none) ∧
    (∀ list, (∃ outcome, s.Run program list outcome) ↔ ∃ stop, Flow program entry list stop)

/-- The words wave `i` of workgroup `g` has issued instructions from, along an execution. -/
inductive Visited {Group : Type} [DecidableEq Group] {waves : Nat} (program : Program)
    (start : Machine Group waves) (g : Group) (i : Fin waves) :
    List Nat → Machine Group waves → Prop where
  | start : Visited program start g i [] start
  | issue {list m m'} (before : Visited program start g i list m)
      (acts : (Agent.issue g i).Acts program m m') :
      Visited program start g i (list ++ [(m.wave g i).pc]) m'
  | other {list m m' agent} (before : Visited program start g i list m)
      (acts : Agent.Acts program m m' agent) (different : agent ≠ .issue g i) :
      Visited program start g i list m'

/-- Whatever the schedule and the data, each wave follows an execution of the structured program. -/
def WaveExpected : Prop :=
  ∀ (table : Table) (entry : Nat) (s : Stmt), translate table entry = .ok s →
    ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (start m : Machine Group waves) (g : Group)
      (i : Fin waves) (list : List Nat), (start.wave g i).pc = entry →
      (start.wave g i).status = .running → Visited (Decode.program table) start g i list m →
      ∃ outcome, s.Run (Decode.program table) list outcome ∧
        ((m.wave g i).status = .done → outcome = .ended)

/-- Every reachable machine has such a history for every wave. -/
def VisitedExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program)
    (start m : Machine Group waves), Machine.Reachable program start m →
    ∀ g i, ∃ list, Visited program start g i list m

/-- A statement that matches a program is entered at loop heads only where a loop says so, and every
iteration of a loop executes an instruction. -/
def StructureExpected : Prop :=
  ∀ (table : Table) (entry : Nat) (s : Stmt), translate table entry = .ok s →
    s.Matches table entry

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
def WrongBranchesExpected : Prop :=
  errorOf ((Captures.bwdNoncausal950.patch (0xd00 + 4 * 102) 2 3370).structured 64) =
    some "word 3473: branch into a loop at word 2632" ∧
  errorOf ((Captures.bwdNoncausal950.patch (0xd00 + 4 * 104) 2 1811).structured 64) =
    some "word 780: branch into a loop at word 1916" ∧
  errorOf ((Captures.bwdNoncausal942.patch (0xd00 + 4 * 102) 2 4646).structured 64) =
    some "word 4749: branch into a loop at word 3830" ∧
  errorOf ((Captures.bwdNoncausal942.patch (0xd00 + 4 * 104) 2 2560).structured 64) =
    some "word 893: branch into a loop at word 2665"

end AMDGPU.Frontend
