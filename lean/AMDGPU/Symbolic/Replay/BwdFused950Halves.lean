import AMDGPU.Symbolic.Meaning.GradientNodes
import AMDGPU.Symbolic.Replay.BwdFused950Paths
import AMDGPU.Symbolic.Replay.BwdFused950Sites

/-!
The half words in registers and LDS of the fused backward kernel of gfx950. Compiled code finds the tables, and the
kernel checks them in the modules that use them.
-/

namespace AMDGPU.Symbolic.Replay.Loops950

set_option maxRecDepth 1000000

deriving instance Lean.ToExpr for LoadedWord
deriving instance Lean.ToExpr for NodeTable
deriving instance Lean.ToExpr for Tile

/-! ### Tables of nodes -/

/-- The positions of the tensors in the setting. Two more tags stand for the weights and their gradients. -/
def tagQ : Nat := 0
def tagK : Nat := 1
def tagV : Nat := 2
def tagO : Nat := 3
def tagM : Nat := 7
def tagDelta : Nat := 8
def tagP : Nat := 9
def tagS : Nat := 10

/-- The nodes whose numbers the checks use. -/
private def numbered (G : Graph) (events : List Event) : List Id :=
  let arguments := (List.range G.size).flatMap fun id => match G.get id with
    | some ⟨.readLds .., args⟩ | some ⟨.readTransposed .., args⟩ => args
    | some ⟨.lanes .select, [condition, _, _]⟩ => [condition]
    | some ⟨.lanes (.vop3 .perm), [_, _, selection]⟩ => [selection]
    | some ⟨.lanes (.vcmp .neqF32), [first, _]⟩ => [first]
    | some ⟨.lanes (.fmul _), [_, base]⟩ => [base]
    | _ => []
  let stored := events.flatMap fun
    | .access _ (.store low high (.lds offset) _ _) | .access _ (.nstore _ low high (.lds offset) _ _) => [low, high, offset]
    | _ => []
  (arguments ++ stored).eraseDups

/-- The table of a run in one wave. -/
def tableOf (heads : Heads) (names : List (Id × Nat)) (run : SymPoint × List Event) : NodeTable :=
  let G := run.1.regs.graph
  let forms := heads.forms ⟨names, setting.short⟩ G
  { numbers := (numbered G run.2).filterMap fun id => match (forms.get id).join with
      | some ⟨number, []⟩ => some (id, number)
      | _ => none
    loads := (List.range G.size).filterMap fun id => match G.get id with
      | some ⟨.readBuffer false delta, [low, high, offset, records]⟩ =>
        (G.locate forms setting.coordinates setting.tensors (.buffer low high offset records) [delta]).map fun place =>
          (id, ⟨setting.tensors.idxOf place.buffer, place.digit, place.column, delta⟩)
      | _ => none }

def perTable (heads : Fin 4 → Heads) (names : List (Id × Nat)) (run : SymPoint × List Event) :
    Except Unit (List NodeTable) :=
  .ok ((List.finRange 4).map fun wave => tableOf (heads wave) names run)

evaluate_def enterTables := perTable (fun wave => atLaunch wave) enterNames enter
evaluate_def again₁Tables := perTable head₁Table [] again₁
evaluate_def betweenTables := perTable middleTable betweenNames between
evaluate_def queriesOnlyTables := perTable (fun wave => atLaunch wave) queriesNames queriesOnly
evaluate_def again₂Tables := perTable head₂Table [] again₂

/-- The atom that numbers the block of a tensor. A loop has the block of its pass in the tensors that it walks. -/
def blocksAt (walked : List Nat) (pass tensor : Nat) : Nat := bif walked.contains tensor then pass else 17

def blocks₁ : Nat → Nat := blocksAt [tagQ, tagO, tagM, tagDelta] 240
def blocks₂ : Nat → Nat := blocksAt [tagK, tagV] 241

end AMDGPU.Symbolic.Replay.Loops950
