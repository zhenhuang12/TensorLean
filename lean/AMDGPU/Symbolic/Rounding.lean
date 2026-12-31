import AMDGPU.Symbolic.SymTerm

/-!
Terms without a rounding. An operation rounds if its result can differ from the exact result on the
values of its operands. `Graph.noRounding` looks at every node once, so its cost does not depend on
how often subterms are shared.
-/

namespace AMDGPU.Symbolic

set_option match.ignoreUnusedAlts true

/-- Whether an operation can round. An instruction operation that is not listed counts as rounding, so
a new one is treated as inexact until it is added here. -/
def LaneOp.rounds : LaneOp → Bool
  | .fadd | .fmul | .ffma => true
  | .bin _ | .reverse | .eq | .slt | .nonzero | .select | .wide .. | .carry _ => false
  | .vop1 .mov | .vop1 .bfrev => false
  | .vop2 .and | .vop2 .or | .vop2 .lshlrev | .vop2 .lshrrev | .vop2 .addU32 | .vop2 .mulLoU32 => false
  | .vop3 .addLshl | .vop3 .add3 => false
  | .sop2 .addI32 | .sop2 .mulI32 | .sop2 .andB32 | .sop2 .lshlB32 | .sop2 .lshrB32 => false
  | .vop1 _ | .vop2 _ | .vop3 _ | .sop2 _ => true

def Op.rounds : Op → Bool
  | .lanes op => op.rounds
  | _ => false

namespace Graph

/-- For each of the first `count` nodes, the last one first, whether nothing below it rounds. -/
def exactNodes (G : Graph) : (count : Nat) → Stack Bool
  | 0 => .empty
  | count + 1 =>
    let earlier := G.exactNodes count
    earlier.push <| match G.get count with
      | some node => !node.op.rounds &&
          node.args.all fun arg => (earlier.get (count - 1 - arg)).getD false
      | none => false

/-- No operation below the node rounds. -/
def noRounding (G : Graph) (id : Id) : Bool := ((G.exactNodes (id + 1)).get 0).getD false

end Graph

end AMDGPU.Symbolic
