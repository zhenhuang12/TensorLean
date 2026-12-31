import AMDGPU.Symbolic.SymTerm

/-!
Terms without a rounding. An operation rounds if its result can differ from the exact result on the
values of its operands. `Graph.noRounding` looks at every node once, so its cost does not depend on
how often subterms are shared.
-/

namespace AMDGPU.Symbolic

/-- Whether an operation can round. The integer operations `vop1`, `vop2`, `vop3` and
`sop2` are exact except for the conversion to bf16. -/
def LaneOp.rounds : LaneOp → Bool
  | .fadd | .fmul | .ffma => true
  | .bin _ | .reverse | .eq | .slt | .nonzero | .select | .wide .. | .carry _ => false
  | .madSigned _ | .addCarry .. | .firstOne | .narrow _ => false
  | .neg | .mad _ | .vcmp _ | .scmp _ | .divScaled _ => false
  | .vop2 .cvtPkBf16 => true
  | .vop1 _ | .vop2 _ | .vop3 _ | .sop2 _ => false
  | .fop2 .max | .fop2 .min | .fop3 .max3 => false
  | .fop2 _ | .fop3 _ | .approx .. | .divScale _ | .divFmas _ | .divFixup _ | .math .. => true

def Op.rounds : Op → Bool
  | .lanes op => op.rounds
  | .mfma .. => true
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
