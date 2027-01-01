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
  | .fadd _ | .fmul _ | .ffma _ => true
  | .bin _ | .reverse | .eq | .slt | .nonzero | .select | .wide .. | .carry _ => false
  | .madSigned _ | .addCarry .. | .firstOne | .narrow _ => false
  | .divide _ | .neg _ | .mad _ | .vcmp _ | .scmp _ | .divScaled _ | .flushScaled _ => false
  | .vop2 (.cvtPkF16F32 _) | .sdwa (.cvtPkF16F32 _) .. => true
  | .vop2 (.cvtPkBf16 _) | .vop2 (.cvtPkBf16Flush _) | .vop2 (.cvtPkBf16Clamp _) => true
  | .sdwa (.cvtPkBf16 _) .. | .sdwa (.cvtPkBf16Flush _) .. | .sdwa (.cvtPkBf16Clamp _) .. | .packFp8 .. => true
  | .sdwa .. => false
  | .vop1 _ | .vop2 _ | .vop3 _ | .sop2 _ => false
  | .fop2 _ .max | .fop2 _ .min | .fop3 _ .max3 | .fop1 _ .cvtF32F16 | .fop1 _ .cvtF32Bf16 => false
  | .fop1 _ .floor | .fop1 _ .ceil | .fop1 _ .trunc | .fop1 _ .rndne => false
  | .fop1 .. | .fop2 .. | .fop3 .. | .clamp | .approx .. | .divScale _ | .divFmas _ | .divFixup _ | .math .. => true
  | .flushed .. | .flushScale _ | .flushFmas _ => true

def Op.rounds : Op → Bool
  | .lanes op => op.rounds
  | .mfma .. | .matrix .. => true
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
