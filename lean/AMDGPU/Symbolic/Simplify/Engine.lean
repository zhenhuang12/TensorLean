import AMDGPU.Symbolic.SymTerm

/-!
Rewriting while a graph is built. A rule looks at an operation and its operands and may replace the
result by a term over existing nodes. `Graph.build` applies the first rule that fits to every node
it adds, so no later pass over the graph is needed.
-/

namespace AMDGPU.Symbolic

/-- A rewrite at the root. `Rule.Sound` in `MetaTheory.TermEval` is what a rule has to satisfy. -/
abbrev Rule := Graph → Op → List Id → Option Term

def firstMatch (G : Graph) (op : Op) (args : List Id) : List Rule → Option Term
  | [] => none
  | rule :: rest =>
    match rule G op args with
    | some result => some result
    | none => firstMatch G op args rest

namespace Term

def bin (op : BinOp) (a b : Term) : Term := .app2 (.lanes (.bin op)) a b

def lit (value : Nat) : Term := .app0 (.const (value % 2 ^ 32))

/-- Whether every `ref` is a node of a graph of this size. -/
def within (size : Nat) : Term → Bool
  | .ref id => id.blt size
  | .app0 _ => true
  | .app1 _ a => a.within size
  | .app2 _ a b => a.within size && b.within size
  | .app3 _ a b c => a.within size && b.within size && c.within size
  | .app4 _ a b c d => a.within size && b.within size && c.within size && d.within size

/-- Add a term to a graph, with `add` for each operation. -/
def addWith (add : Graph → Op → List Id → Graph × Id) : Term → Graph → Graph × Id
  | .ref id, G => (G, id)
  | .app0 op, G => add G op []
  | .app1 op a, G =>
    match a.addWith add G with
    | (G, a) => add G op [a]
  | .app2 op a b, G =>
    match a.addWith add G with
    | (G, a) => match b.addWith add G with
      | (G, b) => add G op [a, b]
  | .app3 op a b c, G =>
    match a.addWith add G with
    | (G, a) => match b.addWith add G with
      | (G, b) => match c.addWith add G with
        | (G, c) => add G op [a, b, c]
  | .app4 op a b c d, G =>
    match a.addWith add G with
    | (G, a) => match b.addWith add G with
      | (G, b) => match c.addWith add G with
        | (G, c) => match d.addWith add G with
          | (G, d) => add G op [a, b, c, d]

end Term

/-- Add an operation, rewritten by the first rule that fits. The result of a rule is rewritten in
turn, at most `fuel` levels deep. `rules` gives the rules to try for each operation. -/
def Graph.build (rules : Op → List Rule) : (fuel : Nat) → Graph → Op → List Id → Graph × Id
  | 0, G, op, args => G.push op args
  | fuel + 1, G, op, args =>
    match firstMatch G op args (rules op) with
    | none => G.push op args
    | some result =>
      bif result.within G.size then result.addWith (Graph.build rules fuel) G
      else G.push op args

end AMDGPU.Symbolic
