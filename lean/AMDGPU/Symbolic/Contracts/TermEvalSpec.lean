import AMDGPU.Symbolic.Meaning.Terms
import AMDGPU.Symbolic.ReadDivision

/-!
Expected behaviour of evaluation. Taking a term out of a graph, building one with rewrite rules,
replacing symbols and reading compiled divisions all keep every bit in every environment and lane.
-/

namespace AMDGPU.Symbolic.Contracts

/-- A tree taken from a graph, to any depth, has the value of its node. -/
def TreeValueExpected : Prop := ∀ (env : Env) (G : Graph), G.Wf → ∀ depth id,
  (G.term depth id).eval env (G.value env) = G.value env id

/-- Building an operation with sound rules gives a node with the value of the operation, and keeps the
values of all earlier nodes. -/
def BuildExpected : Prop := ∀ rules : Op → List Rule, (∀ op, ∀ rule ∈ rules op, rule.Sound) →
  ∀ (fuel : Nat) (env : Env) (G : Graph) (op : Op) (args : List Id), G.Wf → (∀ arg ∈ args, arg < G.size) →
    let result := G.build rules fuel op args
    result.1.Wf ∧ result.2 < result.1.size ∧
      result.1.value env result.2 = op.eval env (args.map (G.value env)) ∧
      ∀ id < G.size, result.1.value env id = G.value env id

/-- Replacing symbols by terms is evaluation in the environment that has the values of these terms. -/
def SubstitutionExpected : Prop := ∀ (env env' : Env) (value : Id → LaneWord)
    (replace : Op → Option Term),
  (∀ op, ((replace op).getD (.app0 op)).eval env value = op.eval env' []) →
    env'.global = env.global → env'.final = env.final → env'.lds = env.lds → env'.start = env.start →
      ∀ term : Term, (term.subst replace).eval env value = term.eval env' value

/-- The compiled signed division by `2 ^ k` is the truncated quotient and remainder, for every
dividend. -/
def CompiledDivisionExpected : Prop := ∀ (x : Word) (k : Nat), k < 31 →
  let biased := x + x.sshiftRight 31 >>> (32 - k)
  biased.sshiftRight k = BitVec.ofInt 32 (x.toInt.tdiv (2 ^ k)) ∧
  x - (biased &&& BitVec.ofNat 32 (2 ^ 32 - 2 ^ k)) = BitVec.ofInt 32 (x.toInt.tmod (2 ^ k))

/-- Reading the compiled divisions of a term keeps its bits. -/
def ReadDivisionExpected : Prop := ∀ (env : Env) (refs : Id → LaneWord) (term : Term),
  term.readDivision.eval env refs = term.eval env refs

end AMDGPU.Symbolic.Contracts
