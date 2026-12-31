import AMDGPU.Symbolic.MetaTheory.TermEval
import AMDGPU.Symbolic.Rounding
import AMDGPU.Symbolic.ValueEval

/-!
How the exact reading of a term relates to its bits. Each floating point operation rounds its exact
result once. Where nothing rounds, the exact value is the value of the bits.
-/

namespace AMDGPU.Symbolic

theorem signed_abs (x : ℚ) : F32.signed (decide (x < 0)) |x| = x := by
  unfold F32.signed
  by_cases negative : x < 0
  · simp [negative, abs_of_neg negative]
  · simp [negative, abs_of_nonneg (not_lt.mp negative)]

theorem addValue_eq (a b : Value) : F32.addValue a b = F32.ofValue (exactAdd a b) := by
  cases a <;> cases b <;> simp only [F32.addValue, exactAdd, F32.ofValue]
  · split <;> rfl
  · rename_i a x b y
    by_cases zero : F32.signed a x + F32.signed b y = 0
    · rw [zero, ite_eq_left rfl]
      have : F32.signed (a && b) 0 = 0 := by unfold F32.signed; split <;> simp
      simp only [this]
    · rw [ite_eq_right zero]
      dsimp only
      rw [signed_abs]
      unfold F32.ofExact
      rw [ite_eq_right zero, ite_eq_right zero]

/-- Addition rounds the exact sum. -/
theorem add_rounds (a b : Word) :
    F32.add a b = F32.ofValue (exactAdd (F32.decode a) (F32.decode b)) := addValue_eq _ _

/-- Multiplication rounds the exact product. -/
theorem mul_rounds (a b : Word) :
    F32.mul a b = F32.ofValue (F32.exactMul (F32.decode a) (F32.decode b)) := rfl

/-- A fused multiply-add rounds the exact result once. -/
theorem fma_rounds (a b c : Word) : F32.fma a b c =
    F32.ofValue (exactAdd (F32.exactMul (F32.decode a) (F32.decode b)) (F32.decode c)) :=
  addValue_eq _ _

/-- An operand whose exact value is the value of its bits. -/
def Reading.Agrees (reading : Reading) : Prop :=
  ∀ lane, reading.exact lane = F32.decode (reading.bits lane)

/-- An operation that does not round keeps the agreement of both readings. -/
theorem Op.exact_of_not_rounds {env : Env} {op : Op} (exact : op.rounds = false)
    {args : List Reading} (agree : ∀ arg ∈ args, arg.Agrees) (lane : Fin 64) :
    op.exact env args lane = F32.decode (op.eval env (args.map Reading.bits) lane) := by
  unfold Op.exact
  split
  · cases exact
  · cases exact
  · cases exact
  · rename_i c a b
    simp only [Op.eval, LaneOp.eval, List.map_cons, List.map_nil]
    split
    · exact agree b (by simp) lane
    · exact agree a (by simp) lane
  · rename_i select low high a
    simp only [Op.eval, List.map_cons, List.map_nil]
    split
    · exact agree a (by simp) _
    · rfl
  · rename_i select a; exact agree a (by simp) _
  · rename_i low high a; exact agree a (by simp) _
  · rename_i k a; exact agree a (by simp) _
  · rfl

namespace Graph

theorem exact_of_get (env : Env) {G : Graph} (wf : G.Wf) {id : Id} {node : Node}
    (h : G.get id = some node) : G.exact env id =
      node.op.exact env (node.args.map fun arg => ⟨G.value env arg, G.exact env arg⟩) := by
  rw [Graph.exact, h]
  dsimp only
  congr 1
  exact List.map_congr_left fun arg member => by simp [wf id node h arg member]

/-- The tree of a node has the exact value of the node. -/
theorem exact_term (env : Env) {G : Graph} (wf : G.Wf) : ∀ depth id,
    (G.term depth id).exact env (G.value env) (G.exact env) = G.exact env id := by
  intro depth
  induction depth with
  | zero => intro id; rfl
  | succ depth ih =>
    intro id
    unfold Graph.term
    split
    all_goals first
      | rfl
      | (rename_i found; rw [exact_of_get env wf found]
         simp only [Term.exact, ih, eval_term env wf, List.map])

/-- The exact value of a node, given its tree. -/
theorem exact_eq (env : Env) {G : Graph} (wf : G.Wf) {depth : Nat} {id : Id} {term : Term}
    (h : G.term depth id = term) :
    G.exact env id = term.exact env (G.value env) (G.exact env) := by
  rw [← h, exact_term env wf]

theorem exactNodes_get (G : Graph) : ∀ count id, id < count →
    (G.exactNodes count).get (count - 1 - id) = some (G.noRounding id) := by
  intro count
  induction count with
  | zero => intro id lt; omega
  | succ count ih =>
    intro id lt
    by_cases last : id = count
    · subst last
      unfold noRounding
      have zero : id + 1 - 1 - id = 0 := by omega
      rw [zero, Graph.exactNodes, Stack.get_push_zero]
      rfl
    · have next : count + 1 - 1 - id = count - 1 - id + 1 := by omega
      rw [next, Graph.exactNodes, Stack.get_push_succ]
      exact ih id (by omega)

theorem noRounding_eq {G : Graph} (wf : G.Wf) {id : Id} {node : Node} (h : G.get id = some node) :
    G.noRounding id = (!node.op.rounds && node.args.all G.noRounding) := by
  unfold noRounding
  rw [Graph.exactNodes, Stack.get_push_zero, h, Option.getD_some]
  dsimp only
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun arg member => ?_
  rw [G.exactNodes_get id arg (wf id node h arg member)]
  rfl

/-- Where nothing rounds, the exact value of a node is the value of its bits, in every environment
and lane. -/
theorem exact_of_noRounding (env : Env) {G : Graph} (wf : G.Wf) {id : Id}
    (h : G.noRounding id = true) (lane : Fin 64) :
    G.exact env id lane = F32.decode (G.value env id lane) := by
  induction id using Nat.strongRecOn generalizing lane with
  | ind id ih =>
    cases found : G.get id with
    | none => rw [Graph.exact, Graph.value, found]
    | some node =>
      rw [noRounding_eq wf found, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
      rw [exact_of_get env wf found, value_of_get env wf found]
      rw [Op.exact_of_not_rounds h.1 (by
        intro arg member lane
        obtain ⟨a, used, rfl⟩ := List.mem_map.mp member
        exact ih a (wf id node found a used) (h.2 a used) lane), List.map_map]
      rfl

end Graph

end AMDGPU.Symbolic
