import AMDGPU.Symbolic.Simplify.Engine

/-!
What the nodes of a graph stand for, and why adding and rewriting nodes keeps it. `build_spec` says
that a node built by sound rules has the value of the operation it was built for, in every
environment and lane.
-/

namespace AMDGPU.Symbolic

namespace Graph

/-- Operands come before the nodes that use them. -/
def Wf (G : Graph) : Prop := ∀ id node, G.get id = some node → ∀ arg ∈ node.args, arg < id

/-- `G'` has the nodes of `G` and possibly more. -/
structure Le (G G' : Graph) : Prop where
  size : G.size ≤ G'.size
  get : ∀ id < G.size, G'.get id = G.get id

theorem Le.refl (G : Graph) : G.Le G := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Le.trans {G G' G'' : Graph} (h : G.Le G') (h' : G'.Le G'') : G.Le G'' :=
  ⟨h.size.trans h'.size, fun id lt => (h'.get id (lt_of_lt_of_le lt h.size)).trans (h.get id lt)⟩

theorem wf_empty : empty.Wf := by intro id node h; simp [get, empty, force_eq, blt_eq_false.mpr] at h

theorem lt_size_of_get {G : Graph} {id : Id} {node : Node} (h : G.get id = some node) :
    id < G.size := by
  unfold get at h
  rw [force_eq] at h
  cases lt : id.blt G.size
  · simp [lt] at h
  · exact blt_iff.mp lt

theorem push_eq (G : Graph) (op : Op) (args : List Id) :
    G.push op args = (⟨G.size + 1, G.nodes.push G.size ⟨op, args⟩⟩, G.size) := force_eq _ _

theorem get_eq (G : Graph) (id : Id) :
    G.get id = bif id.blt G.size then G.nodes.get id else none := force_eq _ _

theorem get_push (G : Graph) (op : Op) (args : List Id) (id : Nat) :
    (G.push op args).1.get id = if id = G.size then some ⟨op, args⟩ else G.get id := by
  rw [push_eq, get_eq, get_eq]
  by_cases le : id ≤ G.size
  · have h1 : id.blt (G.size + 1) = true := blt_iff.mpr (by omega)
    simp only [h1, Bool.cond_true, Log.get_push _ _ _ _ le]
    by_cases last : id = G.size
    · simp [last]
    · have h2 : id.blt G.size = true := blt_iff.mpr (by omega)
      simp [last, h2]
  · have h1 : id.blt (G.size + 1) = false := blt_eq_false.mpr (by omega)
    have h2 : id.blt G.size = false := blt_eq_false.mpr (by omega)
    simp [h1, h2, show id ≠ G.size by omega]

theorem le_push (G : Graph) (op : Op) (args : List Id) : G.Le (G.push op args).1 where
  size := by rw [push_eq]; exact Nat.le_succ _
  get id lt := by rw [get_push, ite_eq_right (Nat.ne_of_lt lt)]

theorem Wf.push {G : Graph} (wf : G.Wf) (op : Op) {args : List Id}
    (bound : ∀ arg ∈ args, arg < G.size) : (G.push op args).1.Wf := by
  intro id node found
  rw [get_push] at found
  split at found
  · rename_i last
    cases found
    exact last ▸ bound
  · exact wf id node found

variable (env : Env)

theorem value_of_get {G : Graph} (wf : G.Wf) {id : Id} {node : Node} (h : G.get id = some node) :
    G.value env id = node.op.eval env (node.args.map (G.value env)) := by
  rw [value, h]
  dsimp only
  congr 1
  exact List.map_congr_left fun arg member => by simp [wf id node h arg member]

theorem Le.value {G G' : Graph} (h : G.Le G') (id : Id) (lt : id < G.size) :
    G'.value env id = G.value env id := by
  induction id using Nat.strongRecOn with
  | ind id ih =>
    rw [Graph.value, Graph.value, h.get id lt]
    split
    · rfl
    · congr 1
      refine List.map_congr_left fun arg _ => ?_
      split
      · rename_i less; exact ih arg less (less.trans lt)
      · rfl

/-- A valuation of the nodes that follows their operations. -/
def Consistent (G : Graph) (value : Id → LaneWord) : Prop :=
  ∀ id node, G.get id = some node → value id = node.op.eval env (node.args.map value)

theorem Wf.consistent {G : Graph} (wf : G.Wf) : G.Consistent env (G.value env) :=
  fun _ _ h => value_of_get env wf h

theorem Consistent.const {env : Env} {G : Graph} {value : Id → LaneWord}
    (h : G.Consistent env value) {id : Id} {c : Nat} (found : G.const? id = some c) :
    value id = fun _ => BitVec.ofNat 32 c := by
  unfold const? at found
  split at found
  · rename_i eq; cases found; exact h _ _ eq
  · cases found

/-- A node and the operation it stands for, after `G` was extended. -/
structure Added (G : Graph) (result : Graph × Id) (expected : LaneWord) : Prop where
  wf : result.1.Wf
  le : G.Le result.1
  bound : result.2 < result.1.size
  value : result.1.value env result.2 = expected

theorem push_added {G : Graph} (wf : G.Wf) (op : Op) {args : List Id}
    (bound : ∀ arg ∈ args, arg < G.size) :
    G.Added env (G.push op args) (op.eval env (args.map (G.value env))) where
  wf := wf.push op bound
  le := G.le_push op args
  bound := by rw [push_eq]; exact Nat.lt_succ_self _
  value := by
    have found : (G.push op args).1.get (G.push op args).2 = some ⟨op, args⟩ := by
      rw [get_push, push_eq]; exact ite_eq_left rfl
    rw [value_of_get env (wf.push op bound) found]
    congr 1
    exact List.map_congr_left fun arg member => (G.le_push op args).value env arg (bound arg member)

end Graph

/-- A rule keeps the value of the operation in every environment and lane, for every valuation that
follows the graph. -/
def Rule.Sound (rule : Rule) : Prop :=
  ∀ (env : Env) (G : Graph) (value : Id → LaneWord) (op : Op) (args : List Id) (result : Term),
    G.Consistent env value → rule G op args = some result →
      result.eval env value = op.eval env (args.map value)

theorem firstMatch_sound {rules : List Rule} (sound : ∀ rule ∈ rules, rule.Sound) :
    Rule.Sound fun G op args => firstMatch G op args rules := by
  induction rules with
  | nil => intro _ _ _ _ _ _ _ h; cases h
  | cons rule rest ih =>
    intro env G value op args result consistent found
    simp only [firstMatch] at found
    split at found
    · rename_i matched
      cases found
      exact sound rule (List.mem_cons_self ..) env G value op args _ consistent matched
    · exact ih (fun rule member => sound rule (List.mem_cons_of_mem _ member))
        env G value op args result consistent found

/-- `add` adds a node with the value of the operation. -/
def AddSpec (env : Env) (add : Graph → Op → List Id → Graph × Id) : Prop :=
  ∀ (G : Graph) (op : Op) (args : List Id), G.Wf → (∀ arg ∈ args, arg < G.size) →
    G.Added env (add G op args) (op.eval env (args.map (G.value env)))

theorem Term.eval_congr (env : Env) {value value' : Id → LaneWord} {size : Nat} :
    ∀ (term : Term), term.within size = true → (∀ id < size, value id = value' id) →
      term.eval env value = term.eval env value'
  | .ref id, h, same => same id (blt_iff.mp h)
  | .app0 _, _, _ => rfl
  | .app1 _ a, h, same => by simp only [Term.eval, eval_congr env a h same]
  | .app2 _ a b, h, same => by
    simp only [Term.within, Bool.and_eq_true] at h
    simp only [Term.eval, eval_congr env a h.1 same, eval_congr env b h.2 same]
  | .app3 _ a b c, h, same => by
    simp only [Term.within, Bool.and_eq_true] at h
    simp only [Term.eval, eval_congr env a h.1.1 same, eval_congr env b h.1.2 same,
      eval_congr env c h.2 same]
  | .app4 _ a b c d, h, same => by
    simp only [Term.within, Bool.and_eq_true] at h
    simp only [Term.eval, eval_congr env a h.1.1.1 same, eval_congr env b h.1.1.2 same,
      eval_congr env c h.1.2 same, eval_congr env d h.2 same]

theorem Term.within_mono {size size' : Nat} (le : size ≤ size') :
    ∀ (term : Term), term.within size = true → term.within size' = true
  | .ref id, h => blt_iff.mpr ((blt_iff.mp h).trans_le le)
  | .app0 _, _ => rfl
  | .app1 _ a, h => within_mono le a h
  | .app2 _ a b, h => by
    simp only [Term.within, Bool.and_eq_true] at h ⊢
    exact ⟨within_mono le a h.1, within_mono le b h.2⟩
  | .app3 _ a b c, h => by
    simp only [Term.within, Bool.and_eq_true] at h ⊢
    exact ⟨⟨within_mono le a h.1.1, within_mono le b h.1.2⟩, within_mono le c h.2⟩
  | .app4 _ a b c d, h => by
    simp only [Term.within, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨within_mono le a h.1.1.1, within_mono le b h.1.1.2⟩, within_mono le c h.1.2⟩,
      within_mono le d h.2⟩

open Graph in
/-- A term added to an extension `G` of the graph `base` in which its value is stated. -/
theorem Term.addWith_spec {env : Env} {add : Graph → Op → List Id → Graph × Id}
    (spec : AddSpec env add) {base : Graph} : ∀ (term : Term) {G : Graph}, G.Wf → base.Le G →
      term.within base.size = true →
      G.Added env (term.addWith add G) (term.eval env (base.value env)) := by
  have lift : ∀ (term : Term) {G : Graph}, base.Le G → term.within base.size = true →
      term.eval env (G.value env) = term.eval env (base.value env) := fun term G le h =>
    term.eval_congr env h fun id lt => le.value env id lt
  intro term
  induction term with
  | ref id =>
    intro G wf le h
    have lt : id < base.size := blt_iff.mp h
    exact ⟨wf, .refl _, lt_of_lt_of_le lt le.size, le.value env id lt⟩
  | app0 op => intro G wf _ _; exact spec G op [] wf (by simp)
  | app1 op a iha =>
    intro G wf le h
    have ha := iha wf le h
    simp only [Term.addWith]
    have r := spec _ op [(a.addWith add G).2] ha.wf (by simpa using ha.bound)
    exact ⟨r.wf, ha.le.trans r.le, r.bound, by simpa [Term.eval, ha.value] using r.value⟩
  | app2 op a b iha ihb =>
    intro G wf le h
    simp only [Term.within, Bool.and_eq_true] at h
    have ha := iha wf le h.1
    have hb := ihb ha.wf (le.trans ha.le) h.2
    simp only [Term.addWith]
    have ba := lt_of_lt_of_le ha.bound hb.le.size
    have r := spec _ op [(a.addWith add G).2, (b.addWith add _).2] hb.wf
      (by simpa using ⟨ba, hb.bound⟩)
    refine ⟨r.wf, (ha.le.trans hb.le).trans r.le, r.bound, r.value.trans ?_⟩
    simp only [List.map, Term.eval, hb.value, hb.le.value env _ ha.bound, ha.value]
  | app3 op a b c iha ihb ihc =>
    intro G wf le h
    simp only [Term.within, Bool.and_eq_true] at h
    have ha := iha wf le h.1.1
    have hb := ihb ha.wf (le.trans ha.le) h.1.2
    have hc := ihc hb.wf ((le.trans ha.le).trans hb.le) h.2
    simp only [Term.addWith]
    have la := ha.le.trans hb.le
    have r := spec _ op [(a.addWith add G).2, (b.addWith add _).2, (c.addWith add _).2] hc.wf
      (by simpa using ⟨lt_of_lt_of_le ha.bound (hb.le.trans hc.le).size,
        lt_of_lt_of_le hb.bound hc.le.size, hc.bound⟩)
    refine ⟨r.wf, (la.trans hc.le).trans r.le, r.bound, r.value.trans ?_⟩
    simp only [List.map, Term.eval, hc.value, hc.le.value env _ hb.bound, hb.value,
      (hb.le.trans hc.le).value env _ ha.bound, ha.value]
  | app4 op a b c d iha ihb ihc ihd =>
    intro G wf le h
    simp only [Term.within, Bool.and_eq_true] at h
    have ha := iha wf le h.1.1.1
    have hb := ihb ha.wf (le.trans ha.le) h.1.1.2
    have hc := ihc hb.wf ((le.trans ha.le).trans hb.le) h.1.2
    have hd := ihd hc.wf (((le.trans ha.le).trans hb.le).trans hc.le) h.2
    simp only [Term.addWith]
    have la := (ha.le.trans hb.le).trans hc.le
    have r := spec _ op [(a.addWith add G).2, (b.addWith add _).2, (c.addWith add _).2,
        (d.addWith add _).2] hd.wf
      (by simpa using ⟨lt_of_lt_of_le ha.bound ((hb.le.trans hc.le).trans hd.le).size,
        lt_of_lt_of_le hb.bound (hc.le.trans hd.le).size, lt_of_lt_of_le hc.bound hd.le.size,
        hd.bound⟩)
    refine ⟨r.wf, (la.trans hd.le).trans r.le, r.bound, r.value.trans ?_⟩
    simp only [List.map, Term.eval, hd.value, hd.le.value env _ hc.bound, hc.value,
      (hc.le.trans hd.le).value env _ hb.bound, hb.value,
      ((hb.le.trans hc.le).trans hd.le).value env _ ha.bound, ha.value]

/-- Building with sound rules gives a node with the value of the operation. -/
theorem Graph.build_spec {rules : Op → List Rule} (sound : ∀ op, ∀ rule ∈ rules op, rule.Sound)
    (env : Env) : ∀ fuel, AddSpec env (Graph.build rules fuel) := by
  intro fuel
  induction fuel with
  | zero => intro G op args wf bound; exact push_added env wf op bound
  | succ fuel ih =>
    intro G op args wf bound
    unfold Graph.build
    split
    · exact push_added env wf op bound
    · rename_i result found
      cases inside : result.within G.size
      · exact push_added env wf op bound
      · have value := firstMatch_sound (sound op) env G (G.value env) op args result
          (wf.consistent env) found
        have added := result.addWith_spec ih wf (.refl G) inside
        rw [value] at added
        exact added

/-- The tree of a node has the value of the node. -/
theorem Graph.eval_term (env : Env) {G : Graph} (wf : G.Wf) :
    ∀ depth id, (G.term depth id).eval env (G.value env) = G.value env id := by
  intro depth
  induction depth with
  | zero => intro id; rfl
  | succ depth ih =>
    intro id
    unfold Graph.term
    split
    all_goals first
      | rfl
      | (rename_i found; rw [value_of_get env wf found]; simp only [Term.eval, ih, List.map])

/-- The value of a node, given its tree. -/
theorem Graph.value_eq (env : Env) {G : Graph} (wf : G.Wf) {depth : Nat} {id : Id} {term : Term}
    (h : G.term depth id = term) : G.value env id = term.eval env (G.value env) := by
  rw [← h, eval_term env wf]

/-- Whether every node comes after its operands. -/
def Graph.check (G : Graph) : Bool :=
  (List.range G.size).all fun id =>
    match G.get id with
    | none => true
    | some node => node.args.all (·.blt id)

theorem Graph.check_sound {G : Graph} (h : G.check = true) : G.Wf := by
  intro id node found arg member
  have := List.all_eq_true.mp h id (List.mem_range.mpr (lt_size_of_get found))
  rw [found] at this
  exact blt_iff.mp (List.all_eq_true.mp this arg member)

/-- Replace symbols by terms. -/
def Term.subst (replace : Op → Option Term) : Term → Term
  | .ref id => .ref id
  | .app0 op => (replace op).getD (.app0 op)
  | .app1 op a => .app1 op (a.subst replace)
  | .app2 op a b => .app2 op (a.subst replace) (b.subst replace)
  | .app3 op a b c => .app3 op (a.subst replace) (b.subst replace) (c.subst replace)
  | .app4 op a b c d =>
    .app4 op (a.subst replace) (b.subst replace) (c.subst replace) (d.subst replace)

/-- An environment that gives the replaced symbols the values of their replacements, and agrees on
memory, gives a term the value of the substituted one. -/
theorem Term.eval_subst {env env' : Env} {value : Id → LaneWord} {replace : Op → Option Term}
    (symbols : ∀ op, ((replace op).getD (.app0 op)).eval env value = op.eval env' [])
    (global : env'.global = env.global) (final : env'.final = env.final) (lds : env'.lds = env.lds) (start : env'.start = env.start) :
    ∀ term : Term, (term.subst replace).eval env value = term.eval env' value := by
  have same : ∀ (op : Op) (a : LaneWord) (rest : List LaneWord),
      op.eval env (a :: rest) = op.eval env' (a :: rest) := by
    intro op a rest
    unfold Op.eval
    split <;> simp_all [Env.globalAt]
  intro term
  induction term with
  | ref id => rfl
  | app0 op => exact symbols op
  | app1 op a ih => simp only [Term.subst, Term.eval, ih, same]
  | app2 op a b iha ihb => simp only [Term.subst, Term.eval, iha, ihb, same]
  | app3 op a b c iha ihb ihc => simp only [Term.subst, Term.eval, iha, ihb, ihc, same]
  | app4 op a b c d iha ihb ihc ihd => simp only [Term.subst, Term.eval, iha, ihb, ihc, ihd, same]

end AMDGPU.Symbolic
