import AMDGPU.Symbolic.MetaTheory.TermEval
import AMDGPU.Symbolic.ReadExp

/-!
`Term.readMath` keeps every bit of a term. The functions it puts in place are the compiled sequences
themselves, so no accuracy is assumed.
-/

namespace AMDGPU.Symbolic

theorem mul_comm_bits (a b : Word) : F32.mul a b = F32.mul b a := by
  unfold F32.mul
  congr 1
  cases F32.decode a <;> cases F32.decode b <;>
    simp [F32.exactMul, Bool.xor_comm, mul_comm]

theorem fma_comm_bits (a b c : Word) : F32.fma a b c = F32.fma b a c := by
  unfold F32.fma
  congr 1
  cases F32.decode a <;> cases F32.decode b <;>
    simp [F32.exactMul, Bool.xor_comm, mul_comm]

namespace Term

variable {env : Env} {refs : Id → LaneWord}

theorem eval_same : ∀ {s t : Term}, s.same t = true → s.eval env refs = t.eval env refs := by
  intro s
  induction s with
  | ref a => intro t h; cases t <;> simp_all [same, Term.eval, Nat.beq_eq]
  | app0 op => intro t h; cases t <;> simp_all [same, Term.eval]
  | app1 op a iha =>
    intro t h
    cases t <;> simp only [same, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨rfl, ha⟩ := h
    simp only [Term.eval, iha ha]
  | app2 op a b iha ihb =>
    intro t h
    cases t <;> simp only [same, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.false_eq_true] at h
    obtain ⟨rfl, ⟨ha, hb⟩ | ⟨⟨commutes, ha⟩, hb⟩⟩ := h
    · simp only [Term.eval, iha ha, ihb hb]
    · simp only [Term.eval, iha ha, ihb hb]
      unfold Op.commutes at commutes
      split at commutes
      · funext lane; exact F32.add_comm _ _
      · funext lane; exact mul_comm_bits _ _
      · rfl
      · cases commutes
  | app3 op a b c iha ihb ihc =>
    intro t h
    cases t <;> simp only [same, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.false_eq_true] at h
    obtain ⟨⟨rfl, hc⟩, ⟨ha, hb⟩ | ⟨⟨commutes, ha⟩, hb⟩⟩ := h
    · simp only [Term.eval, iha ha, ihb hb, ihc hc]
    · simp only [Term.eval, iha ha, ihb hb, ihc hc]
      unfold Op.commutes at commutes
      split at commutes
      · rfl
      · rfl
      · funext lane; exact fma_comm_bits _ _ _
      · cases commutes
  | app4 op a b c d iha ihb ihc ihd =>
    intro t h
    cases t <;> simp only [same, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨⟨⟨⟨rfl, ha⟩, hb⟩, hc⟩, hd⟩ := h
    simp only [Term.eval, iha ha, ihb hb, ihc hc, ihd hd]

/-- `unmask` keeps the bits in the lanes where no condition of `known` is 0. -/
theorem eval_unmask : ∀ (term : Term) (known : List Term) (lane : Fin 64),
    (∀ c ∈ known, c.eval env refs lane ≠ 0) →
      (term.unmask known).eval env refs lane = term.eval env refs lane := by
  intro term
  have whole {t : Term} (ih : ∀ (known : List Term) (lane : Fin 64),
      (∀ c ∈ known, c.eval env refs lane ≠ 0) →
        (t.unmask known).eval env refs lane = t.eval env refs lane) :
      (t.unmask []).eval env refs = t.eval env refs :=
    funext fun lane => ih [] lane fun _ member => absurd member List.not_mem_nil
  induction term with
  | ref id => intros; rfl
  | app0 op => intros; rfl
  | app1 op a iha =>
    intro known lane holds
    unfold unmask
    split <;> rename_i eq <;> cases eq
    · simp only [Term.eval, Op.eval, List.map, iha known lane holds]
    · simp only [Term.eval, whole iha]
  | app2 op a b iha ihb =>
    intro known lane holds
    unfold unmask
    split <;> rename_i eq <;> cases eq
    · simp only [Term.eval, Op.eval, List.map, iha known lane holds, ihb known lane holds]
    · simp only [Term.eval, whole iha, whole ihb]
  | app3 op c a b ihc iha ihb =>
    intro known lane holds
    unfold unmask
    split <;> rename_i eq <;> cases eq
    · split
      · rename_i found
        obtain ⟨c', member, equal⟩ := List.any_eq_true.mp found
        simp only [Term.eval, Op.eval, LaneOp.eval, List.map, iha known lane holds]
        rw [eval_same equal, ite_eq_right (holds c' member)]
      · simp only [Term.eval, Op.eval, LaneOp.eval, List.map, ihc known lane holds,
          ihb known lane holds]
        split
        · rfl
        · rename_i nonzero
          refine iha _ lane fun c' member => ?_
          rcases List.mem_cons.mp member with rfl | member
          · exact nonzero
          · exact holds c' member
    · simp only [Term.eval, Op.eval, List.map, ihc known lane holds, iha known lane holds,
        ihb known lane holds]
    · simp only [Term.eval, whole iha, whole ihb, whole ihc]
  | app4 op a b c d iha ihb ihc ihd =>
    intro known lane holds
    unfold unmask
    split <;> rename_i eq <;> cases eq
    · simp only [Term.eval, Op.eval, List.map, iha known lane holds, ihb known lane holds,
        ihc known lane holds, ihd known lane holds]
    · simp only [Term.eval, whole iha, whole ihb, whole ihc, whole ihd]

theorem isConst_eval {value : Nat} {term : Term} (h : term.isConst value = true) :
    term.eval env refs = fun _ => BitVec.ofNat 32 value := by
  unfold isConst at h
  split at h
  · rw [← Nat.eq_of_beq_eq_true h]; rfl
  · cases h

theorem log2eMultiple_eval : ∀ {term x : Term} {found : Bool},
    term.log2eMultiple = some (x, found) → ∀ lane,
      term.eval env refs lane = F32.mul (x.eval env refs lane) log2eCode := by
  intro term
  induction term with
  | app2 op a b =>
    intro x found h lane
    unfold log2eMultiple at h
    split at h <;> first | (rename_i eq; cases eq) | cases h
    split at h
    · rename_i left
      cases h
      simp only [Term.eval, Op.eval, LaneOp.eval, List.map, isConst_eval left]
      exact mul_comm_bits _ _
    · split at h
      · rename_i right
        cases h
        simp only [Term.eval, Op.eval, LaneOp.eval, List.map, isConst_eval right]
        rfl
      · cases h
  | app3 op c a b _ iha ihb =>
    intro x found h lane
    unfold log2eMultiple at h
    split at h <;> first | (rename_i eq; cases eq) | cases h
    split at h
    · rename_i first second
      cases h
      simp only [Term.eval, Op.eval, LaneOp.eval, List.map, iha first lane, ihb second lane]
      split <;> rfl
    · cases h
  | app0 op =>
    intro x found h lane
    unfold log2eMultiple at h
    split at h <;> first | (rename_i eq; cases eq) | cases h
    split at h
    · rename_i special
      cases h
      simp only [Bool.or_eq_true] at special
      simp only [Term.eval, Op.eval]
      rcases special with (zero | negative) | positive
      · rw [Nat.eq_of_beq_eq_true zero]; decide +kernel
      · rw [Nat.eq_of_beq_eq_true negative]; decide +kernel
      · rw [Nat.eq_of_beq_eq_true positive]; decide +kernel
    · cases h
  | ref _ | app1 _ _ | app4 _ _ _ _ _ =>
    intro x found h
    cases h

theorem flag_eq_zero (value : Bool) : flag value = 0 ↔ value = false := by cases value <;> decide

theorem eval_log2Term (target : AMDGPU.Target) (x : Term) :
    (log2Term target x).eval env refs = fun lane => log2Sequence target (x.eval env refs lane) := by
  funext lane
  simp only [log2Term, Term.eval, Op.eval, LaneOp.eval, List.map, FOp2.eval, VCmp.eval, log2Sequence,
    flag_eq_zero]
  change F32.add _ (F32.negate (if F32.less (x.eval env refs lane) 0x00800000 = false then _ else _)) = _
  cases F32.less (x.eval env refs lane) 0x00800000 <;> rfl

theorem eval_quotientTerm (target : AMDGPU.Target) (x y : Term) :
    (quotientTerm target x y).eval env refs =
      fun lane => quotientSequence target (x.eval env refs lane) (y.eval env refs lane) := by
  funext lane
  simp only [quotientTerm, Term.eval, Op.eval, LaneOp.eval, List.map, quotientSequence]
  cases (F32.divScale target (x.eval env refs lane) (y.eval env refs lane)
    (x.eval env refs lane)).2 <;> rfl

theorem timesLn2_eval {factor term : Term} (h : factor.timesLn2 = some term) (lane : Fin 64) :
    term.eval env refs lane = F32.mul (factor.eval env refs lane) ln2Code := by
  unfold timesLn2 at h
  split at h
  · cases h; rfl
  · split at h
    · rename_i left
      cases h
      simp only [Term.eval, Op.eval, LaneOp.eval, List.map, isConst_eval left]
      rfl
    · split at h
      · rename_i right
        cases h
        simp only [Term.eval, Op.eval, LaneOp.eval, List.map, isConst_eval right]
        rw [fma_comm_bits]
        rfl
      · cases h
  · cases h

theorem eval_readRoot (term : Term) : (readRoot term).eval env refs = term.eval env refs := by
  unfold readRoot
  split
  · rename_i target a
    split
    · rename_i x found
      funext lane
      simp only [Term.eval, Op.eval, LaneOp.eval, List.map, log2eMultiple_eval found lane]
      rfl
    · rfl
  · split
    · rename_i target x _
      split
      · rename_i equal
        rw [eval_same equal, eval_log2Term]
        rfl
      · rfl
    · rfl
  · rename_i a b
    split
    · rename_i left
      cases found : b.timesLn2 with
      | none => rfl
      | some term =>
        funext lane
        simp only [Option.getD, timesLn2_eval found lane, Term.eval, Op.eval, LaneOp.eval, List.map,
          isConst_eval left]
        exact mul_comm_bits _ _
    · split
      · rename_i right
        cases found : a.timesLn2 with
        | none => rfl
        | some term =>
          funext lane
          simp only [Option.getD, timesLn2_eval found lane, Term.eval, Op.eval, LaneOp.eval,
            List.map, isConst_eval right]
          rfl
      · rfl
  · split
    · rename_i equal
      rw [eval_same equal, eval_quotientTerm]
      rfl
    · rfl
  · rfl

theorem eval_readNodes (term : Term) : term.readNodes.eval env refs = term.eval env refs := by
  induction term <;> simp only [readNodes, eval_readRoot, Term.eval, *]

/-- `readMath` keeps the bits of the term in every lane. -/
theorem eval_readMath (term : Term) : term.readMath.eval env refs = term.eval env refs := by
  unfold readMath
  rw [eval_readNodes]
  exact funext fun lane => eval_unmask term [] lane fun _ member => absurd member List.not_mem_nil

end Term

/-- The tree of a node with cuts has the bits of the node. -/
theorem Graph.eval_termTo (env : Env) {G : Graph} (wf : G.Wf) (cut : List Id) : ∀ depth id,
    (G.termTo cut depth id).eval env (G.value env) = G.value env id := by
  intro depth
  induction depth with
  | zero => intro id; rfl
  | succ depth ih =>
    intro id
    unfold Graph.termTo
    split
    · rfl
    · split
      all_goals first
        | rfl
        | (rename_i found; rw [value_of_get env wf found]
           simp only [Term.eval, ih, List.map])

/-- The bits of a node, given the mathematics it computes. -/
theorem Graph.value_readMath (env : Env) {G : Graph} (wf : G.Wf) {cut : List Id} {depth : Nat}
    {id : Id} {term : Term} (h : (G.termTo cut depth id).readMath = term) :
    G.value env id = term.eval env (G.value env) := by
  rw [← h, Term.eval_readMath, Graph.eval_termTo env wf]

end AMDGPU.Symbolic
