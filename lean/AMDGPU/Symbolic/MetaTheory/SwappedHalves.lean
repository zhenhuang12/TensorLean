import AMDGPU.Symbolic.Meaning.SwappedHalves
import AMDGPU.Symbolic.MetaTheory.LaneRules
import AMDGPU.Symbolic.MetaTheory.LaneSymmetry
import AMDGPU.Symbolic.MetaTheory.MaxOrder

/-! `Graph.agreeNumbers` is right in every environment where the listed nodes are no NaN. -/

namespace AMDGPU.Symbolic

variable {G : Graph} {known : Known} {env : Env} {atoms : Nat → Word}

theorem Graph.const?_get {id value : Nat} (h : G.const? id = some value) : G.get id = some ⟨.const value, []⟩ := by
  unfold Graph.const? at h
  split at h
  · rename_i found; cases h; exact found
  · cases h

theorem Graph.fetched_sound (wf : G.Wf) (holds : known.Holds atoms env) (depth : Nat) (lane : Fin 64) (id : Id) :
    G.value env (G.fetched known depth lane id).2 (G.fetched known depth lane id).1 = G.value env id lane := by
  rw [Graph.fetched]
  split
  · rename_i delta low high address a found
    split
    · rename_i all all' value first second place
      cases test : all.beq 0xffffffff && all'.beq 0xffffffff
      · rfl
      · rw [Bool.and_eq_true] at test
        have ones := value_of_get env wf (Graph.const?_get first)
        have ones' := value_of_get env wf (Graph.const?_get second)
        rw [Nat.eq_of_beq_eq_true test.1] at ones
        rw [Nat.eq_of_beq_eq_true test.2] at ones'
        rw [cond_true, value_of_get env wf found]
        simp only [Op.eval, List.map, ones, ones', Simplify.maskOf_ones, Graph.affine_sound wf holds _ _ _ _ place,
          Affine.value, List.foldr, ite_true]
    · rfl
  · rfl

theorem Graph.agreeNumbers_sound (wf : G.Wf) (holds : known.Holds atoms env) {numbers : List Id}
    (number : G.Numbers numbers env) {given : Fin 64 → Fin 64 → Id → Bool}
    (same : ∀ la lb id, given la lb id = true → G.value env id la = G.value env id lb) : ∀ (depth : Nat) (la lb : Fin 64) (a b : Id),
      G.agreeNumbers known numbers given depth la lb a b = true → G.value env a la = G.value env b lb
  | 0, _, _, _, _, h => by cases h
  | depth + 1, la, lb, a, b, h => by
    have ih := agreeNumbers_sound wf holds number same depth
    rw [Graph.agreeNumbers, Bool.or_eq_true] at h
    rw [← fetched_sound wf holds 60 la a, ← fetched_sound wf holds 60 lb b]
    generalize G.fetched known 60 la a = x at h ⊢
    generalize G.fetched known 60 lb b = y at h ⊢
    have listed {id : Id} (there : numbers.contains id = true) (lane : Fin 64) := number id (by simpa using there) lane
    rcases h with h | h
    · rw [Bool.and_eq_true, Bool.or_eq_true] at h
      rw [← Nat.eq_of_beq_eq_true h.1]
      rcases h.2 with lane | link
      · rw [Fin.ext (Nat.eq_of_beq_eq_true lane)]
      · exact same _ _ _ link
    · split at h
      · rename_i u v first second
        rw [value_of_get env wf first, value_of_get env wf second, Nat.eq_of_beq_eq_true h]
        rfl
      · rename_i op args op' args' first second
        rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨ops, h⟩ | ⟨ops, h⟩ <;> have ops := of_decide_eq_true ops <;> subst ops
        · split at h
          · rename_i target m a b m' a' b'
            simp only [Bool.and_eq_true] at h
            obtain ⟨⟨nm, na, nb⟩, sa, sb, sm⟩ := h
            rw [value_of_get env wf first, value_of_get env wf second]
            change F32.max3 target (G.value env m x.1) (G.value env a x.1) (G.value env b x.1) =
              F32.max3 target (G.value env m' y.1) (G.value env a' y.1) (G.value env b' y.1)
            rw [F32.max3_swap target (listed nm _) (listed na _) (listed nb _), ih _ _ _ _ sa, ih _ _ _ _ sb,
              ih _ _ _ _ sm]
          · rename_i target a b a' b'
            simp only [Bool.and_eq_true] at h
            obtain ⟨sum, sa, sb⟩ := h
            have some := listed sum x.1
            rw [value_of_get env wf first] at some ⊢
            rw [value_of_get env wf second]
            change F32.add target (G.value env a x.1) (G.value env b x.1) =
              F32.add target (G.value env a' y.1) (G.value env b' y.1)
            refine (F32.add_swap target some).trans ?_
            exact congrArg₂ (F32.add target) (ih _ _ _ _ sb) (ih _ _ _ _ sa)
          · cases h
        · rw [value_of_get env wf first, value_of_get env wf second]
          change op.eval ((args.map (G.value env)).map (· x.1)) = op.eval ((args'.map (G.value env)).map (· y.1))
          rw [List.map_map, List.map_map]
          exact congrArg op.eval (agreeAll_sound (fun a b ok => ih _ _ a b ok) h)
      · cases h

theorem isLink_sound {la lb : Fin 64} {links : List Id}
    (agree : ∀ id ∈ links, G.value env id la = G.value env id lb) (x y : Fin 64) (id : Id)
    (h : isLink la lb links x y id = true) : G.value env id x = G.value env id y := by
  unfold isLink at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨listed, ⟨first, second⟩ | ⟨first, second⟩⟩ := h <;>
    rw [Fin.ext (Nat.eq_of_beq_eq_true first), Fin.ext (Nat.eq_of_beq_eq_true second)]
  · exact agree id listed
  · exact (agree id listed).symm

theorem Graph.agreeLinks_sound (wf : G.Wf) (holds : known.Holds atoms env) {numbers : List Id}
    (number : G.Numbers numbers env) {depth : Nat} {la lb : Fin 64} : ∀ {links before : List Id},
      (∀ id ∈ before, G.value env id la = G.value env id lb) →
      G.agreeLinks known numbers depth la lb before links = true →
      ∀ id ∈ links, G.value env id la = G.value env id lb
  | [], _, _, _, _, member => by cases member
  | link :: rest, before, agree, ok, id, member => by
    rw [agreeLinks, Bool.and_eq_true] at ok
    have here := agreeNumbers_sound wf holds number (isLink_sound agree) _ _ _ _ _ ok.1
    rcases List.mem_cons.mp member with rfl | later
    · exact here
    · refine agreeLinks_sound wf holds number (fun other listed => ?_) ok.2 id later
      rcases List.mem_cons.mp listed with rfl | early
      · exact here
      · exact agree other early

end AMDGPU.Symbolic
