import AMDGPU.Symbolic.MetaTheory.Affine
import AMDGPU.Symbolic.Meaning.LaneSymmetry

/-! `Graph.agree` is right in every environment. -/

namespace AMDGPU.Symbolic

variable {G : Graph}

theorem Graph.fixed_sound (wf : G.Wf) (env : Env) : ∀ (depth : Nat) (lane : Fin 64) (id : Id) (word : Word),
    G.fixed depth lane id = some word → G.value env id lane = word
  | 0, _, _, _, h => by cases h
  | depth + 1, lane, id, word, h => by
    rw [Graph.fixed] at h
    split at h
    · rename_i found
      cases h
      rw [value_of_get env wf found]
      rfl
    · rename_i found
      cases h
      rw [value_of_get env wf found]
      rfl
    · rename_i op args found
      obtain ⟨words, each, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [value_of_get env wf found]
      have same := mapM_values (f := G.fixed depth lane) (g := fun id => G.value env id lane) (v := fun word : Word => word)
        (fun a y ok => fixed_sound wf env depth lane a y ok) each
      change op.eval ((args.map (G.value env)).map (· lane)) = _
      rw [List.map_map]
      exact congrArg op.eval (same.trans (List.map_id' _))
    · cases h

theorem Graph.resolve_sound (wf : G.Wf) (env : Env) : ∀ (depth : Nat) (lane : Fin 64) (id : Id),
    G.value env (G.resolve depth lane id).2 (G.resolve depth lane id).1 = G.value env id lane
  | 0, _, _ => rfl
  | depth + 1, lane, id => by
    rw [Graph.resolve]
    split
    · rename_i a found
      rw [resolve_sound wf env depth, value_of_get env wf found]
      rfl
    · rename_i condition a b found
      split
      · rename_i word fixed
        have value : G.value env id lane = if word = 0 then G.value env b lane else G.value env a lane := by
          rw [value_of_get env wf found, ← fixed_sound wf env depth lane condition word fixed]
          rfl
        rw [value]
        split <;> exact resolve_sound wf env depth lane _
      · rfl
    · rfl

theorem agreeAll_sound {α : Type} {test : Id → Id → Bool} {f g : Id → α}
    (sound : ∀ a b, test a b = true → f a = g b) : ∀ {args args' : List Id},
      agreeAll test args args' = true → args.map f = args'.map g
  | [], [], _ => rfl
  | a :: rest, b :: rest', h => by
    rw [agreeAll, Bool.and_eq_true] at h
    rw [List.map_cons, List.map_cons, sound a b h.1, agreeAll_sound sound h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem Graph.agree_sound (wf : G.Wf) (env : Env) : ∀ (depth : Nat) (la lb : Fin 64) (a b : Id),
    G.agree depth la lb a b = true → G.value env a la = G.value env b lb
  | 0, _, _, _, _, h => by cases h
  | depth + 1, la, lb, a, b, h => by
    rw [Graph.agree, Bool.or_eq_true] at h
    rw [← resolve_sound wf env depth la a, ← resolve_sound wf env depth lb b]
    rcases h with h | h
    · rw [Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, Fin.ext (Nat.eq_of_beq_eq_true h.2)]
    · split at h
      · rename_i u v first second
        rw [value_of_get env wf first, value_of_get env wf second, Nat.eq_of_beq_eq_true h]
        rfl
      · rename_i op args op' args' first second
        rw [Bool.and_eq_true] at h
        have ops := of_decide_eq_true h.1
        subst ops
        rw [value_of_get env wf first, value_of_get env wf second]
        change op.eval ((args.map (G.value env)).map (· (G.resolve depth la a).1)) =
          op.eval ((args'.map (G.value env)).map (· (G.resolve depth lb b).1))
        rw [List.map_map, List.map_map]
        exact congrArg op.eval (agreeAll_sound (fun a b ok => agree_sound wf env depth _ _ a b ok) h.2)
      · cases h

end AMDGPU.Symbolic
