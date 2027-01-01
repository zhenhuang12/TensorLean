import AMDGPU.Symbolic.Affine
import AMDGPU.Symbolic.MetaTheory.TermEval
import Mathlib.Tactic.Ring
import Mathlib.Data.BitVec

/-! The linear form of a node has the value of the node. -/

namespace AMDGPU.Symbolic

namespace Affine

variable (atoms : Nat → Word)

private def sum (terms : List (Nat × Nat)) (start : Word) : Word :=
  terms.foldr (fun term sum => BitVec.ofNat 32 term.2 * atoms term.1 + sum) start

private theorem ofNat_mod (n : Nat) : BitVec.ofNat 32 (n % 2 ^ 32) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem zero_of_mod {n : Nat} (h : n % 2 ^ 32 = 0) : BitVec.ofNat 32 n = 0 := by
  rw [← ofNat_mod, h]; rfl

private theorem sum_insert (atom coefficient : Nat) (terms : List (Nat × Nat)) (start : Word) :
    sum atoms (insert atom coefficient terms) start =
      BitVec.ofNat 32 coefficient * atoms atom + sum atoms terms start := by
  induction terms with
  | nil =>
    unfold insert
    split
    · rename_i zero; subst zero; simp [sum]
    · rfl
  | cons head rest ih =>
    obtain ⟨atom', coefficient'⟩ := head
    unfold insert
    split
    · rename_i same
      subst same
      have both : BitVec.ofNat 32 coefficient * atoms atom + (BitVec.ofNat 32 coefficient' * atoms atom +
          sum atoms rest start) = BitVec.ofNat 32 (coefficient + coefficient') * atoms atom + sum atoms rest start := by
        rw [BitVec.ofNat_add]; ring
      change _ = _ + (BitVec.ofNat 32 coefficient' * atoms atom + sum atoms rest start)
      rw [both]
      split
      · rename_i zero; rw [zero_of_mod zero]; simp
      · change BitVec.ofNat 32 ((coefficient + coefficient') % 2 ^ 32) * _ + _ = _; rw [ofNat_mod]; rfl
    · split
      · split
        · rename_i zero; subst zero; simp
        · rfl
      · change _ * _ + sum atoms (insert _ _ _) start = _ + (_ * _ + sum atoms rest start)
        rw [ih]; ring

private theorem sum_start (terms : List (Nat × Nat)) (start : Word) :
    sum atoms terms start = sum atoms terms 0 + start := by
  induction terms with
  | nil => simp [sum]
  | cons head rest ih =>
    change _ * _ + sum atoms rest start = _ * _ + sum atoms rest 0 + start
    rw [ih]; ring

private theorem value_sum (x : Affine) :
    x.value atoms = sum atoms x.terms 0 + BitVec.ofNat 32 x.constant := by
  rw [← sum_start]; rfl

theorem value_add (x y : Affine) : (x.add y).value atoms = x.value atoms + y.value atoms := by
  have terms : sum atoms (x.add y).terms 0 = sum atoms x.terms 0 + sum atoms y.terms 0 := by
    obtain ⟨constant, terms⟩ := x
    unfold add
    dsimp only
    induction terms with
    | nil => simp [sum]
    | cons head rest ih =>
      rw [List.foldr_cons, sum_insert, ih]
      change _ = _ * _ + sum atoms rest 0 + _
      ring
  rw [value_sum, value_sum, value_sum, terms]
  change _ + BitVec.ofNat 32 ((x.constant + y.constant) % 2 ^ 32) = _
  rw [ofNat_mod, BitVec.ofNat_add]
  ring

theorem value_scale (factor : Nat) (x : Affine) :
    (x.scale factor).value atoms = BitVec.ofNat 32 factor * x.value atoms := by
  have terms : sum atoms (x.scale factor).terms 0 = BitVec.ofNat 32 factor * sum atoms x.terms 0 := by
    obtain ⟨constant, terms⟩ := x
    unfold scale
    dsimp only
    induction terms with
    | nil => simp [sum]
    | cons head rest ih =>
      rw [List.foldr_cons, sum_insert, ih, ofNat_mod, BitVec.ofNat_mul]
      change _ = _ * (_ * _ + sum atoms rest 0)
      ring
  rw [value_sum, value_sum, terms]
  change _ + BitVec.ofNat 32 (factor * x.constant % 2 ^ 32) = _
  rw [ofNat_mod, BitVec.ofNat_mul]
  ring

theorem value_mul {product : Nat → Nat → Option Nat}
    (products : ∀ a b c, product a b = some c → atoms a * atoms b = atoms c) {x y z : Affine}
    (h : x.mul product y = some z) : z.value atoms = x.value atoms * y.value atoms := by
  unfold mul at h
  split at h
  · cases h; rw [value_scale]; rfl
  · cases h; rw [value_scale, mul_comm]; rfl
  · obtain ⟨atom, found, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [value, products _ _ atom found]
  · cases h

theorem value_constant {x : Affine} {word : Word} (h : x.constant? = some word) :
    x.value atoms = word := by
  unfold constant? at h
  split at h
  · cases h; rfl
  · cases h

/-- Without overflow the form is the plain sum. -/
theorem toNat_value {x : Affine} (small : x.total atoms < 2 ^ 32) :
    (x.value atoms).toNat = x.total atoms := by
  have modulo : (x.value atoms).toNat = x.total atoms % 2 ^ 32 := by
    obtain ⟨constant, terms⟩ := x
    clear small
    unfold value total
    dsimp only
    induction terms with
    | nil => simp
    | cons head rest ih =>
      rw [List.foldr_cons, List.foldr_cons, BitVec.toNat_add, ih, BitVec.toNat_mul, BitVec.toNat_ofNat]
      simp [Nat.add_mod, Nat.mul_mod]
  rw [modulo, Nat.mod_eq_of_lt small]

end Affine

theorem constants_value {atoms : Nat → Word} : ∀ {args : List Affine} {words : List Word},
    args.mapM Affine.constant? = some words → args.map (·.value atoms) = words
  | [], words, h => by simp at h; simp [h]
  | x :: rest, words, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨word, first, words, others, rfl⟩ := h
    rw [List.map_cons, x.value_constant atoms first, constants_value others]

/-- The low half of a 64-bit multiply-add only depends on the low half of the addend. -/
theorem mad_low (a b c0 c1 : Word) : MadPart.low.eval a b c0 c1 = a * b + c0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [MadPart.eval, BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_append, Nat.shiftRight_zero]
  rw [← Nat.shiftLeft_add_eq_or_of_lt c0.isLt, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show a.toNat < 2 ^ 65 by omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 65 by omega)]
  generalize a.toNat * b.toNat = product
  omega

theorem LaneOp.affine_sound {atoms : Nat → Word} {product : Nat → Nat → Option Nat}
    (products : ∀ a b c, product a b = some c → atoms a * atoms b = atoms c) {op : LaneOp}
    {args : List Affine} {x : Affine} (h : op.affine product args = some x) :
    x.value atoms = op.eval (args.map (·.value atoms)) := by
  unfold LaneOp.affine at h
  split at h
  · rename_i words found
    cases h
    rw [constants_value found]
    simp [Affine.value]
  · split at h
    · cases h; exact Affine.value_add atoms _ _
    · exact Affine.value_mul atoms products h
    · rename_i x amount _
      cases h
      rw [Affine.value_scale]
      change _ = x.value atoms <<< ((BitVec.ofNat 32 amount).toNat % 32)
      rw [BitVec.toNat_ofNat, BitVec.shiftLeft_eq_mul_twoPow, mul_comm]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_twoPow]
    · obtain ⟨product, multiplied, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Affine.value_add, Affine.value_mul atoms products multiplied]
      exact (mad_low _ _ _ _).symm
    · cases h

theorem Graph.isSgpr_value (env : Env) {G : Graph} (wf : G.Wf) {index : Nat} {id : Id}
    (h : G.isSgpr index id = true) (lane : Fin 64) : G.value env id lane = env.regs.sgpr index := by
  unfold Graph.isSgpr at h
  split at h
  · rename_i index' found
    rw [value_of_get env wf found, ← eq_of_beq h]
    rfl
  · cases h

theorem mapM_values {α β γ : Type} {f : α → Option β} {g : α → γ} {v : β → γ}
    (each : ∀ a y, f a = some y → g a = v y) :
    ∀ {args : List α} {values : List β}, args.mapM f = some values → args.map g = values.map v
  | [], values, h => by simp at h; simp [h]
  | a :: rest, values, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨value, first, values, more, rfl⟩ := h
    rw [List.map_cons, List.map_cons, each a value first, mapM_values each more]

theorem Graph.affine_sound {env : Env} {G : Graph} (wf : G.Wf) {known : Known} {atoms : Nat → Word}
    (holds : known.Holds atoms env) : ∀ (depth : Nat) (lane : Fin 64) (id : Id) (x : Affine),
      G.affine known depth lane id = some x → G.value env id lane = x.value atoms := by
  intro depth
  induction depth with
  | zero => intro lane id x h; cases h
  | succ depth ih =>
    intro lane id x h
    unfold Graph.affine at h
    split at h
    · rename_i value found; cases h; rw [value_of_get env wf found]; rfl
    · rename_i index found; rw [value_of_get env wf found]; exact holds.sgpr _ _ h
    · rename_i found; cases h; rw [value_of_get env wf found]; exact holds.item lane
    · rename_i source a found; rw [value_of_get env wf found]; exact ih source a x h
    · rename_i delta low high offset found
      split at h
      · rename_i test
        simp only [Bool.and_eq_true, beq_iff_eq] at test
        rw [value_of_get env wf found]
        change env.global.read ((pair (G.value env low lane) (G.value env high lane)).toNat +
          (G.value env offset lane).toNat + delta) = _
        rw [isSgpr_value env wf test.1.1, isSgpr_value env wf test.1.2,
          (wf.consistent env).const test.2]
        exact holds.argument delta x h
      · cases h
    · rename_i condition a b found
      obtain ⟨test, known, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨word, constant, h⟩ := Option.bind_eq_some_iff.mp h
      rw [value_of_get env wf found]
      change (if G.value env condition lane = 0 then G.value env b lane else G.value env a lane) = _
      rw [ih _ _ _ known, test.value_constant atoms constant]
      split at h <;> rename_i zero
      · rw [ite_eq_left zero]; exact ih _ _ _ h
      · rw [ite_eq_right zero]; exact ih _ _ _ h
    · rename_i a b c d found
      obtain ⟨values, all, h⟩ := Option.bind_eq_some_iff.mp h
      rw [value_of_get env wf found, LaneOp.affine_sound holds.product h, List.map_append,
        ← mapM_values (fun a y => ih lane a y) all]
      exact (mad_low _ _ _ _).trans (mad_low _ _ _ _).symm
    · rename_i a b before found
      obtain ⟨test, known, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨word, constant, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [value_of_get env wf found]
      change flag (G.value env before lane != 0) = _
      rw [ih _ _ _ known, test.value_constant atoms constant]
      simp [Affine.value]
    · rename_i bit one found
      split at h
      · rename_i test
        cases h
        rw [Bool.and_eq_true, beq_iff_eq] at test
        rw [value_of_get env wf found]
        change G.value env bit lane ||| G.value env one lane = _
        rw [(wf.consistent env).const test.2]
        have small : G.value env bit lane = 0 ∨ G.value env bit lane = 1 := by
          have is := test.1
          unfold Graph.isBit at is
          split at is
          · rename_i low high got
            rw [value_of_get env wf got]
            change flag _ = 0 ∨ flag _ = 1
            unfold flag
            split <;> simp
          · cases is
        rcases small with zero | one <;> simp [*, Affine.value]
      · obtain ⟨values, all, h⟩ := Option.bind_eq_some_iff.mp h
        rw [value_of_get env wf found, LaneOp.affine_sound holds.product h]
        change (LaneOp.bin .or).eval (([bit, one].map (G.value env)).map (· lane)) = _
        congr 1
        rw [List.map_map]
        exact mapM_values (fun a y => ih lane a y) all
    · rename_i op args _ _ _ _ found
      obtain ⟨values, all, h⟩ := Option.bind_eq_some_iff.mp h
      rw [value_of_get env wf found, LaneOp.affine_sound holds.product h]
      change op.eval ((args.map (G.value env)).map (· lane)) = _
      congr 1
      rw [List.map_map]
      exact mapM_values (fun a y => ih lane a y) all
    · cases h

end AMDGPU.Symbolic
