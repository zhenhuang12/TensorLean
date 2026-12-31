import AMDGPU.Symbolic.Linear
import AMDGPU.Symbolic.MetaTheory.Affine

/-! The guard and the offset that `Graph.masked` reads have the value of the node. -/

namespace AMDGPU.Symbolic

namespace Affine

variable {atoms : Nat → Word} {product : Nat → Nat → Option Nat}

theorem value_cons (constant atom coefficient : Nat) (terms : List (Nat × Nat)) :
    value atoms ⟨constant, (atom, coefficient) :: terms⟩ =
      BitVec.ofNat 32 coefficient * atoms atom + value atoms ⟨constant, terms⟩ := rfl

theorem value_term (atom coefficient : Nat) :
    value atoms ⟨0, [(atom, coefficient)]⟩ = BitVec.ofNat 32 coefficient * atoms atom := by
  simp [value]

theorem value_timesAtom (products : ∀ a b c, product a b = some c → atoms a * atoms b = atoms c)
    {atom : Nat} {x z : Affine} (h : x.timesAtom product atom = some z) :
    z.value atoms = atoms atom * x.value atoms := by
  obtain ⟨constant, terms⟩ := x
  unfold timesAtom at h
  dsimp only at h
  induction terms generalizing z with
  | nil =>
    cases h
    rw [value_term]
    change _ = _ * BitVec.ofNat 32 constant
    ring
  | cons head rest ih =>
    rw [List.foldr_cons] at h
    obtain ⟨part, before, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨both, found, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [value_add, ih before, value_term, value_cons, ← products _ _ _ found]
    ring

theorem value_expand (products : ∀ a b c, product a b = some c → atoms a * atoms b = atoms c)
    {x y z : Affine} (h : x.expand product y = some z) :
    z.value atoms = x.value atoms * y.value atoms := by
  obtain ⟨constant, terms⟩ := x
  unfold expand at h
  dsimp only at h
  induction terms generalizing z with
  | nil => cases h; rw [value_scale]; rfl
  | cons head rest ih =>
    rw [List.foldr_cons] at h
    obtain ⟨part, before, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨times, found, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [value_add, value_scale, ih before, value_timesAtom products found, value_cons]
    ring

theorem value_tidy (x : Affine) : x.tidy.value atoms = x.value atoms := by
  have scaled := value_scale atoms 1 x
  have same : x.scale 1 = x.tidy := by simp [scale, tidy]
  rw [same] at scaled
  rw [scaled]
  simp

theorem value_split (constant : Nat) (terms : List (Nat × Nat)) :
    value atoms ⟨constant, terms⟩ = value atoms ⟨0, terms⟩ + BitVec.ofNat 32 constant := by
  induction terms with
  | nil => simp [value]
  | cons head rest ih => rw [value_cons, value_cons, ih]; ring

theorem value_aligned {bits : Nat} {x : Affine} (h : x.aligned bits = true) :
    ∃ word : Word, value atoms ⟨0, x.terms⟩ = BitVec.ofNat 32 (2 ^ bits) * word := by
  obtain ⟨constant, terms⟩ := x
  unfold aligned at h
  dsimp only at h ⊢
  induction terms with
  | nil => exact ⟨0, by simp [value]⟩
  | cons head others ih =>
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨word, same⟩ := ih h.2
    refine ⟨BitVec.ofNat 32 (head.2 / 2 ^ bits) * atoms head.1 + word, ?_⟩
    have split : BitVec.ofNat 32 head.2 =
        BitVec.ofNat 32 (2 ^ bits) * BitVec.ofNat 32 (head.2 / 2 ^ bits) := by
      rw [← BitVec.ofNat_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1)]
    rw [value_cons, same, split]
    ring

theorem or_eq_add {bits constant : Nat} (small : constant < 2 ^ bits) (word : Word) :
    BitVec.ofNat 32 (2 ^ bits) * word ||| BitVec.ofNat 32 constant =
      BitVec.ofNat 32 (2 ^ bits) * word + BitVec.ofNat 32 constant := by
  refine (BitVec.add_eq_or_of_and_eq_zero _ _ ?_).symm
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have shifted : BitVec.ofNat 32 (2 ^ bits) * word = word <<< bits := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, mul_comm]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_twoPow]
  rw [BitVec.getLsbD_and, shifted, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases low : i < bits
  · simp [low]
  · have : constant.testBit i = false :=
      Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt low)))
    simp [this]

theorem value_disjointOr {x y z : Affine} (h : x.disjointOr y = some z) :
    z.value atoms = x.value atoms ||| y.value atoms := by
  have join : ∀ {constant : Nat} {a z : Affine},
      (if (List.range 32).any fun bits =>
          constant < 2 ^ bits && a.constant < 2 ^ bits && a.aligned bits then
        some (⟨a.constant ||| constant, a.terms⟩ : Affine) else none) = some z →
      z.value atoms = a.value atoms ||| BitVec.ofNat 32 constant := by
    intro constant a z h
    split at h
    · rename_i found
      cases h
      obtain ⟨bits, _, found⟩ := List.any_eq_true.mp found
      simp only [Bool.and_eq_true, decide_eq_true_eq] at found
      obtain ⟨⟨small, small'⟩, aligned⟩ := found
      obtain ⟨word, same⟩ := value_aligned (atoms := atoms) aligned
      have whole : a.value atoms = value atoms ⟨a.constant, a.terms⟩ := rfl
      rw [value_split, whole, value_split a.constant, same, ← or_eq_add small',
        ← or_eq_add (Nat.or_lt_two_pow small' small), BitVec.or_assoc, BitVec.ofNat_or]
    · cases h
  unfold disjointOr at h
  dsimp only at h
  split at h
  · rw [join h, BitVec.or_comm]; rfl
  · exact join h
  · cases h

end Affine

theorem LaneOp.linear_sound {atoms : Nat → Word} {product : Nat → Nat → Option Nat}
    (products : ∀ a b c, product a b = some c → atoms a * atoms b = atoms c) {op : LaneOp}
    {args : List Affine} {x : Affine} (h : op.linear product args = some x) :
    x.value atoms = op.eval (args.map (·.value atoms)) := by
  unfold LaneOp.linear at h
  split at h
  · rename_i words found
    cases h
    rw [constants_value found]
    simp [Affine.value]
  split at h
  · exact Affine.value_disjointOr h
  · exact Affine.value_disjointOr h
  · rename_i shift x y _
    cases h
    rw [Affine.value_tidy, Affine.value_add, Affine.value_scale]
    change _ = x.value atoms <<< shift + y.value atoms
    rw [BitVec.shiftLeft_eq_mul_twoPow, mul_comm]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_twoPow]
  · obtain ⟨z, found, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Affine.value_tidy, Affine.value_expand products found]
    rfl
  · rename_i x y _
    cases h
    rw [Affine.value_tidy, Affine.value_add, Affine.value_scale]
    change _ = x.value atoms - y.value atoms
    have minus : BitVec.ofNat 32 (2 ^ 32 - 1) = (-1 : Word) := by decide
    rw [minus]
    ring
  · exact LaneOp.affine_sound products h

variable {env : Env} {G : Graph} {uniform : Uniform} {atoms : Nat → Word}

theorem Graph.linear_sound (wf : G.Wf) (holds : uniform.Holds atoms G env) :
    ∀ (depth : Nat) (lane : Fin 64) (id : Id) (x : Affine),
      G.linear uniform depth lane id = some x → G.value env id lane = x.value atoms := by
  intro depth
  induction depth with
  | zero => intro lane id x h; cases h
  | succ depth ih =>
    intro lane id x h
    unfold Graph.linear at h
    split at h
    · rename_i found; cases h; exact holds.node _ _ found lane
    split at h
    · rename_i found; cases h; rw [value_of_get env wf found]; rfl
    · rename_i found; cases h; rw [value_of_get env wf found]; exact holds.item lane
    · rename_i source a found; rw [value_of_get env wf found]; exact ih source a x h
    · rename_i op args found
      obtain ⟨values, all, h⟩ := Option.bind_eq_some_iff.mp h
      rw [value_of_get env wf found, LaneOp.linear_sound holds.product h]
      change op.eval ((args.map (G.value env)).map (· lane)) = _
      congr 1
      rw [List.map_map]
      exact mapM_values (fun a y => ih lane a y) all
    · cases h

theorem Graph.linear_constant (wf : G.Wf) (holds : uniform.Holds atoms G env) {depth : Nat}
    {lane : Fin 64} {id : Id} {word : Word}
    (h : (G.linear uniform depth lane id).bind Affine.constant? = some word) :
    G.value env id lane = word := by
  obtain ⟨x, linear, constant⟩ := Option.bind_eq_some_iff.mp h
  rw [G.linear_sound wf holds _ _ _ _ linear, x.value_constant atoms constant]

theorem Graph.spread_sound (wf : G.Wf) {lane source : Fin 64} {id condition : Id}
    (h : G.spread lane id = some (source, condition)) :
    G.value env id lane = if G.value env condition source = 0 then 0 else 0xffffffff := by
  have inner : ∀ (lane : Fin 64) (id : Id), (match G.get id with
      | some ⟨.lanes .select, [condition, ones, zeros]⟩ =>
        match G.get ones, G.get zeros with
        | some ⟨.const 0xffffffff, []⟩, some ⟨.const 0, []⟩ => some (lane, condition)
        | _, _ => none
      | _ => none) = some (source, condition) →
      G.value env id lane = if G.value env condition source = 0 then 0 else 0xffffffff := by
    intro lane id h
    split at h
    · rename_i c ones zeros found
      split at h
      · rename_i one zero
        cases h
        rw [value_of_get env wf found]
        change (if G.value env condition source = 0 then G.value env zeros source
          else G.value env ones source) = _
        rw [value_of_get env wf one, value_of_get env wf zero]
        rfl
      · cases h
    · cases h
  unfold Graph.spread at h
  split at h
  rename_i lane' id' found
  split at found
  · rename_i s a outer
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj found
    rw [value_of_get env wf outer]
    exact inner _ _ h
  · cases found
    exact inner lane id h

/-- A lane's bit of a mask whose half for that lane is all ones or all zeros. -/
theorem laneBit_of_spread {low high : Word} {lane : Fin 64} {holds : Bool}
    (half : (if lane.val < 32 then low else high) = if holds then 0xffffffff else 0) :
    (maskOf low high)[lane] = holds := by
  have bit : ∀ k < 32, (if holds then 0xffffffff else 0 : Word).getLsbD k = holds := by
    cases holds <;> decide
  have := lane.isLt
  unfold maskOf pair
  rw [Fin.getElem_fin, Vector.getElem_ofFn, BitVec.getLsbD_append]
  split at half <;> rename_i side
  · rw [ite_eq_left side, half]; exact bit _ side
  · rw [ite_eq_right side, half]; exact bit _ (by omega)

theorem Graph.guard_sound (wf : G.Wf) (holds : uniform.Holds atoms G env) (depth : Nat) :
    ∀ (fuel : Nat) (lane : Fin 64) (id : Id) (guard : Guard),
      G.guard uniform depth fuel lane id = some guard →
        G.value env id lane = if guard.holds atoms then 1 else 0 := by
  intro fuel
  induction fuel with
  | zero => intro lane id guard h; cases h
  | succ fuel ih =>
    intro lane id guard h
    unfold Graph.guard at h
    split at h
    · rename_i word constant
      rw [G.linear_constant wf holds constant]
      split at h
      · rename_i one; cases h; rw [one]; rfl
      · split at h
        · rename_i zero; cases h; rw [zero]; rfl
        · cases h
    · split at h
      · rename_i a b found
        obtain ⟨x, first, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨y, second, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [value_of_get env wf found]
        change flag ((G.value env a lane).slt (G.value env b lane)) = _
        rw [G.linear_sound wf holds _ _ _ _ first, G.linear_sound wf holds _ _ _ _ second]
        rfl
      · rename_i a b found
        obtain ⟨x, first, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨y, second, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [value_of_get env wf found]
        change flag ((G.value env a lane).slt (G.value env b lane)) = _
        rw [G.linear_sound wf holds _ _ _ _ first, G.linear_sound wf holds _ _ _ _ second]
        rfl
      · rename_i b a found
        obtain ⟨x, first, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨y, second, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [value_of_get env wf found]
        change flag ((G.value env a lane).slt (G.value env b lane)) = _
        rw [G.linear_sound wf holds _ _ _ _ first, G.linear_sound wf holds _ _ _ _ second]
        rfl
      · rename_i a b old found
        rw [value_of_get env wf found]
        change flag (G.value env old lane != 0) = _
        rw [ih lane old guard h]
        cases guard.holds atoms <;> rfl
      · rename_i low high found
        obtain ⟨⟨source, condition⟩, spreads, h⟩ := Option.bind_eq_some_iff.mp h
        have word := G.spread_sound (env := env) wf spreads
        rw [ih source condition guard h] at word
        rw [value_of_get env wf found]
        change flag (maskOf (G.value env low lane) (G.value env high lane))[lane] = _
        rw [laneBit_of_spread (holds := guard.holds atoms) (by
          rw [← apply_ite (G.value env · lane), word]; cases guard.holds atoms <;> rfl)]
        cases guard.holds atoms <;> rfl
      · rename_i a b found
        rw [value_of_get env wf found]
        change G.value env a lane &&& G.value env b lane = _
        have both : ∀ {x y : Guard}, G.guard uniform depth fuel lane a = some x →
            G.guard uniform depth fuel lane b = some y →
            G.value env a lane &&& G.value env b lane =
              if x.holds atoms && y.holds atoms then 1 else 0 := by
          intro x y first second
          rw [ih lane a x first, ih lane b y second]
          cases x.holds atoms <;> cases y.holds atoms <;> rfl
        split at h
        · rename_i first second; cases h; rw [both first second]; rfl
        · rename_i first second; cases h; rw [both first second]; congr 1 <;> simp [Guard.holds]
        · rename_i first second; cases h; rw [both first second]; congr 1 <;> simp [Guard.holds]
        · rename_i first second; cases h; rw [both first second]; congr 1 <;> simp [Guard.holds]
        · cases h
      · cases h

theorem Graph.masked_sound (wf : G.Wf) (holds : uniform.Holds atoms G env) {depth : Nat}
    {lane : Fin 64} {id : Id} {masked : Masked} (h : G.masked uniform depth lane id = some masked) :
    G.value env id lane = masked.value atoms := by
  unfold Graph.masked at h
  split at h
  · rename_i condition a b found
    obtain ⟨guard, conditional, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨offset, linear, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨outside, constant, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [value_of_get env wf found]
    change (if G.value env condition lane = 0 then G.value env b lane else G.value env a lane) = _
    rw [G.guard_sound wf holds depth _ lane _ _ conditional, G.linear_sound wf holds _ _ _ _ linear,
      G.linear_constant wf holds constant]
    unfold Masked.value
    cases guard.holds atoms <;> rfl
  · obtain ⟨offset, linear, rfl⟩ := Option.map_eq_some_iff.mp h
    exact G.linear_sound wf holds _ _ _ _ linear

end AMDGPU.Symbolic
