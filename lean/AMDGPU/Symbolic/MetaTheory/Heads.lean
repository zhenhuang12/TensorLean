import AMDGPU.Reconstruct.Separation
import AMDGPU.Symbolic.Heads
import AMDGPU.Symbolic.Meaning.Steps
import AMDGPU.Symbolic.MetaTheory.Wide

/-! The forms of the registers at the head of a loop hold in every pass. -/

namespace AMDGPU.Symbolic

open Lanes Separation Wide

attribute [local irreducible] ones full ofWords pack

variable {atoms next : Nat → Word} {G : Graph} {env : Env} {heads after : Heads} {uniform : Uniform} {pass : Nat}

/-- `next` gives the atoms one pass later. -/
structure Advances (pass : Nat) (atoms next : Nat → Word) : Prop where
  single : ∀ atom < 2 ^ 16, next atom = atoms atom + if atom = pass then 1 else 0
  both : ∀ atom, 2 ^ 16 ≤ atom → next atom = next (atom / 256 % 256) * next (atom % 256) ∧
    atoms atom = atoms (atom / 256 % 256) * atoms (atom % 256)

namespace Wide

theorem Stands.congr {x : Wide} {a b : LaneWord} (stands : Stands atoms x a) (same : ∀ lane, a lane = b lane) :
    Stands atoms x b := funext same ▸ stands

theorem zero_stands : Stands atoms ⟨0, []⟩ fun _ => 0 := by
  have := constant_stands (atoms := atoms) fun _ => 0
  rwa [← zero_words] at this

theorem gain_stands (advances : Advances pass atoms next) {atom : Nat} {coefficient : LaneWord} {part : Wide}
    (h : gain pass (atom, ofWords coefficient) = some part) :
    Stands atoms part fun lane => coefficient lane * (next atom - atoms atom) := by
  unfold gain at h
  dsimp only at h
  cases small : atom.blt (2 ^ 16) with
  | true =>
    rw [small, cond_true] at h
    have value := advances.single atom (Nat.blt_eq.mp small)
    cases same : atom.beq pass with
    | true =>
      rw [same, cond_true] at h
      cases h
      refine (constant_stands coefficient).congr fun lane => ?_
      rw [value, ite_eq_left (Nat.eq_of_beq_eq_true same)]; ring
    | false =>
      rw [same, cond_false] at h
      cases h
      refine zero_stands.congr fun lane => ?_
      rw [value, ite_eq_right (Nat.ne_of_beq_eq_false same)]; ring
  | false =>
    rw [small, cond_false] at h
    have large : 2 ^ 16 ≤ atom := by
      have := mt Nat.blt_eq.mpr (Bool.eq_false_iff.mp small)
      omega
    obtain ⟨later, now⟩ := advances.both atom large
    have first := advances.single (atom / 256 % 256) (by omega)
    have second := advances.single (atom % 256) (by omega)
    rw [first, second] at later
    cases one : (atom / 256 % 256).beq pass with
    | true =>
      rw [one, cond_true] at h
      rw [ite_eq_left (Nat.eq_of_beq_eq_true one)] at later
      cases two : (atom % 256).beq pass with
      | true => rw [two, cond_true] at h; cases h
      | false =>
        rw [two, cond_false] at h
        cases h
        rw [ite_eq_right (Nat.ne_of_beq_eq_false two)] at later
        refine (atom_stands (atom % 256) coefficient).congr fun lane => ?_
        rw [later, now]; ring
    | false =>
      rw [one, cond_false] at h
      rw [ite_eq_right (Nat.ne_of_beq_eq_false one)] at later
      cases two : (atom % 256).beq pass with
      | true =>
        rw [two, cond_true] at h
        cases h
        rw [ite_eq_left (Nat.eq_of_beq_eq_true two)] at later
        refine (atom_stands (atom / 256 % 256) coefficient).congr fun lane => ?_
        rw [later, now]; ring
      | false =>
        rw [two, cond_false] at h
        cases h
        rw [ite_eq_right (Nat.ne_of_beq_eq_false two)] at later
        refine zero_stands.congr fun lane => ?_
        rw [later, now]; ring

theorem packed_form {x : Wide} (h : x.packed = true) :
    ∃ form : Form, x.constant = ofWords form.constant ∧ x.terms = Form.packed form.terms := by
  unfold packed at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨⟨Footprint.words x.constant, x.terms.map fun term => (term.1, Footprint.words term.2)⟩, (Nat.eq_of_beq_eq_true h.1).symm, ?_⟩
  unfold Form.packed
  rw [List.map_map]
  refine (List.map_id x.terms).symm.trans (List.map_congr_left fun term member => ?_)
  exact Prod.ext rfl (Nat.eq_of_beq_eq_true (h.2 term member)).symm

theorem Stands.unique {x : Wide} {a b : LaneWord} (first : Stands atoms x a) (second : Stands atoms x b) : a = b := by
  obtain ⟨⟨c, terms⟩, sameC, sameT, each⟩ := first
  obtain ⟨⟨c', terms'⟩, sameC', sameT', each'⟩ := second
  have constants : c = c' := ofWords_inj (sameC.symm.trans sameC')
  have same : ∀ {u v : List (Nat × LaneWord)}, Form.packed u = Form.packed v → u = v := by
    intro u
    induction u with
    | nil => intro v h; cases v with
      | nil => rfl
      | cons _ _ => cases h
    | cons head rest ih =>
      intro v h
      cases v with
      | nil => cases h
      | cons head' rest' =>
        have h : (head.1, ofWords head.2) :: Form.packed rest = (head'.1, ofWords head'.2) :: Form.packed rest' := h
        injection h with first others
        injection first with atom number
        rw [ih others, show head = head' from Prod.ext atom (ofWords_inj number)]
  subst constants
  cases same (sameT.symm.trans sameT')
  exact funext fun lane => (each lane).trans (each' lane).symm

/-- A value with the form of the pass before has the form itself one pass later. -/
theorem advance_stands (advances : Advances pass atoms next) {x y : Wide} {value : LaneWord}
    (packed : x.packed = true) (h : x.advance pass = some y) (stands : Stands atoms y value) : Stands next x value := by
  obtain ⟨⟨c, terms⟩, sameC, sameT⟩ := packed_form packed
  have start : Stands atoms x fun lane => Form.sum atoms terms lane + c lane := ⟨⟨c, terms⟩, sameC, sameT, fun _ => rfl⟩
  have all : ∀ (list : List (Nat × LaneWord)) (y : Wide), (Form.packed list).foldr
      (fun term rest => rest.bind fun rest => (gain pass term).map fun part => part.add rest) (some x) = some y →
      Stands atoms y fun lane => (Form.sum next list lane - Form.sum atoms list lane) +
        (Form.sum atoms terms lane + c lane) := by
    intro list
    induction list with
    | nil =>
      intro y h
      cases h
      exact start.congr fun lane => by simp [Form.sum]
    | cons head rest ih =>
      intro y h
      obtain ⟨before, found, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨part, gained, rfl⟩ := Option.map_eq_some_iff.mp h
      refine (add_stands (gain_stands advances gained) (ih before found)).congr fun lane => ?_
      change _ = (head.2 lane * next head.1 + Form.sum next rest lane) -
        (head.2 lane * atoms head.1 + Form.sum atoms rest lane) + _
      ring
  unfold advance at h
  rw [sameT] at h
  have value_eq := stands.unique (all terms y h)
  exact ⟨⟨c, terms⟩, sameC, sameT, fun lane => by rw [value_eq]; ring⟩

/-- Before the first pass the terms that count passes are 0. -/
theorem initial_stands (zero : atoms pass = 0)
    (both : ∀ atom, 2 ^ 16 ≤ atom → atoms atom = atoms (atom / 256 % 256) * atoms (atom % 256)) {x : Wide}
    {value : LaneWord} (packed : x.packed = true) (stands : Stands atoms (x.initial pass) value) :
    Stands atoms x value := by
  obtain ⟨⟨c, terms⟩, sameC, sameT⟩ := packed_form packed
  have vanish (term : Nat × Nat) (h : counts pass term = true) : atoms term.1 = 0 := by
    unfold counts at h
    cases small : term.1.blt (2 ^ 16) with
    | true => rw [small, cond_true] at h; rw [Nat.eq_of_beq_eq_true h, zero]
    | false =>
      rw [small, cond_false, Bool.or_eq_true] at h
      have large : 2 ^ 16 ≤ term.1 := by
        have := mt Nat.blt_eq.mpr (Bool.eq_false_iff.mp small)
        omega
      rw [both _ large]
      rcases h with h | h <;> rw [Nat.eq_of_beq_eq_true h, zero] <;> simp
  have same : ∀ list : List (Nat × LaneWord), ∃ kept, (Form.packed list).filter (fun term => !counts pass term) =
      Form.packed kept ∧ ∀ lane, Form.sum atoms kept lane = Form.sum atoms list lane := by
    intro list
    induction list with
    | nil => exact ⟨[], rfl, fun _ => rfl⟩
    | cons head rest ih =>
      obtain ⟨kept, filtered, sums⟩ := ih
      change ∃ kept, List.filter _ ((head.1, ofWords head.2) :: Form.packed rest) = _ ∧ _
      cases h : counts pass (head.1, ofWords head.2) with
      | true =>
        refine ⟨kept, by rw [List.filter_cons_of_neg (by simp [h]), filtered], fun lane => ?_⟩
        change _ = head.2 lane * atoms head.1 + Form.sum atoms rest lane
        rw [vanish _ h, sums]; ring
      | false =>
        refine ⟨head :: kept, by rw [List.filter_cons_of_pos (by simp [h]), filtered]; rfl, fun lane => ?_⟩
        change head.2 lane * atoms head.1 + Form.sum atoms kept lane = head.2 lane * atoms head.1 + Form.sum atoms rest lane
        rw [sums]
  obtain ⟨kept, filtered, sums⟩ := same terms
  have start : Stands atoms (x.initial pass) fun lane => Form.sum atoms kept lane + c lane :=
    ⟨⟨c, kept⟩, sameC, by unfold initial; dsimp only; rw [sameT, filtered], fun _ => rfl⟩
  have value_eq := stands.unique start
  exact ⟨⟨c, terms⟩, sameC, sameT, fun lane => by rw [value_eq, ← sums]⟩

end Wide

namespace Heads

/-- The registers of an environment have these forms. -/
structure Hold (heads : Heads) (atoms : Nat → Word) (env : Env) : Prop where
  sgpr : ∀ index x, heads.sgprs.lookup index = some x → Stands atoms x fun _ => env.regs.sgpr index
  vgpr : ∀ index x, heads.vgprs.lookup index = some x → Stands atoms x fun lane => (env.regs.vgpr index)[lane]

theorem forms_known (wf : G.Wf) (hold : heads.Hold atoms env)
    (nodes : ∀ id x, uniform.node id = some x → ∀ lane, G.value env id lane = x.value atoms)
    (product : ∀ a b c, uniform.product a b = some c → atoms a * atoms b = atoms c) :
    Known? atoms env G (heads.forms uniform G) :=
  tabulate_known fun id node args found each => by
    intro x h
    unfold Heads.node at h
    split at h
    · rename_i index operation
      rw [Graph.value_of_get env wf found, operation]
      generalize node.args.map (G.value env) = values at each
      cases each
      exact hold.sgpr index x h
    · rename_i index operation
      rw [Graph.value_of_get env wf found, operation]
      generalize node.args.map (G.value env) = values at each
      cases each
      exact hold.vgpr index x h
    · cases h
    · rename_i other
      have other (same : node.op = .vgpr 0) : False := by
        rename_i notVgpr _
        exact notVgpr 0 same
      exact node_knows wf nodes product found (fun same => (other same).elim) each x h

/-- The registers at the end of a run have the forms that `change` gives. -/
theorem reached_sound {regs : SymRegs} {forms : Log (Option Wide)} {before : Heads} {change : Wide → Option Wide}
    (hold : before.Hold atoms env) (known : Known? atoms env regs.graph forms)
    (sound : ∀ x y value, x.packed = true → change x = some y → Stands atoms y value → Stands next x value)
    (h : after.reached forms regs before change = true) {later : Env} (same : later.regs = regs.values env) :
    after.Hold next later := by
  unfold reached at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have member {list : List (Nat × Wide)} {index : Nat} {x : Wide} (found : list.lookup index = some x) :
      (index, x) ∈ list := by
    obtain ⟨front, back, rfl, -⟩ := List.lookup_eq_some_iff.mp found
    simp
  constructor
  · intro index x found
    obtain ⟨packed, test⟩ := h.1 _ (member found)
    obtain ⟨y, changed, test⟩ := Option.any_eq_true _ _ |>.mp test
    simp only [Bool.and_eq_true, beq_iff_eq] at test
    refine sound x y _ packed changed ?_
    rw [same]
    unfold SymRegs.values
    dsimp only at test ⊢
    cases register : regs.sgpr.get index with
    | none =>
      rw [register] at test
      exact hold.sgpr index y test.1
    | some id =>
      rw [register] at test
      have := broadcast_stands 0 (known id y test.1)
      rwa [show (0 : Fin 64).val = 0 from rfl, test.2] at this
  · intro index x found
    obtain ⟨packed, test⟩ := h.2 _ (member found)
    obtain ⟨y, changed, test⟩ := Option.any_eq_true _ _ |>.mp test
    simp only [beq_iff_eq] at test
    refine sound x y _ packed changed ?_
    rw [same]
    unfold SymRegs.values
    dsimp only at test ⊢
    cases register : regs.vgpr.get index with
    | none =>
      rw [register] at test
      exact hold.vgpr index y test
    | some id =>
      rw [register] at test
      exact (known id y test).congr fun lane => by simp

end Heads

end AMDGPU.Symbolic
