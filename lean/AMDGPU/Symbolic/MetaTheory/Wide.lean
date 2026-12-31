import AMDGPU.Reconstruct.FootprintValues
import AMDGPU.Symbolic.MetaTheory.Affine
import AMDGPU.Symbolic.Wide

/-! The linear forms of a whole wave have the values of the nodes in every lane. -/

namespace AMDGPU.Symbolic

open Lanes

attribute [local irreducible] ones full ofWords pack

namespace Affine

variable {atoms : Nat → Word}

theorem value_cons (constant atom coefficient : Nat) (terms : List (Nat × Nat)) :
    value atoms ⟨constant, (atom, coefficient) :: terms⟩ =
      BitVec.ofNat 32 coefficient * atoms atom + value atoms ⟨constant, terms⟩ := rfl

theorem value_term (atom coefficient : Nat) :
    value atoms ⟨0, [(atom, coefficient)]⟩ = BitVec.ofNat 32 coefficient * atoms atom := by
  simp [value]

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

end Affine

namespace Wide

/-- A form with the words of its numbers. -/
structure Form where
  constant : LaneWord
  terms : List (Nat × LaneWord)

namespace Form

def sum (atoms : Nat → Word) (terms : List (Nat × LaneWord)) (lane : Fin 64) : Word :=
  terms.foldr (fun term sum => term.2 lane * atoms term.1 + sum) 0

def packed (terms : List (Nat × LaneWord)) : List (Nat × Nat) :=
  terms.map fun term => (term.1, ofWords term.2)

end Form

/-- The form `x` has the value `value` in every lane. -/
def Stands (atoms : Nat → Word) (x : Wide) (value : LaneWord) : Prop :=
  ∃ form : Form, x.constant = ofWords form.constant ∧ x.terms = Form.packed form.terms ∧
    ∀ lane, value lane = Form.sum atoms form.terms lane + form.constant lane

variable {atoms : Nat → Word}

theorem ofWords_inj {a b : LaneWord} (h : ofWords a = ofWords b) : a = b := by
  funext lane
  apply BitVec.eq_of_toNat_eq
  rw [← read_expected, ← read_expected, h]

theorem zero_words : (0 : Nat) = ofWords fun _ => 0 := by
  have := Footprint.ofWords_uniform (words := fun _ => 0) (value := 0) (by decide) fun _ => rfl
  rw [Nat.zero_mul] at this; exact this

theorem add_words (a b : LaneWord) : Lanes.add (ofWords a) (ofWords b) = ofWords fun k => a k + b k :=
  arithmetic_expected.1 a b

theorem mul_words (a b : LaneWord) : Lanes.mul (ofWords a) (ofWords b) = ofWords fun k => a k * b k :=
  arithmetic_expected.2.2 a b

theorem each_words (value : Nat) :
    value % 2 ^ 32 * ones = ofWords fun _ => BitVec.ofNat 32 value :=
  Footprint.ofWords_uniform (Nat.mod_lt _ (Nat.two_pow_pos 32)) fun _ => BitVec.toNat_ofNat _ _

theorem lane_words (a : LaneWord) (lane : Fin 64) :
    Lanes.lane (ofWords a) lane * ones = ofWords fun _ => a lane :=
  Footprint.ofWords_uniform (by rw [read_expected]; exact BitVec.isLt _) fun _ =>
    (read_expected a lane).symm

theorem constant_stands (value : LaneWord) : Stands atoms ⟨ofWords value, []⟩ value :=
  ⟨⟨value, []⟩, rfl, rfl, fun _ => (BitVec.zero_add _).symm⟩

theorem constant_of_stands {constant : Nat} {value : LaneWord}
    (h : Stands atoms ⟨constant, []⟩ value) : constant = ofWords value := by
  obtain ⟨⟨words, terms⟩, same, empty, each⟩ := h
  cases terms with
  | nil =>
    refine same.trans (congrArg ofWords (funext fun lane => ?_))
    rw [each]; exact (BitVec.zero_add _).symm
  | cons => cases empty

/-- What `insert` adds. -/
theorem insert_form (atom : Nat) (coefficient : LaneWord) (terms : List (Nat × LaneWord)) :
    ∃ terms', insert atom (ofWords coefficient) (Form.packed terms) = Form.packed terms' ∧
      ∀ lane, Form.sum atoms terms' lane = coefficient lane * atoms atom + Form.sum atoms terms lane := by
  have vanish {a : LaneWord} (h : (ofWords a).beq 0 = true) (lane : Fin 64) : a lane = 0 := by
    have := Nat.eq_of_beq_eq_true h
    rw [zero_words] at this
    exact congrFun (ofWords_inj this) lane
  induction terms with
  | nil =>
    change ∃ terms', (bif (ofWords coefficient).beq 0 then [] else [(atom, ofWords coefficient)]) = _ ∧ _
    cases zero : (ofWords coefficient).beq 0
    · exact ⟨[(atom, coefficient)], rfl, fun _ => rfl⟩
    · exact ⟨[], rfl, fun lane => by rw [vanish zero]; simp [Form.sum]⟩
  | cons head rest ih =>
    obtain ⟨atom', coefficient'⟩ := head
    change ∃ terms', insert atom _ ((atom', ofWords coefficient') :: Form.packed rest) = _ ∧ _
    unfold insert
    cases equal : atom.beq atom'
    · cases less : atom.blt atom'
      · obtain ⟨terms', same, sums⟩ := ih
        refine ⟨(atom', coefficient') :: terms', ?_, fun lane => ?_⟩
        · rw [Bool.cond_false, Bool.cond_false, same]; rfl
        · change _ * _ + Form.sum atoms terms' lane = _ + (_ * _ + Form.sum atoms rest lane)
          rw [sums]; ring
      · rw [Bool.cond_false, Bool.cond_true]
        cases zero : (ofWords coefficient).beq 0
        · exact ⟨(atom, coefficient) :: (atom', coefficient') :: rest, rfl, fun _ => rfl⟩
        · exact ⟨(atom', coefficient') :: rest, rfl, fun lane => by rw [vanish zero]; simp⟩
    · obtain rfl := Nat.eq_of_beq_eq_true equal
      rw [Bool.cond_true, add_words]
      have both (lane : Fin 64) : coefficient lane * atoms atom +
          Form.sum atoms ((atom, coefficient') :: rest) lane =
          (coefficient lane + coefficient' lane) * atoms atom + Form.sum atoms rest lane := by
        change _ + (_ * _ + Form.sum atoms rest lane) = _
        ring
      cases zero : (ofWords fun lane => coefficient lane + coefficient' lane).beq 0
      · exact ⟨(atom, fun lane => coefficient lane + coefficient' lane) :: rest, rfl, fun lane =>
          (both lane).symm⟩
      · exact ⟨rest, rfl, fun lane => by rw [both, vanish zero lane]; simp⟩

theorem insert_all (f : LaneWord → LaneWord) (g : Nat → Nat) (same : ∀ a, g (ofWords a) = ofWords (f a))
    (terms start : List (Nat × LaneWord)) :
    ∃ terms', (Form.packed terms).foldr (fun term rest => insert term.1 (g term.2) rest)
        (Form.packed start) = Form.packed terms' ∧
      ∀ lane, Form.sum atoms terms' lane =
        Form.sum atoms (terms.map fun term => (term.1, f term.2)) lane + Form.sum atoms start lane := by
  induction terms with
  | nil => exact ⟨start, rfl, fun _ => (BitVec.zero_add _).symm⟩
  | cons head rest ih =>
    obtain ⟨before, packs, sums⟩ := ih
    obtain ⟨terms', packs', sums'⟩ := insert_form (atoms := atoms) head.1 (f head.2) before
    refine ⟨terms', ?_, fun lane => ?_⟩
    · change insert head.1 (g (ofWords head.2)) (List.foldr _ _ (Form.packed rest)) = _
      rw [packs, same, packs']
    · rw [sums', sums]
      change _ = _ * _ + Form.sum atoms (rest.map fun term => (term.1, f term.2)) lane + _
      ring

theorem add_stands {x y : Wide} {a b : LaneWord} (first : Stands atoms x a) (second : Stands atoms y b) :
    Stands atoms (x.add y) fun lane => a lane + b lane := by
  obtain ⟨⟨c, terms⟩, sameC, sameT, each⟩ := first
  obtain ⟨⟨c', terms'⟩, sameC', sameT', each'⟩ := second
  obtain ⟨sum, packs, sums⟩ := insert_all (atoms := atoms) id id (fun _ => rfl) terms terms'
  refine ⟨⟨fun lane => c lane + c' lane, sum⟩, ?_, ?_, fun lane => ?_⟩
  · change Lanes.add x.constant y.constant = _
    rw [sameC, sameC', add_words]
  · change List.foldr _ y.terms x.terms = _
    rw [sameT, sameT']; exact packs
  · change a lane + b lane = Form.sum atoms sum lane + (c lane + c' lane)
    rw [each, each', sums]
    simp only [id_eq, Prod.mk.eta, List.map_id']
    ring

theorem sum_scaled (terms : List (Nat × LaneWord)) (factor : LaneWord) (lane : Fin 64) :
    Form.sum atoms (terms.map fun term => (term.1, fun k => term.2 k * factor k)) lane =
      Form.sum atoms terms lane * factor lane := by
  induction terms with
  | nil => simp [Form.sum]
  | cons head rest ih =>
    change _ * _ * _ + Form.sum atoms (rest.map _) lane = (_ * _ + Form.sum atoms rest lane) * _
    rw [ih]; ring

theorem scale_stands {x : Wide} {a : LaneWord} (factor : LaneWord) (first : Stands atoms x a) :
    Stands atoms (x.scale (ofWords factor)) fun lane => a lane * factor lane := by
  obtain ⟨⟨c, terms⟩, sameC, sameT, each⟩ := first
  obtain ⟨sum, packs, sums⟩ := insert_all (atoms := atoms) (fun a k => a k * factor k)
    (fun a => Lanes.mul a (ofWords factor)) (fun a => mul_words a factor) terms []
  refine ⟨⟨fun lane => c lane * factor lane, sum⟩, ?_, ?_, fun lane => ?_⟩
  · change Lanes.mul x.constant _ = _
    rw [sameC, mul_words]
  · change List.foldr _ [] x.terms = _
    rw [sameT]; exact packs
  · change a lane * factor lane = Form.sum atoms sum lane + c lane * factor lane
    rw [each, sums, sum_scaled]
    change _ = _ + 0 + _
    ring

theorem sub_stands {x y : Wide} {a b : LaneWord} (first : Stands atoms x a) (second : Stands atoms y b) :
    Stands atoms (x.sub y) fun lane => a lane - b lane := by
  have := add_stands first (scale_stands (fun _ => 0xffffffff) second)
  rw [← full_words] at this
  have minus : (0xffffffff : Word) = -1 := by decide
  have words : (fun lane => a lane - b lane) = fun lane => a lane + b lane * 0xffffffff := by
    funext lane; rw [minus]; ring
  rw [words]; exact this

theorem atom_stands (atom : Nat) (coefficient : LaneWord) :
    Stands atoms ⟨0, [(atom, ofWords coefficient)]⟩ fun lane => coefficient lane * atoms atom :=
  ⟨⟨fun _ => 0, [(atom, coefficient)]⟩, zero_words, rfl, fun lane => by
    change _ = _ * _ + 0 + 0
    ring⟩

theorem timesAtom_stands {product : Nat → Nat → Option Nat}
    (products : ∀ a b c, product a b = some c → atoms a * atoms b = atoms c) {atom : Nat} {x z : Wide}
    {a : LaneWord} (first : Stands atoms x a) (h : x.timesAtom product atom = some z) :
    Stands atoms z fun lane => atoms atom * a lane := by
  obtain ⟨⟨c, terms⟩, sameC, sameT, each⟩ := first
  have all : ∀ (terms : List (Nat × LaneWord)) (z : Wide), (Form.packed terms).foldr
      (fun term rest => rest.bind fun rest => (product atom term.1).map fun both =>
        add ⟨0, [(both, term.2)]⟩ rest) (some ⟨0, insert atom x.constant []⟩) = some z →
      Stands atoms z fun lane => atoms atom * (Form.sum atoms terms lane + c lane) := by
    intro terms
    induction terms with
    | nil =>
      intro z h
      cases h
      obtain ⟨terms', packs, sums⟩ := insert_form (atoms := atoms) atom c []
      refine ⟨⟨fun _ => 0, terms'⟩, zero_words, ?_, fun lane => ?_⟩
      · rw [sameC]; exact packs
      · change atoms atom * (0 + c lane) = Form.sum atoms terms' lane + 0
        rw [sums]; change _ = _ * _ + 0 + 0; ring
    | cons head rest ih =>
      intro z h
      obtain ⟨part, before, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨both, found, rfl⟩ := Option.map_eq_some_iff.mp h
      convert add_stands (atom_stands both head.2) (ih part before) using 2 with lane
      rw [← products _ _ _ found]
      change _ * (_ * _ + Form.sum atoms rest lane + _) = _
      ring
  unfold timesAtom at h
  rw [sameT] at h
  convert all terms z h using 2 with lane
  rw [each]

theorem expand_stands {product : Nat → Nat → Option Nat}
    (products : ∀ a b c, product a b = some c → atoms a * atoms b = atoms c) {x y z : Wide}
    {a b : LaneWord} (first : Stands atoms x a) (second : Stands atoms y b)
    (h : x.expand product y = some z) : Stands atoms z fun lane => a lane * b lane := by
  obtain ⟨⟨c, terms⟩, sameC, sameT, each⟩ := first
  have all : ∀ (terms : List (Nat × LaneWord)) (z : Wide), (Form.packed terms).foldr
      (fun term rest => rest.bind fun rest => (y.timesAtom product term.1).map fun part =>
        add (part.scale term.2) rest) (some (y.scale x.constant)) = some z →
      Stands atoms z fun lane => (Form.sum atoms terms lane + c lane) * b lane := by
    intro terms
    induction terms with
    | nil =>
      intro z h
      cases h
      rw [sameC]
      convert scale_stands c second using 2 with lane
      change (0 + _) * _ = _
      ring
    | cons head rest ih =>
      intro z h
      obtain ⟨part, before, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨times, found, rfl⟩ := Option.map_eq_some_iff.mp h
      convert add_stands (scale_stands head.2 (timesAtom_stands products second found))
        (ih part before) using 2 with lane
      change (_ * _ + Form.sum atoms rest lane + _) * _ = _
      ring
  unfold expand at h
  rw [sameT] at h
  convert all terms z h using 2 with lane
  rw [each]

theorem broadcast_stands {x : Wide} {a : LaneWord} (lane : Fin 64) (first : Stands atoms x a) :
    Stands atoms (x.broadcast lane) fun _ => a lane := by
  obtain ⟨⟨c, terms⟩, sameC, sameT, each⟩ := first
  refine ⟨⟨fun _ => c lane, terms.map fun term => (term.1, fun _ => term.2 lane)⟩, ?_, ?_, fun k => ?_⟩
  · change Lanes.lane x.constant lane * ones = _
    rw [sameC, lane_words]
  · change x.terms.map _ = _
    rw [sameT]
    unfold Form.packed
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun term _ => by
      change (term.1, _) = (term.1, _); rw [lane_words]
  · rw [each]
    congr 1
    unfold Form.sum
    rw [List.foldr_map]

theorem mask_stands {x : Wide} {a : LaneWord} (on : Fin 64 → Bool) (first : Stands atoms x a) :
    Stands atoms (x.mask (ofWords fun lane => if on lane then 0xffffffff else 0)) fun lane =>
      if on lane then a lane else 0 := by
  obtain ⟨⟨c, terms⟩, sameC, sameT, each⟩ := first
  have keep (word : Word) (lane : Fin 64) :
      word &&& (if on lane then 0xffffffff else 0) = word * if on lane then 1 else 0 := by
    cases on lane
    · simp
    · have : (0xffffffff : Word) = BitVec.allOnes 32 := rfl
      simp only [if_true, this, BitVec.and_allOnes, mul_one]
  obtain ⟨sum, packs, sums⟩ := insert_all (atoms := atoms)
    (fun a k => a k * if on k then 1 else 0)
    (fun a => a &&& ofWords fun lane => if on lane then 0xffffffff else 0)
    (fun a => by rw [and_eq]; congr 1; funext lane; exact keep _ _) terms []
  refine ⟨⟨fun lane => c lane * if on lane then 1 else 0, sum⟩, ?_, ?_, fun lane => ?_⟩
  · change x.constant &&& _ = _
    rw [sameC, and_eq]; congr 1; funext lane; exact keep _ _
  · change List.foldr _ [] x.terms = _
    rw [sameT]; exact packs
  · change _ = Form.sum atoms sum lane + c lane * _
    rw [sums, sum_scaled]
    change (if on lane then a lane else 0) = _ + 0 + _
    by_cases active : on lane = true
    · rw [ite_eq_left active, ite_eq_left active, each]; ring
    · rw [ite_eq_right active, ite_eq_right active]; ring

theorem same_stands (x : Affine) : Stands atoms (same x) fun _ => x.value atoms := by
  refine ⟨⟨fun _ => BitVec.ofNat 32 x.constant,
    x.terms.map fun term => (term.1, fun _ => BitVec.ofNat 32 term.2)⟩, each_words _, ?_, fun lane => ?_⟩
  · unfold same Form.packed
    rw [List.map_map]
    exact List.map_congr_left fun term _ => by change (term.1, _) = (term.1, _); rw [each_words]
  · obtain ⟨constant, terms⟩ := x
    unfold Form.sum
    rw [List.foldr_map]
    dsimp only
    induction terms with
    | nil => exact (BitVec.zero_add _).symm
    | cons head rest ih => rw [Affine.value_cons, ih, List.foldr_cons]; ring

theorem settle_eq {α : Type} (x : Wide) (next : Wide → α) : x.settle next = next x := by
  have all : ∀ (terms : List (Nat × Nat)) (next : List (Nat × Nat) → α),
      settle.settleTerms terms next = next terms := by
    intro terms
    induction terms with
    | nil => intro next; rfl
    | cons head rest ih =>
      intro next
      obtain ⟨atom, coefficient⟩ := head
      unfold settle.settleTerms
      rw [force_eq, force_eq, ih]
  unfold settle
  rw [force_eq, all]

theorem orConstant_stands {x z : Wide} {a c : LaneWord} (first : Stands atoms x a)
    (h : x.orConstant (ofWords c) = some z) : Stands atoms z fun lane => a lane ||| c lane := by
  obtain ⟨⟨k, terms⟩, sameC, sameT, each⟩ := first
  dsimp only at sameC sameT each
  unfold orConstant at h
  dsimp only at h
  cases fits : (List.range 32).any fun bits =>
      (ofWords c &&& (full - (2 ^ bits - 1) * ones)).beq 0 &&
        x.terms.all fun term => (term.2 &&& (2 ^ bits - 1) * ones).beq 0 with
  | false => rw [fits] at h; cases h
  | true =>
  rw [fits] at h
  cases h
  obtain ⟨bits, member, fits⟩ := List.any_eq_true.mp fits
  have within := List.mem_range.mp member
  simp only [Bool.and_eq_true] at fits
  obtain ⟨smallC, aligned⟩ := fits
  have bound : 2 ^ bits ≤ 2 ^ 31 := Nat.pow_le_pow_right two_pos (by omega)
  have positive := Nat.two_pow_pos bits
  have lowWords : (2 ^ bits - 1) * ones = ofWords fun _ => BitVec.ofNat 32 (2 ^ bits - 1) :=
    Footprint.ofWords_uniform (by omega) fun _ => by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have highWords : full - (2 ^ bits - 1) * ones = ofWords fun _ => BitVec.ofNat 32 (2 ^ 32 - 2 ^ bits) := by
    have : full - (2 ^ bits - 1) * ones = (2 ^ 32 - 2 ^ bits) * ones := by
      have whole : full = (2 ^ 32 - 1) * ones := by unfold full; rfl
      rw [whole, ← Nat.sub_mul]; congr 1; omega
    rw [this]
    exact Footprint.ofWords_uniform (by omega) fun _ => by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have lowBits (word : Word) : (word &&& BitVec.ofNat 32 (2 ^ bits - 1)).toNat = word.toNat % 2 ^ bits := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.and_two_pow_sub_one_eq_mod]
  have small {word : LaneWord}
      (zero : (ofWords word &&& (full - (2 ^ bits - 1) * ones)).beq 0 = true) (lane : Fin 64) :
      (word lane).toNat < 2 ^ bits := by
    have zero := Nat.eq_of_beq_eq_true zero
    rw [highWords, and_eq, zero_words] at zero
    have zero : word lane &&& BitVec.ofNat 32 (2 ^ 32 - 2 ^ bits) = 0 := congrFun (ofWords_inj zero) lane
    have split : BitVec.ofNat 32 (2 ^ 32 - 2 ^ bits) = ~~~ BitVec.ofNat 32 (2 ^ bits - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have same : word lane &&& BitVec.ofNat 32 (2 ^ bits - 1) = word lane := by
      rw [split] at zero
      apply BitVec.eq_of_getLsbD_eq
      intro i inside
      have := congrArg (·.getLsbD i) zero
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, inside, decide_true, Bool.true_and] at this
      rw [BitVec.getLsbD_and]
      revert this
      cases (word lane).getLsbD i <;> cases (BitVec.ofNat 32 (2 ^ bits - 1)).getLsbD i <;> simp
    rw [← same, lowBits]
    exact Nat.mod_lt _ positive
  refine ⟨⟨fun lane => k lane ||| c lane, terms⟩, ?_, sameT, fun lane => ?_⟩
  · change x.constant ||| ofWords c = _
    rw [sameC, or_eq]
  change a lane ||| c lane = _ + (k lane ||| c lane)
  rw [each]
  have multiple : ∃ word : Word, Form.sum atoms terms lane = BitVec.ofNat 32 (2 ^ bits) * word := by
    rw [sameT] at aligned
    clear sameT each
    induction terms with
    | nil => exact ⟨0, by simp [Form.sum]⟩
    | cons head rest ih =>
      unfold Form.packed at aligned
      rw [List.map_cons, List.all_cons, Bool.and_eq_true] at aligned
      obtain ⟨word, same⟩ := ih aligned.2
      have zero := Nat.eq_of_beq_eq_true aligned.1
      rw [lowWords, and_eq, zero_words] at zero
      have zero : head.2 lane &&& BitVec.ofNat 32 (2 ^ bits - 1) = 0 := congrFun (ofWords_inj zero) lane
      have zero := congrArg BitVec.toNat zero
      rw [lowBits] at zero
      have split : head.2 lane = BitVec.ofNat 32 (2 ^ bits) * BitVec.ofNat 32 ((head.2 lane).toNat / 2 ^ bits) := by
        rw [← BitVec.ofNat_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero zero), BitVec.ofNat_toNat,
          BitVec.setWidth_eq]
      refine ⟨BitVec.ofNat 32 ((head.2 lane).toNat / 2 ^ bits) * atoms head.1 + word, ?_⟩
      change head.2 lane * _ + Form.sum atoms rest lane = _
      rw [same, mul_add, ← mul_assoc, ← split]
  obtain ⟨word, same⟩ := multiple
  have number (value : Word) : value = BitVec.ofNat 32 value.toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have parts : k lane = BitVec.ofNat 32 (2 ^ bits) * BitVec.ofNat 32 ((k lane).toNat / 2 ^ bits) +
      BitVec.ofNat 32 ((k lane).toNat % 2 ^ bits) := by
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.div_add_mod, ← number]
  -- below the lowest bit of the multiples, `|||` is the one of the small numbers
  have joined (multiple : Word) : (BitVec.ofNat 32 (2 ^ bits) * multiple +
      BitVec.ofNat 32 ((k lane).toNat % 2 ^ bits)) ||| c lane =
        BitVec.ofNat 32 (2 ^ bits) * multiple +
          BitVec.ofNat 32 ((k lane).toNat % 2 ^ bits ||| (c lane).toNat) := by
    have below := Nat.mod_lt (k lane).toNat positive
    rw [← Affine.or_eq_add below, ← Affine.or_eq_add (Nat.or_lt_two_pow below (small smallC lane)),
      BitVec.ofNat_or, ← number (c lane), BitVec.or_assoc]
  rw [same]
  conv_lhs => rw [parts, ← add_assoc, ← mul_add, joined]
  conv_rhs => rw [parts, joined]
  rw [mul_add, add_assoc]

theorem disjointOr_stands {x y z : Wide} {a b : LaneWord} (first : Stands atoms x a)
    (second : Stands atoms y b) (h : x.disjointOr y = some z) :
    Stands atoms z fun lane => a lane ||| b lane := by
  unfold disjointOr at h
  split at h
  · rw [constant_of_stands first] at h
    have words : (fun lane => a lane ||| b lane) = fun lane => b lane ||| a lane :=
      funext fun lane => BitVec.or_comm _ _
    rw [words]
    exact orConstant_stands second h
  · rw [constant_of_stands second] at h
    exact orConstant_stands first h
  · cases h

theorem compute_stands {product : Nat → Nat → Option Nat}
    (products : ∀ a b c, product a b = some c → atoms a * atoms b = atoms c) {op : LaneOp}
    {args : List Wide} {values : List LaneWord} {z : Wide} (each : List.Forall₂ (Stands atoms) args values)
    (h : compute product op args = some z) :
    Stands atoms z fun lane => op.eval (values.map (· lane)) := by
  unfold compute at h
  split at h
  · obtain _ | ⟨first, _ | ⟨second, _ | _⟩⟩ := each
    cases h; exact add_stands first second
  · obtain _ | ⟨first, _ | ⟨second, _ | _⟩⟩ := each
    cases h; exact sub_stands first second
  · obtain _ | ⟨first, _ | ⟨second, _ | _⟩⟩ := each
    exact expand_stands products first second h
  · obtain _ | ⟨first, _ | ⟨second, _ | _⟩⟩ := each
    rename_i a b
    cases h
    rw [constant_of_stands second, ones_words]
    have := shift_expected.1 (fun _ => 1) b
    rw [this]
    have words : (fun lane => (LaneOp.bin .shl).eval ([a, b].map (· lane))) =
        fun lane => a lane * BinOp.shl.eval 1 (b lane) := by
      funext lane
      change a lane <<< ((b lane).toNat % 32) = a lane * (1 <<< ((b lane).toNat % 32))
      rw [BitVec.shiftLeft_eq_mul_twoPow]
      congr 1
    rw [words]
    exact scale_stands _ first
  · obtain _ | ⟨first, _ | ⟨second, _ | _⟩⟩ := each
    exact disjointOr_stands first second h
  · obtain _ | ⟨first, _ | ⟨second, _ | _⟩⟩ := each
    exact disjointOr_stands first second h
  · obtain _ | ⟨first, _ | ⟨second, _ | _⟩⟩ := each
    rename_i shift _ _ a b
    cases h
    have words : (fun lane => (LaneOp.sop2 (.lshlAddU32 shift)).eval ([a, b].map (· lane))) =
        fun lane => a lane * BitVec.ofNat 32 (2 ^ shift) + b lane := by
      funext lane
      change a lane <<< shift + b lane = _
      rw [BitVec.shiftLeft_eq_mul_twoPow]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_twoPow]
    rw [words]
    have := scale_stands (fun _ => BitVec.ofNat 32 (2 ^ shift)) first
    rw [← each_words] at this
    exact add_stands this second
  · cases h

theorem constants_words : ∀ {args : List Wide} {values : List LaneWord} {numbers : List Nat},
    List.Forall₂ (Stands atoms) args values → constants? args = some numbers →
      numbers = values.map ofWords
  | _, _, _, .nil, h => by cases h; rfl
  | _, _, _, .cons (a := x) first rest, h => by
    unfold constants? at h
    split at h
    · rename_i same; cases same
    · rename_i same
      cases same
      obtain ⟨numbers, found, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [constants_words rest found, constant_of_stands first]; rfl
    · cases h

/-- What a computed form says about a node. -/
def Knows (atoms : Nat → Word) (form : Option Wide) (value : LaneWord) : Prop :=
  ∀ x, form = some x → Stands atoms x value

variable {env : Env} {G : Graph} {uniform : Uniform}

theorem chosen_words (on : Fin 64 → Bool) :
    chosen (ofWords fun lane => flag (on lane)) = ofWords fun lane => if on lane then 0xffffffff else 0 := by
  have scaled := scale_eq (fun lane => flag (on lane)) (factor := 2 ^ 32 - 1) (by decide)
  have products := pack_scale (nat fun lane => flag (on lane)) (2 ^ 32 - 1) 64
  unfold chosen
  rw [ofWords_eq, products]
  exact pack_eq fun lane => by rw [nat_fin]; cases on lane <;> rfl

/-- A side is known if some lane takes it. -/
theorem choose_knows {x y : Option Wide} {condition a b : LaneWord} (first : Knows atoms x a)
    (second : Knows atoms y b) : Knows atoms (choose (ofWords condition) x y)
      fun lane => if condition lane = 0 then b lane else a lane := by
  intro z h
  unfold choose at h
  have on : nonzero (ofWords condition) = ofWords fun lane => flag (condition lane != 0) := nonzero_eq condition
  dsimp only at h
  cases all : (nonzero (ofWords condition)).beq ones with
  | true =>
    rw [all] at h
    have same : (fun lane => if condition lane = 0 then b lane else a lane) = a :=
      funext fun lane => ite_eq_right (Footprint.nonzero_ones all lane)
    rw [same]; exact first z h
  | false =>
  cases none : (nonzero (ofWords condition)).beq 0 with
  | true =>
    rw [all, none] at h
    have same : (fun lane => if condition lane = 0 then b lane else a lane) = b := by
      funext lane
      refine ite_eq_left ?_
      by_contra other
      have here := congrArg (Lanes.lane · lane) (on.symm.trans (Nat.eq_of_beq_eq_true none))
      rw [read_expected, show (condition lane != 0) = true by simpa using other] at here
      simp [flag, Lanes.lane] at here
    rw [same]; exact second z h
  | false =>
    rw [all, none] at h
    obtain ⟨u, rfl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
    have others : ones ^^^ nonzero (ofWords condition) = ofWords fun lane => flag (!(condition lane != 0)) := by
      rw [on, ones_words, xor_eq]
      congr 1; funext lane
      cases condition lane != 0 <;> decide
    rw [others, on, chosen_words, chosen_words]
    have := add_stands (mask_stands (fun lane => condition lane != 0) (first u rfl))
      (mask_stands (fun lane => !(condition lane != 0)) (second v rfl))
    refine Eq.mp (congrArg (Stands atoms _) (funext fun lane => ?_)) this
    by_cases zero : condition lane = 0
    · rw [ite_eq_left zero, show (condition lane != 0) = false by simpa using zero]; simp
    · rw [ite_eq_right zero, show (condition lane != 0) = true by simpa using zero]; simp

theorem node_knows (wf : G.Wf)
    (nodes : ∀ id x, uniform.node id = some x → ∀ lane, G.value env id lane = x.value atoms)
    (product : ∀ a b c, uniform.product a b = some c → atoms a * atoms b = atoms c) {id : Id} {node : Node}
    (found : G.get id = some node)
    (item : node.op = .vgpr 0 → ∀ lane : Fin 64, (env.regs.vgpr 0)[lane] = BitVec.ofNat 32 (uniform.item + lane))
    {args : List (Option Wide)}
    (each : List.Forall₂ (Knows atoms) args (node.args.map (G.value env))) :
    Knows atoms (Wide.node uniform id node args) (G.value env id) := by
  intro x h
  unfold Wide.node at h
  split at h
  · rename_i form known
    cases h
    have words : G.value env id = fun _ => form.value atoms := funext fun lane => nodes _ _ known lane
    rw [words]; exact same_stands form
  split at h
  · rename_i condition u v operation
    generalize operands : node.args.map (G.value env) = values at each
    obtain _ | ⟨first, _ | ⟨second, _ | ⟨third, _ | _⟩⟩⟩ := each
    rw [Graph.value_of_get env wf found, operands, operation]
    obtain rfl := constant_of_stands (first _ rfl)
    exact choose_knows second third x h
  · rename_i u v w _ operation
    generalize operands : node.args.map (G.value env) = values at each
    obtain _ | ⟨first, _ | ⟨second, _ | ⟨third, _ | ⟨_, _ | _⟩⟩⟩⟩ := each
    rw [Graph.value_of_get env wf found, operands, operation]
    obtain ⟨both, expanded, rfl⟩ := Option.map_eq_some_iff.mp h
    refine Eq.mp (congrArg (Stands atoms _) (funext fun lane => ?_))
      (add_stands (expand_stands product (first _ rfl) (second _ rfl) expanded) (third _ rfl))
    exact (mad_low _ _ _ _).symm
  split at h
  · cases h
  rename_i different other _ forms all
  clear different other
  have each : List.Forall₂ (Stands atoms) forms (node.args.map (G.value env)) := by
    generalize node.args.map (G.value env) = values at each
    clear h found
    induction each generalizing forms with
    | nil => simp at all; subst all; exact .nil
    | cons first _ ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at all
      obtain ⟨form, known, rest, all, rfl⟩ := all
      exact .cons (first _ known) (ih _ all)
  rw [Graph.value_of_get env wf found]
  split at h
  · rename_i numbers constant
    cases h
    cases pure : Footprint.pure node.op with
    | false => rw [pure] at constant; cases constant
    | true =>
      rw [pure] at constant
      rw [constants_words each constant, Footprint.compute_eq pure env]
      exact constant_stands _
  · split at h
    · rename_i same _
      cases h
      generalize node.args.map (G.value env) = values at each
      cases each
      rw [same]
      have words : (items uniform.item).constant = ofWords fun lane => (env.regs.vgpr 0)[lane] := by
        unfold items
        exact pack_eq fun lane => by rw [item same, BitVec.toNat_ofNat]
      have form : items uniform.item = ⟨ofWords fun lane => (env.regs.vgpr 0)[lane], []⟩ := by
        rw [← words]; rfl
      rw [form]
      exact constant_stands _
    · rename_i lane _ same _
      cases h
      generalize node.args.map (G.value env) = values at each
      obtain _ | ⟨first, _ | _⟩ := each
      rw [same]
      exact broadcast_stands lane first
    · rename_i op _ same _
      rw [same]
      exact compute_stands product each h
    · cases h

theorem record_eq (index : Nat) (value : Option Wide) (next : Log (Option Wide) → Log (Option Wide))
    (log : Log (Option Wide)) : record index value next log = next (log.push index value) := by
  cases value
  · rfl
  · exact settle_eq _ fun value => next (log.push index (some value))

/-- An entry has no effect on the lookup of a larger index. -/
theorem get_push_above {α : Type} (index : Nat) (value : α) (log : Log α) {key : Nat} (above : index < key) :
    (log.push index value).get key = none ∨ (log.push index value).get key = log.get key := by
  have single : ∀ log : Log α, (Log.tree 1 index (.leaf index value) log).get key = none := by
    intro log
    have first : index.ble key = true := by simpa using Nat.le_of_lt above
    have second : key.beq index = false := by rw [Bool.eq_false_iff]; simpa using Nat.ne_of_gt above
    simp [Log.get_tree, LogTree.get_leaf, first, second]
  unfold Log.push
  split
  · rename_i size low first size' low' second rest
    cases merge : size.beq size' && (low.ble index && low'.ble low)
    · exact .inl (single _)
    · simp only [Bool.and_eq_true, Nat.ble_eq] at merge
      obtain ⟨-, below, order⟩ := merge
      have h1 : low.ble key = true := by simp; omega
      have h2 : low'.ble key = true := by simp; omega
      have h3 : key.beq index = false := by rw [Bool.eq_false_iff]; simpa using Nat.ne_of_gt above
      exact .inr (by simp [force_eq, Log.get_tree, LogTree.get_node, h1, h2, h3])
  · exact .inl (single _)

/-- What a table of forms says about the nodes. -/
def Known? (atoms : Nat → Word) (env : Env) (G : Graph) (log : Log (Option Wide)) : Prop :=
  ∀ id, Knows atoms (log.get id).join (G.value env id)

/-- A table of forms is right if each form follows from those of the operands. -/
theorem tabulate_known {form : Nat → Node → List (Option Wide) → Option Wide}
    (each : ∀ (id : Id) (node : Node) (args : List (Option Wide)), G.get id = some node →
      List.Forall₂ (Knows atoms) args (node.args.map (G.value env)) → Knows atoms (form id node args) (G.value env id)) :
    Known? atoms env G (G.tabulate form) := by
  have all : ∀ (rest start : Nat) (log : Log (Option Wide)), Known? atoms env G log →
      Known? atoms env G ((List.range' start rest).foldr (fun index next log =>
        record index ((G.get index).bind fun node =>
          form index node (node.args.map fun arg => (log.get arg).join)) next log)
            (fun log => log) log) := by
    intro rest
    induction rest with
    | zero => intro start log known; exact known
    | succ rest ih =>
      intro start log known
      rw [List.range'_succ, List.foldr_cons, record_eq]
      refine ih (start + 1) _ fun index => ?_
      by_cases above : start < index
      · rcases get_push_above start _ log above with none | same
        · rw [none]; intro x h; cases h
        · rw [same]; exact known index
      rw [Log.get_push _ _ _ _ (by omega)]
      by_cases last : index = start
      · subst last
        rw [ite_eq_left rfl]
        cases found : G.get index with
        | none => intro x h; cases h
        | some node =>
          refine each index node _ found (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_))
          exact List.forall₂_same.mpr fun arg _ => known arg
      · rw [ite_eq_right last]; exact known index
  rw [Graph.tabulate, List.range_eq_range']
  exact all G.size 0 .empty fun _ x h => by cases h

theorem wides_known (wf : G.Wf) (holds : uniform.Holds atoms G env) :
    Known? atoms env G (G.wides uniform) :=
  tabulate_known fun _ _ _ found each =>
    node_knows wf holds.node holds.product found (fun _ => holds.item) each

end Wide

end AMDGPU.Symbolic
