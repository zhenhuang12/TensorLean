import AMDGPU.Symbolic.MetaTheory.Wide

/-! The guards and the masked offsets of a whole wave have the values of the nodes in every lane. -/

namespace AMDGPU.Symbolic

open Lanes Wide

attribute [local irreducible] ones full ofWords pack

variable {atoms : Nat → Word} {env : Env} {G : Graph}

namespace WideGuard

/-- `guard` holds in the lanes where `holds` is true. -/
def Stands (atoms : Nat → Word) (guard : WideGuard) (holds : Fin 64 → Bool) : Prop :=
  ∃ on : Fin 64 → Bool, guard.on = ofWords (fun lane => flag (on lane)) ∧
    match guard.test with
    | none => ∀ lane, holds lane = on lane
    | some (x, y) => ∃ a b, Wide.Stands atoms x a ∧ Wide.Stands atoms y b ∧
      ∀ lane, holds lane = (on lane && (a lane).slt (b lane))

theorem lower_words : chosen lower = ofWords fun lane =>
    if decide (lane.val < 32) then 0xffffffff else 0 := by decide +kernel

theorem upper_words : chosen (ones - lower) = ofWords fun lane =>
    if !decide (lane.val < 32) then 0xffffffff else 0 := by decide +kernel

theorem halves_stands {x y : Wide} {a b : LaneWord} (first : Wide.Stands atoms x a)
    (second : Wide.Stands atoms y b) :
    Wide.Stands atoms (halves x y) fun lane => if lane.val < 32 then a lane else b lane := by
  have := add_stands (mask_stands (fun lane => decide (lane.val < 32)) first)
    (mask_stands (fun lane => !decide (lane.val < 32)) second)
  rw [← lower_words, ← upper_words] at this
  have words : (fun lane : Fin 64 => if lane.val < 32 then a lane else b lane) = fun lane =>
      (if decide (lane.val < 32) = true then a lane else 0) +
        if (!decide (lane.val < 32)) = true then b lane else 0 := by
    funext lane
    by_cases low : lane.val < 32 <;> simp [low]
  rw [words]; exact this

theorem join_stands {x y z : WideGuard} {a b : Fin 64 → Bool} (first : Stands atoms x a)
    (second : Stands atoms y b) (h : x.join y = some z) :
    Stands atoms z fun lane => if lane.val < 32 then a lane else b lane := by
  obtain ⟨on, sameOn, first⟩ := first
  obtain ⟨on', sameOn', second⟩ := second
  have both : (x.on &&& chosen lower) ||| (y.on &&& chosen (ones - lower)) =
      ofWords fun lane => flag (if lane.val < 32 then on lane else on' lane) := by
    rw [sameOn, sameOn', lower_words, upper_words, and_eq, and_eq, or_eq]
    congr 1; funext lane
    by_cases low : lane.val < 32 <;> simp only [low, decide_true, decide_false, Bool.not_true, Bool.not_false,
      if_true, if_false, Bool.false_eq_true]
    · cases on lane <;> cases on' lane <;> decide
    · cases on lane <;> cases on' lane <;> decide
  unfold join at h
  dsimp only at h
  split at h
  · rename_i none none'
    cases h
    rw [none] at first; rw [none'] at second
    refine ⟨_, both, fun lane => ?_⟩
    dsimp only at first second ⊢
    rw [first, second]
  · rename_i some some'
    cases h
    rw [some] at first; rw [some'] at second
    obtain ⟨p, q, standsP, standsQ, first⟩ := first
    obtain ⟨p', q', standsP', standsQ', second⟩ := second
    refine ⟨_, both, _, _, halves_stands standsP standsP', halves_stands standsQ standsQ', fun lane => ?_⟩
    dsimp only
    split
    · exact first lane
    · exact second lane
  · cases h

theorem and_stands {x y z : WideGuard} {a b : Fin 64 → Bool} (first : Stands atoms x a)
    (second : Stands atoms y b) (h : x.and y = some z) : Stands atoms z fun lane => a lane && b lane := by
  obtain ⟨on, sameOn, first⟩ := first
  obtain ⟨on', sameOn', second⟩ := second
  have both : x.on &&& y.on = ofWords fun lane => flag (on lane && on' lane) := by
    rw [sameOn, sameOn', and_eq]
    congr 1; funext lane
    cases on lane <;> cases on' lane <;> decide
  unfold WideGuard.and at h
  split at h
  · rename_i none
    cases h
    rw [none] at first
    refine ⟨_, both, ?_⟩
    dsimp only
    split
    · rename_i none'
      rw [none'] at second
      exact fun lane => by rw [first, second]
    · rename_i p q some
      rw [some] at second
      obtain ⟨p', q', standsP, standsQ, second⟩ := second
      exact ⟨p', q', standsP, standsQ, fun lane => by rw [first, second, Bool.and_assoc]⟩
  · rename_i none _
    cases h
    rw [none] at second
    refine ⟨_, both, ?_⟩
    dsimp only
    split
    · rename_i none'
      rw [none'] at first
      exact fun lane => by rw [first, second]
    · rename_i p q some
      rw [some] at first
      obtain ⟨p', q', standsP, standsQ, first⟩ := first
      refine ⟨p', q', standsP, standsQ, fun lane => ?_⟩
      rw [first, second]
      cases on lane <;> cases on' lane <;> cases (p' lane).slt (q' lane) <;> rfl
  · cases h

theorem broadcast_stands {x : WideGuard} {a : Fin 64 → Bool} (lane : Fin 64) (first : Stands atoms x a) :
    Stands atoms (x.broadcast lane) fun _ => a lane := by
  obtain ⟨on, sameOn, first⟩ := first
  refine ⟨fun _ => on lane, ?_, ?_⟩
  · change Lanes.lane x.on lane * ones = _
    rw [sameOn, lane_words]
  · unfold broadcast
    dsimp only
    cases test : x.test with
    | none => rw [test] at first; exact fun _ => first lane
    | some both =>
      rw [test] at first
      obtain ⟨p, q, standsP, standsQ, first⟩ := first
      exact ⟨_, _, Wide.broadcast_stands lane standsP, Wide.broadcast_stands lane standsQ,
        fun _ => first lane⟩

end WideGuard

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

theorem Graph.half_sound (wf : G.Wf) {id condition : Id} {source : Option (Fin 64)}
    (h : G.half id = some (source, condition)) (lane : Fin 64) :
    G.value env id lane =
      if G.value env condition (source.getD lane) = 0 then 0 else 0xffffffff := by
  have inner : ∀ (k : Option (Fin 64)) (id : Id), (match G.get id with
      | some ⟨.lanes .select, [condition, ones, zeros]⟩ =>
        match G.get ones, G.get zeros with
        | some ⟨.const 0xffffffff, []⟩, some ⟨.const 0, []⟩ => some (k, condition)
        | _, _ => none
      | _ => none) = some (source, condition) → k = source ∧ ∀ lane,
      G.value env id lane = if G.value env condition lane = 0 then 0 else 0xffffffff := by
    intro k id h
    split at h
    · rename_i c ones zeros found
      split at h
      · rename_i one zero
        cases h
        refine ⟨rfl, fun lane => ?_⟩
        rw [value_of_get env wf found]
        change (if G.value env condition lane = 0 then G.value env zeros lane
          else G.value env ones lane) = _
        rw [value_of_get env wf one, value_of_get env wf zero]
        rfl
      · cases h
    · cases h
  unfold Graph.half at h
  split at h
  rename_i k id' found
  split at found
  · rename_i s a outer
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj found
    obtain ⟨rfl, each⟩ := inner _ _ h
    rw [value_of_get env wf outer]
    exact each s
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj found
    obtain ⟨rfl, each⟩ := inner _ _ h
    exact each lane

theorem Graph.wideGuard_sound (wf : G.Wf) {log : Log (Option Wide)} (known : Known? atoms env G log) :
    ∀ (fuel : Nat) (id : Id) (guard : WideGuard), G.wideGuard log fuel id = some guard →
      ∃ holds, guard.Stands atoms holds ∧ ∀ lane, G.value env id lane = flag (holds lane) := by
  intro fuel
  induction fuel with
  | zero => intro id guard h; cases h
  | succ fuel ih =>
  intro id guard h
  unfold Graph.wideGuard at h
  have side : ∀ (id : Id) (guard : WideGuard), ((G.half id).bind fun half =>
      (G.wideGuard log fuel half.2).map fun guard =>
        match half.1 with
        | some lane => guard.broadcast lane
        | none => guard) = some guard → ∃ holds, guard.Stands atoms holds ∧
          ∀ lane, G.value env id lane = if holds lane then 0xffffffff else 0 := by
    intro id guard h
    obtain ⟨⟨source, condition⟩, halved, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨holds, stands, value⟩ := ih _ _ found
    have words (lane : Fin 64) := Graph.half_sound (env := env) wf halved lane
    simp only [value] at words
    have bit : ∀ b : Bool, (if flag b = 0 then 0 else 0xffffffff : Word) = if b then 0xffffffff else 0 := by
      decide
    cases source with
    | none => exact ⟨holds, stands, fun lane => by rw [words, bit]; rfl⟩
    | some k => exact ⟨_, WideGuard.broadcast_stands k stands, fun lane => by rw [words, bit]; rfl⟩
  have less : ∀ (a b : Id) (guard : WideGuard), (((log.get a).join).bind fun x =>
      ((log.get b).join).map fun y => (⟨ones, some (x, y)⟩ : WideGuard)) = some guard →
      guard.Stands atoms fun lane => (G.value env a lane).slt (G.value env b lane) := by
    intro a b guard h
    obtain ⟨x, first, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, second, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨fun _ => true, ones_words, _, _, known _ _ first, known _ _ second, fun _ => (Bool.true_and _).symm⟩
  split at h
  · rename_i constant found
    have words := constant_of_stands (known _ _ found)
    cases bits : (constant &&& ones).beq constant with
    | false => rw [bits] at h; cases h
    | true =>
      rw [bits] at h
      cases h
      have bits := Nat.eq_of_beq_eq_true bits
      rw [words, ones_words, and_eq] at bits
      have small (lane : Fin 64) : G.value env id lane = flag (G.value env id lane != 0) := by
        have bit : G.value env id lane &&& 1 = G.value env id lane := congrFun (ofWords_inj bits) lane
        generalize G.value env id lane = word at bit
        have number := congrArg BitVec.toNat bit
        rw [BitVec.toNat_and] at number
        change word.toNat &&& 2 ^ 1 - 1 = _ at number
        rw [Nat.and_two_pow_sub_one_eq_mod] at number
        have cases' : word = 0 ∨ word = 1 := by
          rcases Nat.mod_two_eq_zero_or_one word.toNat with zero | one
          · exact .inl (BitVec.eq_of_toNat_eq (by rw [← number]; exact zero))
          · exact .inr (BitVec.eq_of_toNat_eq (by rw [← number]; exact one))
        rcases cases' with rfl | rfl <;> rfl
      refine ⟨fun lane => G.value env id lane != 0, ⟨_, ?_, fun _ => rfl⟩, small⟩
      rw [words]; exact congrArg ofWords (funext small)
  · cases h
  dsimp only at h
  split at h
  · rename_i a b found
    exact ⟨_, less _ _ _ h, fun lane => by rw [value_of_get env wf found]; rfl⟩
  · rename_i a b found
    exact ⟨_, less _ _ _ h, fun lane => by rw [value_of_get env wf found]; rfl⟩
  · rename_i b a found
    exact ⟨_, less _ _ _ h, fun lane => by rw [value_of_get env wf found]; rfl⟩
  · rename_i a b old found
    obtain ⟨holds, stands, value⟩ := ih _ _ h
    refine ⟨holds, stands, fun lane => ?_⟩
    rw [value_of_get env wf found]
    change flag (G.value env old lane != 0) = _
    rw [value]
    cases holds lane <;> rfl
  · rename_i low high found
    obtain ⟨x, first, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, second, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, standsA, valueA⟩ := side _ _ first
    obtain ⟨b, standsB, valueB⟩ := side _ _ second
    refine ⟨_, WideGuard.join_stands standsA standsB h, fun lane => ?_⟩
    rw [value_of_get env wf found]
    change flag (maskOf (G.value env low lane) (G.value env high lane))[lane] = _
    rw [laneBit_of_spread (holds := if lane.val < 32 then a lane else b lane) (by
      rw [valueA, valueB]; split <;> rfl)]
  · rename_i a b found
    obtain ⟨x, first, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, second, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, standsP, valueP⟩ := ih _ _ first
    obtain ⟨q, standsQ, valueQ⟩ := ih _ _ second
    refine ⟨_, WideGuard.and_stands standsP standsQ h, fun lane => ?_⟩
    rw [value_of_get env wf found]
    change G.value env a lane &&& G.value env b lane = _
    rw [valueP, valueQ]
    cases p lane <;> cases q lane <;> rfl
  · cases h

/-- Where the guard holds the node is the offset, and `outside` elsewhere. -/
structure WideMasked.Stands (atoms : Nat → Word) (masked : WideMasked) (value : LaneWord)
    (holds : Fin 64 → Bool) (offset outside : LaneWord) : Prop where
  guarded : masked.guard.Stands atoms holds
  linear : Wide.Stands atoms masked.offset offset
  constant : masked.outside = ofWords outside
  value : ∀ lane, value lane = if holds lane then offset lane else outside lane

theorem Graph.wideMasked_sound (wf : G.Wf) {log : Log (Option Wide)} (known : Known? atoms env G log)
    {fuel : Nat} {id : Id} {masked : WideMasked} (h : G.wideMasked log fuel id = some masked) :
    ∃ holds offset outside, masked.Stands atoms (G.value env id) holds offset outside := by
  unfold Graph.wideMasked at h
  split at h
  · rename_i condition a b found
    obtain ⟨guard, conditional, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨offset, form, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i outside constant
      cases h
      obtain ⟨holds, stands, value⟩ := G.wideGuard_sound wf known _ _ _ conditional
      refine ⟨holds, _, _, stands, known _ _ form, constant_of_stands (known _ _ constant), fun lane => ?_⟩
      rw [value_of_get env wf found]
      change (if G.value env condition lane = 0 then G.value env b lane else G.value env a lane) = _
      rw [value]
      cases holds lane <;> rfl
    · cases h
  · cases h

namespace Wide

theorem chosen_words (on : Fin 64 → Bool) :
    chosen (ofWords fun lane => flag (on lane)) = ofWords fun lane => if on lane then 0xffffffff else 0 := by
  have scaled := scale_eq (fun lane => flag (on lane)) (factor := 2 ^ 32 - 1) (by decide)
  have products := pack_scale (nat fun lane => flag (on lane)) (2 ^ 32 - 1) 64
  unfold chosen
  rw [ofWords_eq, products]
  exact pack_eq fun lane => by rw [nat_fin]; cases on lane <;> rfl

theorem vanishes_sound {x : Wide} {value : LaneWord} {on : Fin 64 → Bool}
    (stands : Wide.Stands atoms x value) (h : vanishes (ofWords fun lane => flag (on lane)) x = true)
    {lane : Fin 64} (active : on lane = true) : value lane = 0 := by
  obtain ⟨⟨c, terms⟩, sameC, sameT, each⟩ := stands
  unfold vanishes at h
  rw [Bool.and_eq_true, chosen_words] at h
  obtain ⟨constant, all⟩ := h
  have zero {a : LaneWord} (h : (ofWords a &&& ofWords fun lane => if on lane then 0xffffffff else 0).beq 0 =
      true) : a lane = 0 := by
    have h := Nat.eq_of_beq_eq_true h
    rw [and_eq, zero_words] at h
    have h : a lane &&& (if on lane then 0xffffffff else 0) = 0 := congrFun (ofWords_inj h) lane
    rw [ite_eq_left active] at h
    have whole : (0xffffffff : Word) = BitVec.allOnes 32 := rfl
    rwa [whole, BitVec.and_allOnes] at h
  rw [sameC] at constant
  rw [sameT] at all
  rw [each]
  change Form.sum atoms terms lane + c lane = 0
  have last : c lane = 0 := zero constant
  rw [last]
  clear sameC sameT each constant
  induction terms with
  | nil => rfl
  | cons head rest ih =>
    unfold Form.packed at all
    rw [List.map_cons, List.all_cons, Bool.and_eq_true] at all
    have := ih all.2
    change head.2 lane * atoms head.1 + Form.sum atoms rest lane + 0 = 0
    rw [zero all.1, zero_mul, zero_add]; exact this

theorem agree_sound {x y : Wide} {a b : LaneWord} {on : Fin 64 → Bool} (first : Wide.Stands atoms x a)
    (second : Wide.Stands atoms y b) (h : agree (ofWords fun lane => flag (on lane)) x y = true)
    {lane : Fin 64} (active : on lane = true) : a lane = b lane := by
  have zero : a lane - b lane = 0 := vanishes_sound (sub_stands first second) h active
  exact sub_eq_zero.mp zero

end Wide

end AMDGPU.Symbolic
