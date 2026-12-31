import AMDGPU.Reconstruct.FootprintCertSpec
import AMDGPU.Reconstruct.LanesSound
import AMDGPU.Symbolic.MetaTheory.TermEval

/-! The values that `Footprint.values` computes are those of the nodes. -/

namespace AMDGPU.Footprint

open Symbolic Lanes

attribute [local irreducible] ones full ofWords pack

theorem words_ofWords (value : LaneWord) : words (ofWords value) = value := funext fun index => by
  rw [words, read_expected]; exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)

theorem map_words (args : List LaneWord) : (args.map ofWords).map words = args := by
  rw [List.map_map]
  exact (List.map_congr_left fun value _ => words_ofWords value).trans (List.map_id _)

theorem pure_env {op : Op} (h : pure op = true) (env : Env) (args : List LaneWord) :
    op.eval blank args = op.eval env args := by
  cases op <;> first
    | (cases h; done)
    | rfl
    | (rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl)

theorem slow_eq {op : Op} (h : pure op = true) (env : Env) (args : List LaneWord) :
    slow op (args.map ofWords) = ofWords (op.eval env args) := by
  rw [slow, map_words, pure_env h env]

theorem ofWords_uniform {words : LaneWord} {value : Nat} (_ : value < 2 ^ 32)
    (same : ∀ index, (words index).toNat = value) : value * ones = ofWords words := by
  rw [Nat.mul_comm, ones_eq, pack_scale]
  exact pack_eq fun index => by rw [Nat.one_mul, same]

theorem uniforms_eq : ∀ {args : List LaneWord} {values : List Word},
    uniforms? (args.map ofWords) = some values → ∀ lane, args.map (· lane) = values
  | [], _, found, _ => by cases found; rfl
  | value :: rest, _, found, lane => by
    rw [List.map_cons, uniforms?] at found
    split at found
    · cases found
    · rename_i word same
      obtain ⟨values, rest', rfl⟩ := Option.map_eq_some_iff.mp found
      rw [List.map_cons, uniforms_eq rest' lane, ← (uniform_sound same).2 lane]
      exact congrArg (· :: _) ((BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)).symm

theorem lanewise_eq {op : LaneOp} (h : pure (.lanes op) = true) (env : Env) (args : List LaneWord) :
    lanewise op (args.map ofWords) = ofWords ((Op.lanes op).eval env args) := by
  rw [lanewise]
  split
  · rename_i values same
    exact ofWords_uniform (BitVec.isLt _) fun lane => by
      exact congrArg (fun words => (op.eval words).toNat) (uniforms_eq same lane)
  · exact slow_eq h env args

theorem uniform_mask {low high : LaneWord} {mask : Nat}
    (found : mask? (ofWords low) (ofWords high) = some mask) (lane index : Fin 64) :
    (maskOf (low lane) (high lane))[index] = mask.testBit index := by
  rw [mask_expected low high mask found lane, maskOf, Fin.getElem_fin, Vector.getElem_ofFn]
  rfl

theorem bits_eq {mask : Nat} {value : LaneWord}
    (same : ∀ lane : Fin 64, value lane = flag (mask.testBit lane)) : bits mask = ofWords value :=
  pack_eq fun lane => by
    rw [same, flag_toNat, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    have := Nat.mod_two_eq_zero_or_one (mask / 2 ^ lane.val)
    rcases this with h | h <;> simp [h]

theorem firstOf_eq (mask : Lanes Bool) (number : Nat)
    (same : ∀ lane : Fin 64, mask[lane] = number.testBit lane) :
    firstOf number = (firstActive mask).val := by
  have find (list : List (Fin 64)) : (list.map Fin.val).find? number.testBit =
      (list.find? fun lane => mask[lane]).map Fin.val := by
    induction list with
    | nil => rfl
    | cons lane list ih =>
      rw [List.map_cons, List.find?_cons, List.find?_cons, ih, same]
      split <;> rfl
  rw [firstOf, firstActive, ← List.map_coe_finRange_eq_range, find]
  cases (List.finRange 64).find? fun lane => mask[lane] <;> rfl

theorem laneBit_eq (env : Env) (low high : LaneWord) :
    maskBits (ofWords low) (ofWords high) = ofWords (Op.laneBit.eval env [low, high]) := by
  rw [maskBits]
  split
  · rename_i mask found
    have same (lane : Fin 64) : Op.laneBit.eval env [low, high] lane = flag (mask.testBit lane) :=
        by
      rw [← uniform_mask found lane lane]; rfl
    generalize Op.laneBit.eval env [low, high] = value at same
    generalize wide : 2 ^ 64 - 1 = all
    cases every : mask.beq all
    · exact bits_eq same
    · rw [Bool.cond_true, ones_words]
      refine congrArg ofWords (funext fun lane => ?_)
      rw [same, Nat.eq_of_beq_eq_true every, ← wide, Nat.testBit_two_pow_sub_one,
        decide_eq_true lane.isLt]
      exact (ite_eq_left rfl).symm
  · exact slow_eq rfl env [low, high]

theorem firstLane_eq (env : Env) (low high value : LaneWord) :
    firstLane (ofWords low) (ofWords high) (ofWords value) =
      ofWords (Op.firstLane.eval env [low, high, value]) := by
  rw [firstLane]
  split
  · rename_i mask found
    refine ofWords_uniform (Nat.mod_lt _ (Nat.two_pow_pos 32)) fun lane => ?_
    rw [firstOf_eq _ _ (uniform_mask found lane), read_expected]; rfl
  · exact slow_eq rfl env [low, high, value]

theorem compute_eq {op : Op} (h : pure op = true) (env : Env) (args : List LaneWord) :
    compute op (args.map ofWords) = ofWords (op.eval env args) := by
  have other (op : LaneOp) (h : pure (.lanes op) = true) (args : List LaneWord)
      (same : compute (.lanes op) (args.map ofWords) = lanewise op (args.map ofWords)) :
      compute (.lanes op) (args.map ofWords) = ofWords ((Op.lanes op).eval env args) :=
    same.trans (lanewise_eq h env args)
  cases op with
  | lanes op =>
    cases op with
    | bin op =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · exact other _ h _ (by cases op <;> rfl)
      · exact other _ h _ (by cases op <;> rfl)
      · cases op with
        | add => exact arithmetic_expected.1 a b
        | mul => exact arithmetic_expected.2.2 a b
        | and => exact bitwise_expected.1 a b
        | or => exact bitwise_expected.2.1 a b
        | shl => exact shift_expected.1 a b
        | shr => exact shift_expected.2 a b
        | xor => exact bitwise_expected.2.2 a b
        | sub => exact arithmetic_expected.2.1 a b
        | sar => exact other _ h [a, b] rfl
      · exact other _ h _ (by cases op <;> rfl)
    | eq =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · exact other _ h [] rfl
      · exact other _ h [a] rfl
      · exact compare_expected.1 a b
      · exact other _ h (a :: b :: c :: rest) rfl
    | slt =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · exact other _ h [] rfl
      · exact other _ h [a] rfl
      · exact compare_expected.2.1 a b
      · exact other _ h (a :: b :: c :: rest) rfl
    | nonzero =>
      rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · exact other _ h [] rfl
      · exact compare_expected.2.2.2 a
      · exact other _ h (a :: b :: rest) rfl
    | select =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
      · exact other _ h [] rfl
      · exact other _ h [a] rfl
      · exact other _ h [a, b] rfl
      · exact select_expected a b c
      · exact other _ h (a :: b :: c :: d :: rest) rfl
    | vop3 op =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
      · exact other _ h _ (by cases op <;> rfl)
      · exact other _ h _ (by cases op <;> rfl)
      · exact other _ h _ (by cases op <;> rfl)
      · cases op with
        | bitop3 table => exact table_expected table a b c
        | _ => exact other _ h [a, b, c] rfl
      · exact other _ h _ (by cases op <;> rfl)
    | _ => exact other _ h args rfl
  | const value =>
    rcases args with _ | ⟨a, rest⟩
    · exact ofWords_uniform (Nat.mod_lt value (Nat.two_pow_pos 32)) fun _ => BitVec.toNat_ofNat _ _
    · exact slow_eq h env (a :: rest)
  | laneBit =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact slow_eq h env []
    · exact slow_eq h env [a]
    · exact laneBit_eq env a b
    · exact slow_eq h env (a :: b :: c :: rest)
  | firstLane =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · exact slow_eq h env []
    · exact slow_eq h env [a]
    · exact slow_eq h env [a, b]
    · exact firstLane_eq env a b c
    · exact slow_eq h env (a :: b :: c :: d :: rest)
  | _ => first | (cases h; done) | exact slow_eq h env args

/-- A value that is known is the packed form of the lanes. -/
def Knows (known : Option Nat) (value : LaneWord) : Prop :=
  ∀ packed, known = some packed → ofWords value = packed

theorem all_eq : ∀ {known : List (Option Nat)} {args : List LaneWord} {values : List Nat},
    List.Forall₂ Knows known args → all? known = some values → values = args.map ofWords
  | _, _, _, .nil, found => by cases found; rfl
  | _, _, _, .cons (a := known) first rest, found => by
    cases known with
    | none => cases found
    | some packed =>
      obtain ⟨values, rest', rfl⟩ := Option.map_eq_some_iff.mp found
      rw [all_eq rest rest', List.map_cons, first _ rfl]

theorem nonzero_ones {condition : LaneWord} (all : (nonzero (ofWords condition)).beq ones = true)
    (lane : Fin 64) : condition lane ≠ 0 := by
  intro zero
  have same := congrArg (Lanes.lane · lane) (Nat.eq_of_beq_eq_true all)
  rw [nonzero_eq, ones_words, read_expected, read_expected, zero] at same
  exact absurd same (by decide)

theorem plain_knows {known : Known} {env : Env} (holds : known.Holds env) {op : Op}
    {args : List (Option Nat)} {values : List LaneWord} (h : List.Forall₂ Knows args values) :
    Knows (plain? known op args) (op.eval env values) := by
  intro packed found
  unfold plain? at found
  cases easy : pure op with
  | true =>
    rw [easy, Bool.cond_true] at found
    obtain ⟨numbers, all, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [all_eq h all, compute_eq easy env]
  | false =>
    rw [easy, Bool.cond_false] at found
    cases h with
    | nil =>
      obtain ⟨entry, member, rfl⟩ := Option.map_eq_some_iff.mp found
      have same : entry.1 = op := of_decide_eq_true
        (List.find?_some (p := fun entry : Op × Nat => decide (entry.1 = op)) member)
      exact same ▸ holds entry (List.mem_of_find?_eq_some member)
    | cons => cases found

theorem node_knows {known : Known} {env : Env} (holds : known.Holds env) {op : Op}
    {args : List (Option Nat)} {values : List LaneWord} (h : List.Forall₂ Knows args values) :
    Knows (node? known op args) (op.eval env values) := by
  unfold node?
  split
  · rename_i c a b
    match values, h with
    | [choice, left, right], .cons first (.cons second (.cons third .nil)) =>
      cases first c rfl
      cases zero : (ofWords choice).beq 0 with
      | true =>
        rw [Bool.cond_true]
        intro packed found
        rw [← third packed found]
        congr 1; funext lane
        have : (choice lane).toNat = 0 := by
          rw [← read_expected, Nat.eq_of_beq_eq_true zero]; simp [Lanes.lane]
        exact ite_eq_left (BitVec.eq_of_toNat_eq this)
      | false =>
        rw [Bool.cond_false]
        cases all : (nonzero (ofWords choice)).beq ones with
        | true =>
          rw [Bool.cond_true]
          intro packed found
          rw [← second packed found]
          congr 1; funext lane
          exact ite_eq_right (nonzero_ones all lane)
        | false =>
          rw [Bool.cond_false]
          exact plain_knows holds (.cons first (.cons second (.cons third .nil)))
  · exact plain_knows holds h

theorem record_eq (index : Nat) (value : Option Nat) (next : Log (Option Nat) → Log (Option Nat))
    (log : Log (Option Nat)) : record index value next log = next (log.push index value) := by
  cases value
  · rfl
  · simp only [record, force_eq]

/-- What a scan computes for a node, given a property that every step keeps. -/
theorem scan_spec {G : Graph} (wf : G.Wf) (compute : Node → List (Option Nat) → Option Nat)
    (good : Id → Option Nat → Prop) (empty : ∀ id, good id none)
        (step : ∀ id node args, G.get id = some node →
      List.Forall₂ good node.args args → good id (compute node args))
    {id : Id} (inside : id < G.size) :
    good id (value? (scan G compute) id) := by
  have all : ∀ (rest start : Nat) (log : Log (Option Nat)), start + rest = G.size →
      (∀ index < start, ∃ value, log.get index = some value ∧ good index value) →
      ∀ index < G.size, ∃ value, ((List.range' start rest).foldr (fun index next log =>
        record index ((G.get index).bind fun node =>
          compute node (node.args.map fun arg => (log.get arg).join)) next log)
              (fun log => log) log).get index =
        some value ∧ good index value := by
    intro rest
    induction rest with
    | zero => intro start log eq holds index less; exact holds index (by omega)
    | succ rest ih =>
      intro start log eq holds
      rw [List.range'_succ, List.foldr_cons, record_eq]
      refine ih (start + 1) _ (by omega) fun index less => ?_
      rw [Log.get_push _ _ _ _ (by omega)]
      by_cases last : index = start
      · subst last
        refine ⟨_, ite_eq_left rfl, ?_⟩
        cases found : G.get index with
        | none => exact empty index
        | some node =>
        rw [Option.bind_some]
        refine step index node _ found (List.forall₂_map_right_iff.mpr ?_)
        refine List.forall₂_same.mpr fun arg member => ?_
        obtain ⟨value, get, holds⟩ := holds arg (wf index node found arg member)
        rw [get]; exact holds
      · rw [ite_eq_right last]; exact holds index (by omega)
  obtain ⟨value, found, holds⟩ := all G.size 0 .empty (Nat.zero_add _) (by simp) id inside
  rw [value?, scan, List.range_eq_range', found]; exact holds

theorem values_expected : ValuesExpected := by
  intro G known env id packed wf inside holds found
  refine scan_spec wf (fun node => node? known node.op)
    (fun id value => Knows value (G.value env id)) (fun _ _ found => by cases found)
    (fun id node args get h => ?_) inside packed found
  rw [Graph.value_of_get env wf get]
  refine node_knows holds (List.forall₂_map_right_iff.mpr h.flip)

end AMDGPU.Footprint
