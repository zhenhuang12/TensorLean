import AMDGPU.Reconstruct.PipelineCheck
import AMDGPU.Reconstruct.PipelineLoop
import AMDGPU.Reconstruct.PipelineProgramSpec

/-! Proofs of the statements in `PipelineProgramSpec`. -/

namespace AMDGPU.Pipeline

open Unroll

/-! ### The copies of a routine -/

/-- A piece of work uses what its copies use. -/
def Same (piece : Piece) (list : List Copy) : Prop := ∀ space byte use, piece.2 space byte use ↔ ∃ c ∈ list, c.uses space byte use

/-- The two lists of parts belong together. -/
def Alike (p : Parts) (c : Copied) : Prop := List.Forall₂ (fun x y => x.2 = y.2 ∧ Same x.1 y.1) p.1 c.1 ∧ Same p.2 c.2

theorem Same.join {a b : Piece} {l l' : List Copy} (first : Same a l) (second : Same b l') : Same (a.join b) (l ++ l') := by
  intro space byte use
  simp only [Piece.join, first space byte use, second space byte use, List.mem_append, or_and_right, exists_or]

theorem same_nothing (code : Code) : Same (code, noUse) [] := by simp [Same, noUse]

theorem Alike.join {a b : Parts} {c d : Copied} (first : Alike a c) (second : Alike b d) : Alike (a.join b) (c.join d) := by
  obtain ⟨l, t⟩ := a
  obtain ⟨l', t'⟩ := b
  obtain ⟨m, u⟩ := c
  obtain ⟨m', u'⟩ := d
  obtain ⟨all, last⟩ := first
  obtain ⟨all', last'⟩ := second
  cases all' with
  | nil => exact ⟨all, last.join last'⟩
  | cons head rest => exact ⟨List.rel_append all (.cons ⟨head.1, last.join head.2⟩ rest), last'⟩

theorem nothing_left (c : Copied) : Copied.join ([], []) c = c := by
  obtain ⟨m, u⟩ := c
  cases m <;> rfl

theorem nothing_right (c : Copied) : c.join ([], []) = c := by
  obtain ⟨m, u⟩ := c
  simp [Copied.join]

theorem alike (p : Plain) : Alike p.routine.parts p.parts := by
  induction p with
  | act a => exact ⟨.cons ⟨rfl, same_nothing []⟩ .nil, same_nothing []⟩
  | copies list => exact ⟨.nil, fun _ _ _ => Iff.rfl⟩
  | seq first second ih ih' => exact ih.join ih'
  | loop counter source turns body ih =>
    rw [Plain.parts, ← nothing_left (List.foldr ..)]
    refine Alike.join ⟨.nil, same_nothing _⟩ ?_
    induction turns with
    | zero => exact ⟨.nil, same_nothing []⟩
    | succ turns more =>
      rw [List.replicate_succ, List.foldr_cons, List.replicate_succ, List.foldr_cons]
      have := ih.join (b := ([], (again counter 0, noUse))) (d := ([], [])) ⟨.nil, same_nothing _⟩
      rw [nothing_right] at this
      exact this.join more

theorem routine_acts (p : Plain) : p.routine.acts = p.acts := by
  have := (alike p).1
  unfold Routine.acts Plain.acts
  generalize p.routine.parts.1 = l at this ⊢
  generalize p.parts.1 = m at this ⊢
  induction this with
  | nil => rfl
  | cons head _ ih => rw [List.map_cons, List.map_cons, head.1, ih]

theorem routine_piece (p : Plain) (k : Nat) : Same (p.routine.piece k) (p.copiesAt k) := by
  obtain ⟨all, last⟩ := alike p
  unfold Routine.piece Plain.copiesAt
  have at_ := List.forall₂_iff_get.1 all
  by_cases low : k < p.parts.1.length
  · have low' : k < p.routine.parts.1.length := by rw [at_.1]; exact low
    rw [List.getElem?_eq_getElem low, List.getElem?_eq_getElem low']
    exact (at_.2 k low' low).2
  · have low' : ¬k < p.routine.parts.1.length := by rw [at_.1]; exact low
    rw [List.getElem?_eq_none (Nat.not_lt.1 low), List.getElem?_eq_none (Nat.not_lt.1 low')]
    exact last

/-! ### The conditions on the code -/

/-- The registers that the loops may use. -/
def loopRegs : List Nat := List.range' 3 123

theorem mem_loopRegs {s : Nat} : s ∈ loopRegs ↔ 2 < s ∧ s < execReg := by
  simp only [loopRegs, List.mem_range'_1, execReg]
  show 3 ≤ s ∧ s < 3 + 123 ↔ 2 < s ∧ s < 126
  omega

variable {Group : Type}

theorem copies_steady {kept : List Nat} (apart : ∀ s ∈ kept, 2 < s ∧ s < execReg) (list : List Copy) : Steady kept (copies list) := by
  have calm : ∀ entry ∈ copies list, 0 < entry.2 ∧ Calm entry.1 := by
    intro entry mem
    obtain ⟨c, -, mem⟩ := List.mem_flatMap.1 mem
    exact copy_calm c entry mem
  exact ⟨fun entry mem => (calm entry mem).1, fun n entry get r => calm_steady apart get (calm entry (List.mem_of_getElem? get)).2 r⟩

theorem good_fit [DecidableEq Group] {waves : Nat} {C : Counters Group} {g : Group} {facts : List (Nat × Word)} {p : Plain} :
    ∀ {taken : List Nat}, p.Good C g facts taken → p.routine.Fit waves C g := by
  induction p with
  | act a => exact fun good => good
  | copies list => exact fun good => copies_expected Group waves C g list good
  | seq first second ih ih' => exact fun good => ⟨ih good.1, ih' good.2⟩
  | loop counter source turns body ih => exact fun good => ⟨good.1, good.2.1, ih good.2.2.2.2.2.2⟩

theorem good_proper {C : Counters Group} {g : Group} {facts : List (Nat × Word)} {p : Plain} :
    ∀ {taken : List Nat} (more : List (Nat × Word)), more.map Prod.fst = taken → p.Good C g facts taken →
      (p.routine.nest C).Proper loopRegs (more ++ facts) := by
  classical
  have apart : ∀ s ∈ loopRegs, 2 < s ∧ s < execReg := fun s => mem_loopRegs.1
  induction p with
  | act a => exact fun _ _ _ => act_steady C a apart
  | copies list => exact fun _ _ _ => copies_steady apart list
  | seq first second ih ih' => exact fun more same good => ⟨ih more same good.1, ih' more same good.2⟩
  | loop counter source turns body ih =>
    rintro taken more rfl ⟨low, high, free, free', known, small, good⟩
    refine ⟨mem_loopRegs.2 ⟨low, high⟩, ?_, List.mem_append_right _ known, small, fun left => ih ((counter, left) :: more) rfl good⟩
    rw [List.map_append]
    exact fun mem => (List.mem_append.1 mem).elim free free'

theorem lays_iff (program : Program) : ∀ (pc : Nat) (code : Code), laysCheck program pc code = true ↔ Lays program pc code
  | _, [] => by simp [laysCheck, Lays]
  | pc, entry :: code => by simp [laysCheck, Lays, lays_iff program]

/-! ### The lists and the bytes -/

variable {groups waves : Nat} {S : Setup groups waves}

theorem site_prog (i : S.Index) : S.listing.model.prog i = (S.wave (S.site i)).acts := by
  have : S.listing.waves[i] = (S.wave (S.site i)).acts.zipIdx.map fun entry => (entry.1, (S.num (S.site i)).getD entry.2 0) := by
    have get : S.listing.waves[i.val]? = some ((S.wave (S.site i)).acts.zipIdx.map fun entry => (entry.1, (S.num (S.site i)).getD entry.2 0)) := by
      have small : i.val < groups * waves := by have := i.isLt; simpa [Setup.listing] using this
      simp only [Setup.listing, List.getElem?_map, List.getElem?_eq_getElem (l := List.finRange (groups * waves)) (by simpa using small),
        List.getElem_finRange, Option.map_some]
      rfl
    exact (List.getElem?_eq_some_iff.1 get).2
  show S.listing.waves[i].map Prod.fst = _
  rw [this, List.map_map]
  exact List.zipIdx_map_fst ..

theorem model_eq : routineModel S.counters (fun i => (S.wave i).routine) S.site = S.listing.model := by
  have prog : (fun i => ((S.wave (S.site i)).routine).acts) = S.listing.model.prog := by
    funext i; rw [site_prog, routine_acts]
  have need : (fun o (_ : Nat) => S.counters.expected o) = S.listing.model.need := by
    funext o _
    simp only [Setup.counters, Listing.model, Setup.listing, List.getD_eq_getElem?_getD, List.getElem?_map]
  unfold routineModel
  rw [prog, need]

theorem uses_iff (i : S.Index) (k : Nat) (space : Space) (byte : Nat) (use : Use) :
    routineUses S.counters (fun i => (S.wave i).routine) (S.site i) k space byte use ↔ S.uses i k space byte use := by
  simp only [routineUses, workUses, Setup.uses, routine_acts]
  exact or_congr (routine_piece (S.wave (S.site i)) k space byte use) Iff.rfl

theorem right_launches (right : S.Right) {start : Machine (Fin groups) waves} (begins : S.Begins start) :
    Launches S.program S.counters (fun i => (S.wave i).routine) loopRegs S.facts start where
  fits := right.fits
  fit i := good_fit (right.good i)
  proper i := good_proper [] rfl (right.good i)
  inside i fact mem := mem_loopRegs.2 (right.sources i fact mem)
  laid i := by rw [begins.pc]; exact right.laid i
  between := begins.between
  holds := begins.facts
  zero := begins.zero
  clean := begins.clean

/-! ### The decision -/

theorem ranges_iff (i : S.Index) (k : Nat) (space : Space) (byte : Nat) (use : Use) : S.uses i k space byte use ↔
    ∃ r ∈ S.ranges (S.site i) k, r.space = space ∧ r.first ≤ byte ∧ byte < r.first + r.size ∧ r.use = use := by
  simp only [Setup.uses, Setup.ranges, Copy.uses, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Option.mem_toList, Option.map_eq_some_iff]
  constructor
  · rintro (⟨c, mem, ⟨rfl, rfl, low, high⟩ | ⟨rfl, rfl, low, high⟩⟩ | ⟨rfl, a, get, rfl, low, high⟩)
    · exact ⟨_, .inl ⟨c, mem, .inl rfl⟩, rfl, low, high, rfl⟩
    · exact ⟨_, .inl ⟨c, mem, .inr rfl⟩, rfl, low, high, rfl⟩
    · exact ⟨_, .inr ⟨a, get, rfl⟩, rfl, low, high, rfl⟩
  · rintro ⟨r, ⟨c, mem, rfl | rfl⟩ | ⟨a, get, rfl⟩, rfl, low, high, rfl⟩
    · exact .inl ⟨c, mem, .inl ⟨rfl, rfl, low, high⟩⟩
    · exact .inl ⟨c, mem, .inr ⟨rfl, rfl, low, high⟩⟩
    · exact .inr ⟨rfl, a, get, rfl, low, high⟩

theorem ranges_some {i : Fin groups × Fin waves} {k : Nat} {r : Setup.Range} (mem : r ∈ S.ranges i k) : 0 < r.size := by
  simp only [Setup.ranges, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Option.mem_toList,
    Option.map_eq_some_iff] at mem
  rcases mem with ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩ <;> exact Nat.succ_pos _

/-- Two ranges meet if they have a common byte that one of them changes. -/
theorem meets_iff {same : Bool} {a b : Setup.Range} (ha : 0 < a.size) (hb : 0 < b.size) : a.meets same b = true ↔
    a.space = b.space ∧ (a.space = .lds → same = true) ∧ (∃ byte, (a.first ≤ byte ∧ byte < a.first + a.size) ∧ b.first ≤ byte ∧ byte < b.first + b.size) ∧
      (a.use.Clashes b.use ∨ b.use.Clashes a.use) := by
  have overlap : (∃ byte, (a.first ≤ byte ∧ byte < a.first + a.size) ∧ b.first ≤ byte ∧ byte < b.first + b.size) ↔
      a.first < b.first + b.size ∧ b.first < a.first + a.size :=
    ⟨fun ⟨byte, h⟩ => by omega, fun h => ⟨max a.first b.first, by omega⟩⟩
  rw [overlap]
  have clash : ((a.use != .read || b.use != .read) && !(a.use == .atomic && b.use == .atomic)) = true ↔ a.use.Clashes b.use ∨ b.use.Clashes a.use := by
    cases a.use <;> cases b.use <;> simp [Use.Clashes]
  have shared : (a.space != .lds || same) = true ↔ (a.space = .lds → same = true) := by
    cases a.space <;> simp
  rw [← clash, ← shared]
  simp only [Setup.Range.meets, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  tauto

theorem before_any (a b : Event S.Index) : S.listing.before S.listing.sets (a.1, a.2) (b.1, b.2) = true ↔ S.listing.model.Before S.listing.plan a b := by
  have act {e : Event S.Index} (h : ∃ r ∈ S.listing.rows, S.listing.code r.1 = S.listing.code (e.1.val, e.2)) : e.2 < (S.listing.model.prog e.1).length := by
    obtain ⟨r, mem, same⟩ := h
    have := Listing.code_inj (Listing.rows_lt mem).1 e.1.isLt same
    obtain ⟨i, here, known, -⟩ := Listing.rows_event mem
    rw [this] at here known
    obtain rfl : e.1 = i := Fin.ext here
    exact Model.act_lt known
  constructor
  · intro h
    have path := (Listing.sets_iff _ _).1 h
    have first : ∃ r ∈ S.listing.rows, S.listing.code r.1 = S.listing.code (a.1.val, a.2) := by
      obtain ⟨_, ⟨r, mem, _, _, _, same, _⟩, _⟩ := Relation.TransGen.head'_iff.1 path
      exact ⟨r, mem, same⟩
    have last : ∃ r ∈ S.listing.rows, S.listing.code r.1 = S.listing.code (b.1.val, b.2) := by
      obtain ⟨_, _, ⟨_, _, r, mem, _, _, same⟩⟩ := Relation.TransGen.tail'_iff.1 path
      exact ⟨r, mem, same⟩
    exact (Listing.before_iff (act first) (act last)).1 h
  · intro h
    have inside : a.2 < (S.listing.model.prog a.1).length := by
      obtain ⟨_, edge, _⟩ := Relation.TransGen.head'_iff.1 h
      exact Model.mem_events.1 edge.valid.1
    exact (Listing.before_iff inside (Model.mem_events.1 (Model.Before.valid h))).2 h

theorem apart_iff : S.apartCheck S.listing.sets = true ↔ ∀ i j k l space byte a b, i ≠ j → k ≤ (S.wave (S.site i)).acts.length →
    l ≤ (S.wave (S.site j)).acts.length → (space = .lds → (S.site i).1 = (S.site j).1) → S.uses i k space byte a → S.uses j l space byte b →
    a.Clashes b → Apart S.listing.model S.listing.plan (i, k) (j, l) ∨ Apart S.listing.model S.listing.plan (j, l) (i, k) := by
  have apart (i j : S.Index) (k l : Nat) : (l != 0 && S.listing.before S.listing.sets (i, k) (j, l - 1)) = true ↔
      Apart S.listing.model S.listing.plan (i, k) (j, l) := by
    rw [Bool.and_eq_true, bne_iff_ne, before_any (i, k) (j, l - 1)]
    constructor
    · rintro ⟨some_, h⟩; exact ⟨l - 1, by simp only; omega, h⟩
    · rintro ⟨last, same, h⟩
      simp only at same h
      subst same
      exact ⟨Nat.succ_ne_zero _, h⟩
  unfold Setup.apartCheck
  simp only [List.all_eq_true, List.mem_flatMap, List.mem_map, List.mem_finRange, List.mem_range, true_and, Bool.or_eq_true, beq_iff_eq, apart,
    Bool.not_eq_true', Nat.lt_succ_iff, forall_exists_index, and_imp]
  constructor
  · intro all i j k l space byte a b other hk hl near first second clash
    obtain ⟨x, mx, rfl, low, high, rfl⟩ := (ranges_iff ..).1 first
    obtain ⟨y, my, same, low', high', rfl⟩ := (ranges_iff ..).1 second
    rcases all _ i k hk rfl _ j l hl rfl with ((equal | h) | h) | h
    · exact absurd equal other
    · exact .inl h
    · exact .inr h
    · have := h x mx y my
      rw [← Bool.not_eq_true, meets_iff (ranges_some mx) (ranges_some my)] at this
      exact absurd ⟨same.symm, fun lds => by simpa using near lds, ⟨byte, ⟨low, high⟩, low', high'⟩, .inl clash⟩ this
  · rintro all _ i k hk rfl _ j l hl rfl
    by_cases equal : i = j
    · exact .inl (.inl (.inl equal))
    by_cases h : Apart S.listing.model S.listing.plan (i, k) (j, l)
    · exact .inl (.inl (.inr h))
    by_cases h' : Apart S.listing.model S.listing.plan (j, l) (i, k)
    · exact .inl (.inr h')
    refine .inr fun x mx y my => ?_
    rw [← Bool.not_eq_true, meets_iff (ranges_some mx) (ranges_some my)]
    rintro ⟨same, near, ⟨byte, ⟨low, high⟩, low', high'⟩, clash⟩
    have near : x.space = .lds → (S.site i).1 = (S.site j).1 := fun lds => by simpa using near lds
    have first := (ranges_iff i k x.space byte x.use).2 ⟨x, mx, rfl, low, high, rfl⟩
    have second := (ranges_iff j l x.space byte y.use).2 ⟨y, my, same.symm, low', high', rfl⟩
    rcases clash with clash | clash
    · exact (all i j k l _ _ _ _ equal hk hl near first second clash).elim h h'
    · exact (all j i l k _ _ _ _ (Ne.symm equal) hl hk (fun lds => (near lds).symm) second first clash).elim h' h

theorem counters_iff : S.countersCheck = true ↔ S.counters.Fits := by
  unfold Setup.countersCheck
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
  constructor
  · intro all
    refine ⟨fun o known => ⟨(all o known).1.1.1, (all o known).1.1.2, (all o known).1.2⟩, fun o known o' known' other same => ?_⟩
    rcases (all o known).2 o' known' with ((h | h) | h) | h
    · exact absurd h other
    · exact absurd same h
    · exact .inl h
    · exact .inr h
  · rintro ⟨small, apart⟩ o known
    obtain ⟨one, two, three⟩ := small o known
    refine ⟨⟨⟨one, two⟩, three⟩, fun o' known' => ?_⟩
    by_cases equal : o = o'
    · exact .inl (.inl (.inl equal))
    by_cases same : S.counters.home o = S.counters.home o'
    · exact (apart o known o' known' equal same).elim (fun h => .inl (.inr h)) .inr
    · exact .inl (.inl (.inr same))

theorem reaches_iff (g : Fin groups) (o : Nat) : S.reaches g o = true ↔ ∀ h, S.counters.home o = some h → h = g := by
  unfold Setup.reaches
  cases S.counters.home o <;> simp

theorem copy_iff (g : Fin groups) (c : Copy) : S.copyCheck g c = true ↔ c.Fits ∧ c.Clear S.counters g := by
  unfold Setup.copyCheck Copy.Fits Copy.Reached Copy.Clear
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true']
  refine and_congr Iff.rfl (forall₂_congr fun o _ => ?_)
  rw [← reaches_iff]
  cases S.reaches g o <;> simp [or_assoc, imp_iff_not_or]

theorem good_iff (g : Fin groups) (facts : List (Nat × Word)) (p : Plain) : ∀ taken, S.goodCheck g facts taken p = true ↔ p.Good S.counters g facts taken := by
  induction p with
  | act a =>
    intro taken
    simp only [Setup.goodCheck, Plain.Good, Act.Single, Bool.and_eq_true, decide_eq_true_eq, reaches_iff, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    cases a <;> simp
  | copies list => intro taken; simp [Setup.goodCheck, Plain.Good, copy_iff]
  | seq first second ih ih' => intro taken; simp [Setup.goodCheck, Plain.Good, ih, ih']
  | loop counter source turns body ih =>
    intro taken
    simp only [Setup.goodCheck, Plain.Good, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', ih, and_assoc, ← Bool.not_eq_true,
      List.contains_iff_mem]

theorem agree_iff {facts : List (Nat × Word)} : agreeCheck facts = true ↔ Agree facts := by
  simp only [agreeCheck, Agree, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  exact forall₄_congr fun _ _ _ _ => Decidable.imp_iff_not_or.symm

/-- Another register with its value. -/
theorem Agree.cons {facts : List (Nat × Word)} (alike : Agree facts) {register : Nat} {value : Word} (free : register ∉ facts.map Prod.fst) :
    Agree ((register, value) :: facts) := by
  intro a first b second same
  rcases List.mem_cons.1 first with rfl | first <;> rcases List.mem_cons.1 second with rfl | second
  · rfl
  · exact absurd (List.mem_map.2 ⟨b, second, same.symm⟩) free
  · exact absurd (List.mem_map.2 ⟨a, first, same⟩) free
  · exact alike a first b second same

theorem setup_expected : SetupExpected := by
  intro groups waves S
  simp only [Setup.check, Bool.and_eq_true, counters_iff, listing_expected S.listing, apart_iff, List.all_eq_true, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and, good_iff, lays_iff, agree_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨fits, all⟩, scheduled⟩, apart⟩
    have each (i : Fin groups × Fin waves) := all i ⟨i.1, i.2, rfl⟩
    exact ⟨fits, fun i => (each i).1.1.1, fun i => (each i).1.1.2, fun i => (each i).1.2, fun i => (each i).2, scheduled, apart⟩
  · rintro ⟨fits, sources, alike, good, laid, scheduled, apart⟩
    exact ⟨⟨⟨fits, fun i _ => ⟨⟨⟨sources i, alike i⟩, good i⟩, laid i⟩⟩, scheduled⟩, apart⟩

/-- What the machine does with a program that meets the conditions. -/
theorem right_ends {groups waves : Nat} {S : Setup groups waves} (right : S.Right) {start : Machine (Fin groups) waves} (begins : S.Begins start) : S.Ends start := by
  have launch := right_launches right begins
  have scheduled : (routineModel S.counters (fun i => (S.wave i).routine) S.site).Scheduled S.listing.plan := model_eq ▸ right.scheduled
  obtain ⟨stops, ends, races⟩ := routine_ends_expected (Fin groups) waves S.program S.counters _ _ _ start S.Index S.site _ launch scheduled
  have writers := one_writer_expected (Fin groups) waves S.program S.counters _ _ _ start S.Index S.site _ launch scheduled
  refine ⟨stops, ends, races fun i j k l space byte a b other hk hl near first second clash => ?_, fun m reached g space byte none =>
    (writers m reached).2.1 g space byte fun i k use near used => ?_, fun m reached g byte mine none =>
    (writers m reached).2.2 g byte mine fun i k use other used => ?_⟩
  · rw [uses_iff] at first second
    rw [model_eq] at hk hl ⊢
    rw [site_prog] at hk hl
    exact right.apart i j k l space byte a b other hk hl near first second clash
  · refine none (S.site.symm i) k use (by rw [Equiv.apply_symm_apply]; exact near) ((uses_iff ..).1 ?_)
    rw [Equiv.apply_symm_apply]
    exact used
  · refine none (S.site.symm i) k use (by rw [Equiv.apply_symm_apply]; exact other) ((uses_iff ..).1 ?_)
    rw [Equiv.apply_symm_apply]
    exact used

theorem setup_ends_expected : SetupEndsExpected := fun groups waves S accepted _ begins => right_ends ((setup_expected groups waves S).1 accepted) begins

theorem right_starts {groups waves : Nat} {S : Setup groups waves} (right : S.Right) : S.Starts := by
  classical
  let regs (i : Fin groups × Fin waves) : Regs := ⟨fun index => if index = execReg then 1 else
    if known : ∃ fact ∈ S.facts i, fact.1 = index then known.choose.2 else 0, fun _ => Vector.replicate 64 0, false⟩
  have blank (i : Fin groups × Fin waves) {index : Nat} (out : index ≤ 2 ∨ execReg ≤ index) : ¬∃ fact ∈ S.facts i, fact.1 = index :=
    fun ⟨fact, member, same⟩ => by
      obtain ⟨low, high⟩ := right.sources i fact member
      subst same
      exact out.elim (fun small => absurd low (Nat.not_lt.mpr small)) fun large => absurd high (Nat.not_lt.mpr large)
  have lane (i : Fin groups × Fin waves) : ∀ other : Fin 64, (regs i).exec[other] = decide (other = 0) := by
    have same : (regs i).exec = (⟨fun index => if index = execReg then 1 else 0, fun _ => Vector.replicate 64 0, false⟩ : Regs).exec := by
      simp only [Regs.exec, Regs.pair, regs]
      rw [dite_eq_right (blank i (index := execReg + 1) (.inr (Nat.le_succ _)))]
      rfl
    rw [same]; decide
  let start : Machine (Fin groups) waves := { global := fun _ => 0, lds := fun _ _ => 0, wave := fun g i => { regs := regs (g, i), pc := S.pc (g, i) } }
  have launched : start.Launched := ⟨fun _ _ => nofun, fun _ _ => rfl, fun _ _ _ _ => id⟩
  have zero (place : Nat) : (Memory.read (fun _ => 0) place).toNat = 0 := by
    rw [Lowering.Rows.read_bytes _ _ 0 fun k _ => by interval_cases k <;> rfl]; rfl
  refine ⟨start, ⟨fun _ => rfl, fun i => ⟨rfl, rfl, ⟨0, lane i⟩, ?_⟩, fun i fact member => ?_, fun o _ => ?_, fun _ _ _ _ _ =>
    Machine.settled_of_stale launched.stale _⟩, launched, ?_⟩
  · show (if (0 : Nat) = execReg then 1 else _) = _
    rw [ite_eq_right (by decide)]
    exact dite_eq_right (blank i (index := 0) (.inl (by decide)))
  · show (if fact.1 = execReg then 1 else _) = _
    have known : ∃ other ∈ S.facts i, other.1 = fact.1 := ⟨fact, member, rfl⟩
    rw [ite_eq_right (Nat.ne_of_lt (right.sources i fact member).2), dite_eq_left known]
    exact congrArg Prod.snd (right.alike i _ known.choose_spec.1 _ member known.choose_spec.2)
  · unfold Counters.word Counters.memory
    cases S.counters.home o <;> exact zero _
  · obtain ⟨run, first, steps, fair⟩ := Machine.fair_run_expected (Fin groups) waves S.program start
    exact ⟨run, ⟨first, steps⟩, fair⟩

theorem setup_begins_expected : SetupBeginsExpected := fun groups waves S accepted => right_starts ((setup_expected groups waves S).1 accepted)

theorem setup_cases_expected : SetupCasesExpected := by
  unfold SetupCasesExpected
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  on_goal 4 => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

end AMDGPU.Pipeline
