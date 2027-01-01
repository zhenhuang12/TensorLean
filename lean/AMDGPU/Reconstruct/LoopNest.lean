import AMDGPU.Reconstruct.LoopNestSpec
import AMDGPU.Reconstruct.Unroll

/-! Proofs of the statements in `LoopNestSpec`.

The straight code comes with a list that gives for each instruction its counterpart in the program and what is known of the
registers before it. -/

namespace AMDGPU.Unroll

open Machine Pipeline

/-! ### Instructions with their counterparts -/

structure Item where
  /-- The instruction of the straight code, and the one of the program. -/
  instr : Instr
  own : Instr
  size : Nat
  place : Nat
  known : Regs → Prop

def Item.entry (item : Item) : Instr × Nat := (item.instr, item.size)

/-- The place in the program and the knowledge before item `n`, or those after the last. -/
def spot (items : List Item) (last : Nat × (Regs → Prop)) (n : Nat) : Nat × (Regs → Prop) :=
  (items[n]?.map fun item => (item.place, item.known)).getD last

def far (items : List Item) (n : Nat) : Nat := words ((items.map Item.entry).take n)

theorem words_append (a b : List (Instr × Nat)) : words (a ++ b) = words a + words b := by simp [words]

theorem spot_left {a b : List Item} {last : Nat × (Regs → Prop)} {n : Nat} (low : n ≤ a.length) :
    spot (a ++ b) last n = spot a (spot b last 0) n := by
  unfold spot
  rcases Nat.lt_or_eq_of_le low with low | rfl
  · rw [List.getElem?_append_left low]
    simp [List.getElem?_eq_getElem low]
  · rw [List.getElem?_append_right le_rfl]
    simp

theorem spot_right {a b : List Item} {last : Nat × (Regs → Prop)} (n : Nat) : spot (a ++ b) last (a.length + n) = spot b last n := by
  unfold spot
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem far_left {a b : List Item} {n : Nat} (low : n ≤ a.length) : far (a ++ b) n = far a n := by
  simp [far, List.take_append_of_le_length, low]

theorem far_right {a b : List Item} (n : Nat) : far (a ++ b) (a.length + n) = far a a.length + far b n := by
  unfold far
  rw [List.map_append, show a.length = (a.map Item.entry).length by simp, List.take_length_add_append, words_append, List.take_length]

/-- What a step of the straight code and the one of the program have in common. -/
def Flows (kept : List Nat) (items : List Item) (last : Nat × (Regs → Prop)) (n : Nat) (item : Item) : Prop :=
  0 < item.size ∧ (∀ w : Wave, w.Blocked item.own ↔ w.Blocked item.instr) ∧ ∀ r, item.known r →
    (∃ writes stop, stop ≤ items.length ∧ (spot items last stop).1 ≠ item.place ∧
      (∀ start, item.instr.effect r (start + far items (n + 1)) = .regs writes (start + far items stop)) ∧
      item.own.effect r (item.place + item.size) = .regs writes (spot items last stop).1 ∧ (spot items last stop).2 (r.setAll writes)) ∨
    ∃ effect, (∀ next, item.instr.effect r next = effect) ∧ (∀ next, item.own.effect r next = effect) ∧
      (∀ writes pc, effect ≠ .regs writes pc) ∧ effect ≠ .exit ∧ (spot items last (n + 1)).1 = item.place + item.size ∧
      (spot items last (n + 1)).2 r ∧
      ∀ queue op, effect = .memory queue op → ∀ views (r : Regs), ∀ s ∈ kept, (r.setAll (op.loaded views)).sgpr s = r.sgpr s

def AllFlow (kept : List Nat) (items : List Item) (last : Nat × (Regs → Prop)) : Prop :=
  ∀ n item, items[n]? = some item → Flows kept items last n item

theorem Flows.left {kept : List Nat} {a b : List Item} {last : Nat × (Regs → Prop)} {n : Nat} {item : Item} (low : n < a.length)
    (flow : Flows kept a (spot b last 0) n item) : Flows kept (a ++ b) last n item := by
  obtain ⟨positive, blocked, step⟩ := flow
  refine ⟨positive, blocked, fun r known => ?_⟩
  rcases step r known with ⟨writes, stop, inside, other, effect, own, next⟩ | ⟨effect, same, own, plain, exit, place, next, spares⟩
  · refine .inl ⟨writes, stop, by simp; omega, ?_, ?_, ?_, ?_⟩
    · rwa [spot_left inside]
    · rwa [far_left inside, far_left low]
    · rwa [spot_left inside]
    · rwa [spot_left inside]
  · exact .inr ⟨effect, same, own, plain, exit, by rwa [spot_left low], by rwa [spot_left low], spares⟩

theorem AllFlow.append {kept : List Nat} {a b : List Item} {last : Nat × (Regs → Prop)} (first : AllFlow kept a (spot b last 0))
    (second : AllFlow kept b last) : AllFlow kept (a ++ b) last := by
  intro n item get
  by_cases low : n < a.length
  · rw [List.getElem?_append_left low] at get
    exact (first n item get).left low
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at get
    obtain ⟨positive, blocked, step⟩ := second m item get
    refine ⟨positive, blocked, fun r known => ?_⟩
    rcases step r known with ⟨writes, stop, inside, other, effect, own, next⟩ | ⟨effect, same, own, plain, exit, place, next, spares⟩
    · refine .inl ⟨writes, a.length + stop, by simp; omega, ?_, fun start => ?_, ?_, ?_⟩
      · rwa [spot_right]
      · rw [Nat.add_assoc, far_right, far_right, ← Nat.add_assoc, ← Nat.add_assoc]
        exact effect _
      · rwa [spot_right]
      · rwa [spot_right]
    · exact .inr ⟨effect, same, own, plain, exit, by rwa [Nat.add_assoc, spot_right], by rwa [Nat.add_assoc, spot_right], spares⟩

/-! ### The list of a nest -/

theorem words_cons (entry : Instr × Nat) (code : List (Instr × Nat)) : words (entry :: code) = entry.2 + words code := by simp [words]

/-- A block at `base`. -/
def blockItems (base : Nat) (known : Regs → Prop) (code : List (Instr × Nat)) : List Item :=
  code.mapIdx fun n entry => ⟨entry.1, entry.1, entry.2, base + words (code.take n), known⟩

def enterItems (base counter source skip : Nat) (turns : Nat) (known : Regs → Prop) : List Item :=
  let count : SSrc := .reg counter
  [⟨.smov counter (.reg source), .smov counter (.reg source), 1, base, known⟩,
    ⟨.scmp .lgU32 count (.lit 0), .scmp .lgU32 count (.lit 0), 1, base + 1, fun r => known r ∧ r.sgpr counter = BitVec.ofNat 32 turns⟩,
    ⟨.cbranch .scc0 0, .cbranch .scc0 skip, 1, base + 2,
      fun r => known r ∧ r.sgpr counter = BitVec.ofNat 32 turns ∧ r.scc = decide (turns ≠ 0)⟩]

/-- The end of a turn with `left` more to go. -/
def againItems (base counter back : Nat) (left : Nat) (known : Regs → Prop) : List Item :=
  let count : SSrc := .reg counter
  [⟨.sop2 .subU32 counter count (.lit 1), .sop2 .subU32 counter count (.lit 1), 1, base,
      fun r => known r ∧ r.sgpr counter = BitVec.ofNat 32 (left + 1)⟩,
    ⟨.scmp .lgU32 count (.lit 0), .scmp .lgU32 count (.lit 0), 1, base + 1, fun r => known r ∧ r.sgpr counter = BitVec.ofNat 32 left⟩,
    ⟨.cbranch .scc1 0, .cbranch .scc1 (-(back : Int)), 1, base + 2,
      fun r => known r ∧ r.sgpr counter = BitVec.ofNat 32 left ∧ r.scc = decide (left ≠ 0)⟩]

/-- The turns that are left. -/
def turnItems (body : Nat → List Item) (base counter back : Nat) (known : Regs → Prop) : Nat → List Item
  | 0 => []
  | left + 1 => body (left + 1) ++ (againItems base counter back left known ++ turnItems body base counter back known left)

def Nest.items : Nat → List (Nat × Word) → Nest → List Item
  | base, facts, block code => blockItems base (Holds facts) code
  | base, facts, seq first second => first.items base facts ++ second.items (base + words first.code) facts
  | base, facts, loop counter source turns body =>
    enterItems base counter source (words body.code + 3) turns (Holds facts) ++
      turnItems (fun left => body.items (base + 3) ((counter, BitVec.ofNat 32 left) :: facts)) (base + 3 + words body.code) counter
        (words body.code + 3) (Holds facts) turns

theorem block_entries (base : Nat) (known : Regs → Prop) (code : List (Instr × Nat)) :
    (blockItems base known code).map Item.entry = code := by
  apply List.ext_getElem?
  intro n
  simp only [blockItems, List.getElem?_map, List.getElem?_mapIdx]
  cases code[n]? <;> rfl

theorem items_entries (nest : Nest) : ∀ base facts, (nest.items base facts).map Item.entry = nest.straight := by
  induction nest with
  | block code => exact fun base facts => block_entries ..
  | seq first second ih ih' => intro base facts; rw [Nest.items, List.map_append, ih, ih']; rfl
  | loop counter source turns body ih =>
    intro base facts
    rw [Nest.items, List.map_append, Nest.straight]
    congr 1
    induction turns with
    | zero => rfl
    | succ left more => rw [turnItems, List.map_append, List.map_append, ih, more, List.replicate_succ, List.flatten_cons, List.append_assoc]; rfl

/-- The list starts where the nest does. -/
theorem items_first (nest : Nest) : ∀ base facts, spot (nest.items base facts) (base + words nest.code, Holds facts) 0 = (base, Holds facts) := by
  induction nest with
  | block code =>
    intro base facts
    cases code <;> simp [Nest.items, blockItems, spot, Nest.code, words]
  | seq first second ih ih' =>
    intro base facts
    rw [Nest.items, spot_left (Nat.zero_le _), Nest.code, words_append, ← Nat.add_assoc, ih', ih]
  | loop counter source turns body ih => intro base facts; rfl

theorem holds_cons {counter : Nat} {value : Word} {facts : List (Nat × Word)} {r : Regs} :
    Holds ((counter, value) :: facts) r ↔ Holds facts r ∧ r.sgpr counter = value := by
  simp [Holds, and_comm]

theorem Holds.keeps {facts : List (Nat × Word)} {r r' : Regs} (h : Holds facts r) (same : ∀ fact ∈ facts, r'.sgpr fact.1 = r.sgpr fact.1) :
    Holds facts r' := fun fact mem => (same fact mem).trans (h fact mem)

theorem words_up {code : List (Instr × Nat)} (positive : ∀ entry ∈ code, 0 < entry.2) {m n : Nat} (less : m < n) (low : n ≤ code.length) :
    words (code.take m) < words (code.take n) := by
  have small : m < (code.take n).length := by rw [List.length_take]; omega
  have part : code.take n = code.take m ++ (code.take n)[m] :: (code.take n).drop (m + 1) := by
    rw [← List.drop_eq_getElem_cons small]
    conv_lhs => rw [← List.take_append_drop m (code.take n), List.take_take, Nat.min_eq_left less.le]
  rw [part, words_append, words_cons]
  have := positive _ (List.mem_of_mem_take (List.getElem_mem small))
  omega

theorem block_flow {kept : List Nat} {code : List (Instr × Nat)} (steady : Steady kept code) (base : Nat) {facts : List (Nat × Word)}
    (inside : ∀ fact ∈ facts, fact.1 ∈ kept) : AllFlow kept (blockItems base (Holds facts) code) (base + words code, Holds facts) := by
  have length : (blockItems base (Holds facts) code).length = code.length := by simp [blockItems]
  have place (n : Nat) (low : n ≤ code.length) :
      spot (blockItems base (Holds facts) code) (base + words code, Holds facts) n = (base + words (code.take n), Holds facts) := by
    rcases Nat.lt_or_eq_of_le low with low | rfl
    · simp [spot, blockItems, low]
    · simp [spot, blockItems]
  have up := fun m n less low => words_up steady.positive (m := m) (n := n) less low
  intro n item get
  simp only [blockItems, List.getElem?_mapIdx, Option.map_eq_some_iff] at get
  obtain ⟨entry, get, rfl⟩ := get
  have low := (List.getElem?_eq_some_iff.1 get).1
  refine ⟨steady.positive _ (List.mem_of_getElem? get), fun _ => Iff.rfl, fun r known => ?_⟩
  have after : base + words (code.take n) + entry.2 = base + words (code.take (n + 1)) := by
    rw [List.take_add_one, get, words_append]; simp [words, Nat.add_assoc]
  rcases steady.step n entry get r with ⟨writes, stop, most, other, effect, same⟩ | ⟨effect, same, plain, exit, spares⟩
  · refine .inl ⟨writes, stop, by rwa [length], ?_, ?_, ?_, ?_⟩
    · rw [place stop most]
      intro equal
      have equal : words (code.take stop) = words (code.take n) := by simpa using equal
      rcases Nat.lt_or_gt_of_ne other with less | less
      · have := up stop n less low.le; omega
      · have := up n stop less most; omega
    · simpa only [far, block_entries] using effect
    · rw [place stop most]
      show entry.1.effect r (base + words (code.take n) + entry.2) = _
      rw [after]; exact effect base
    · rw [place stop most]
      exact known.keeps fun fact mem => same _ (inside fact mem)
  · refine .inr ⟨effect, same, same, plain, exit, ?_, ?_, spares⟩
    · rw [place _ low]; exact after.symm
    · rw [place _ low]; exact known

theorem nonzero {n : Nat} (small : n < 2 ^ 32) : SCmp.lgU32.eval (BitVec.ofNat 32 n) 0 = decide (n ≠ 0) := by
  have : (BitVec.ofNat 32 n = 0) ↔ n = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]; rfl
  simp only [SCmp.eval, bne, ne_eq, decide_not]
  congr 1
  rw [Bool.eq_iff_iff]
  simpa using this

/-- `s[counter]` may change, as the facts do not speak of it. -/
theorem Holds.set {facts : List (Nat × Word)} {r : Regs} {counter : Nat} (h : Holds facts r) (away : counter ∉ facts.map Prod.fst)
    (value : Word) (more : List RegWrite) (scc : ∀ write ∈ more, ∃ flag, write = .scc flag) : Holds facts (r.setAll (.s counter value :: more)) ∧
      (r.setAll (.s counter value :: more)).sgpr counter = value := by
  have same : ∀ (more : List RegWrite) (r : Regs), (∀ write ∈ more, ∃ flag, write = .scc flag) → (r.setAll more).sgpr = r.sgpr := by
    intro more
    induction more with
    | nil => exact fun _ _ => rfl
    | cons write more ih =>
      intro r all
      obtain ⟨flag, rfl⟩ := all _ (.head _)
      exact ih (r.set (.scc flag)) fun write mem => all write (.tail _ mem)
  have step : (r.setAll (.s counter value :: more)).sgpr = Function.update r.sgpr counter value :=
    same more (r.set (.s counter value)) scc
  refine ⟨h.keeps fun fact mem => ?_, by rw [step]; exact Function.update_self ..⟩
  rw [step]
  exact Function.update_of_ne (fun equal => away (List.mem_map.2 ⟨fact, mem, equal⟩)) _ _

theorem nest_flow {kept : List Nat} (nest : Nest) : ∀ (base : Nat) (facts : List (Nat × Word)), nest.Proper kept facts →
    (∀ fact ∈ facts, fact.1 ∈ kept) → AllFlow kept (nest.items base facts) (base + words nest.code, Holds facts) := by
  induction nest with
  | block code => exact fun base facts proper inside => block_flow proper base inside
  | seq first second ih ih' =>
    intro base facts proper inside
    rw [Nest.items, Nest.code, words_append, ← Nat.add_assoc]
    refine .append ?_ (ih' _ facts proper.2 inside)
    rw [items_first]
    exact ih base facts proper.1 inside
  | loop counter source turns body ih =>
    intro base facts proper inside
    obtain ⟨mine, away, from_, small, proper⟩ := proper
    have size : words (Nest.loop counter source turns body).code = words body.code + 6 := by
      simp only [Nest.code, words_append]; simp [words, enter, again]; omega
    rw [Nest.items, size]
    set known := Holds facts
    set body' := fun left => body.items (base + 3) ((counter, BitVec.ofNat 32 left) :: facts)
    set last : Nat × (Regs → Prop) := (base + (words body.code + 6), known)
    -- where the turns start
    have first (left : Nat) : spot (turnItems body' (base + 3 + words body.code) counter (words body.code + 3) known left) last 0 =
        if left = 0 then last else (base + 3, Holds ((counter, BitVec.ofNat 32 left) :: facts)) := by
      cases left with
      | zero => rfl
      | succ left =>
        rw [turnItems, spot_left (Nat.zero_le _), ite_eq_right (Nat.succ_ne_zero _)]
        have : spot (againItems (base + 3 + words body.code) counter (words body.code + 3) left known ++
            turnItems body' (base + 3 + words body.code) counter (words body.code + 3) known left) last 0 =
            (base + 3 + words body.code, Holds ((counter, BitVec.ofNat 32 (left + 1)) :: facts)) := by
          refine Prod.ext rfl (funext fun r => propext ?_)
          exact holds_cons.symm
        rw [this]
        exact items_first body (base + 3) _
    have turnsFlow : ∀ left < 2 ^ 32, AllFlow kept (turnItems body' (base + 3 + words body.code) counter (words body.code + 3) known left) last := by
      intro left
      induction left with
      | zero => exact fun _ n item get => by simp [turnItems] at get
      | succ left more =>
        intro low
        have less : left < 2 ^ 32 := by omega
        rw [turnItems]
        refine .append ?_ (.append ?_ (more less))
        · have : spot (againItems (base + 3 + words body.code) counter (words body.code + 3) left known ++
              turnItems body' (base + 3 + words body.code) counter (words body.code + 3) known left) last 0 =
              (base + 3 + words body.code, Holds ((counter, BitVec.ofNat 32 (left + 1)) :: facts)) := by
            refine Prod.ext rfl (funext fun r => propext ?_)
            exact holds_cons.symm
          rw [this]
          exact ih (base + 3) _ (proper _) (List.forall_mem_cons.2 ⟨mine, inside⟩)
        · rw [first left]
          intro n item get
          have short : n < 3 := (List.getElem?_eq_some_iff.1 get).1
          interval_cases n <;> cases get
          · refine ⟨Nat.succ_pos _, fun _ => Iff.rfl, fun r h => .inl ⟨_, 1, Nat.le_add_left 1 2, by simp [spot, againItems], fun start => rfl, rfl, ?_⟩⟩
            have value : SOp2.subU32.eval (r.sgpr counter) 1 = BitVec.ofNat 32 left := by
              rw [h.2]
              show BitVec.ofNat 32 (left + 1) - 1 = _
              rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
            have := h.1.set away (SOp2.subU32.eval (r.sgpr counter) 1) [.scc (SOp2.subU32.carry (r.sgpr counter) 1 r.scc)] (by simp)
            exact ⟨this.1, this.2.trans value⟩
          · refine ⟨Nat.succ_pos _, fun _ => Iff.rfl, fun r h => .inl ⟨_, 2, Nat.le_add_left 2 1, by simp [spot, againItems], fun start => rfl, rfl, h.1, h.2, ?_⟩⟩
            show SCmp.lgU32.eval (r.sgpr counter) 0 = _
            rw [h.2]; exact nonzero less
          · refine ⟨Nat.succ_pos _, fun _ => Iff.rfl, fun r h => .inl ⟨[], 3, le_rfl, ?_, fun start => ?_, ?_, ?_⟩⟩
            · show (if left = 0 then last else _).1 ≠ base + 3 + words body.code + 2
              split <;> simp only [last] <;> omega
            · show (Instr.cbranch .scc1 0).effect r (start + 3) = _
              simp only [Instr.effect, Int.add_zero, Int.toNat_natCast, ite_self]; rfl
            · show (Instr.cbranch .scc1 (-((words body.code + 3 : Nat) : Int))).effect r (base + 3 + words body.code + 2 + 1) = .regs [] (if left = 0 then last else _).1
              have := h.2.2
              simp only [Instr.effect, Cond.eval, this]
              by_cases zero : left = 0
              · simp [zero, last]; omega
              · simp only [zero, ne_eq, not_false_eq_true, decide_true, ite_true, ite_false]
                congr 1; omega
            · show (if left = 0 then last else _).2 r
              by_cases zero : left = 0
              · rw [ite_eq_left zero]; exact h.1
              · rw [ite_eq_right zero]; exact holds_cons.2 ⟨h.1, h.2.1⟩
    refine .append ?_ (turnsFlow turns small)
    rw [first turns]
    intro n item get
    have short : n < 3 := (List.getElem?_eq_some_iff.1 get).1
    interval_cases n <;> cases get
    · refine ⟨Nat.succ_pos _, fun _ => Iff.rfl, fun r h => .inl ⟨_, 1, Nat.le_add_left 1 2, by simp [spot, enterItems], fun start => rfl, rfl, ?_⟩⟩
      have := h.set away (r.sgpr source) [] (by simp)
      exact ⟨this.1, this.2.trans (h _ from_)⟩
    · refine ⟨Nat.succ_pos _, fun _ => Iff.rfl, fun r h => .inl ⟨_, 2, Nat.le_add_left 2 1, by simp [spot, enterItems], fun start => rfl, rfl, h.1, h.2, ?_⟩⟩
      show SCmp.lgU32.eval (r.sgpr counter) 0 = _
      rw [h.2]; exact nonzero small
    · refine ⟨Nat.succ_pos _, fun _ => Iff.rfl, fun r h => .inl ⟨[], 3, le_rfl, ?_, fun start => ?_, ?_, ?_⟩⟩
      · show (if turns = 0 then last else _).1 ≠ base + 2
        split <;> simp only [last] <;> omega
      · show (Instr.cbranch .scc0 0).effect r (start + 3) = _
        simp only [Instr.effect, Int.add_zero, Int.toNat_natCast, ite_self]; rfl
      · show (Instr.cbranch .scc0 ((words body.code + 3 : Nat) : Int)).effect r (base + 2 + 1) = .regs [] (if turns = 0 then last else _).1
        have := h.2.2
        simp only [Instr.effect, Cond.eval, this]
        by_cases zero : turns = 0
        · simp only [zero, last, ne_eq, not_true_eq_false, decide_false, Bool.not_false, ite_true]
          congr 1; omega
        · simp [zero]
      · show (if turns = 0 then last else _).2 r
        by_cases zero : turns = 0
        · rw [ite_eq_left zero]; exact h.1
        · rw [ite_eq_right zero]; exact holds_cons.2 ⟨h.1, h.2.1⟩

/-! ### The program of a wave -/

theorem lays_head {program : Program} : ∀ {first rest : List (Instr × Nat)} {pc : Nat}, Lays program pc (first ++ rest) → Lays program pc first
  | [], _, _, _ => trivial
  | _ :: _, _, _, laid => ⟨laid.1, lays_head laid.2⟩

theorem lays_get {program : Program} : ∀ {code : List (Instr × Nat)} {pc n : Nat} {entry : Instr × Nat}, Lays program pc code →
    code[n]? = some entry → program (pc + words (code.take n)) = some entry
  | [], _, _, _, _, get => by simp at get
  | first :: code, pc, 0, entry, laid, get => by cases get; exact laid.1
  | first :: code, pc, n + 1, entry, laid, get => by
    have := lays_get laid.2 (n := n) get
    rwa [List.take_succ_cons, words_cons, ← Nat.add_assoc]

theorem items_own {program : Program} (nest : Nest) : ∀ base facts, Lays program base nest.code → ∀ item ∈ nest.items base facts,
    program item.place = some (item.own, item.size) := by
  induction nest with
  | block code =>
    intro base facts laid item mem
    obtain ⟨n, low, rfl⟩ := List.mem_mapIdx.1 mem
    exact lays_get laid (List.getElem?_eq_getElem low)
  | seq first second ih ih' =>
    intro base facts laid item mem
    rcases List.mem_append.1 mem with mem | mem
    · exact ih base facts (lays_head laid) item mem
    · exact ih' _ facts laid.tail item mem
  | loop counter source turns body ih =>
    intro base facts laid item mem
    have laid' : Lays program base (enter counter source (words body.code + 3) ++ (body.code ++ again counter (words body.code + 3))) := by
      rw [← List.append_assoc]; exact laid
    have rest : Lays program (base + 3) (body.code ++ again counter (words body.code + 3)) := laid'.tail
    have before := lays_head laid'
    have own := lays_head rest
    have behind : Lays program (base + 3 + words body.code) (again counter (words body.code + 3)) := rest.tail
    have parts := List.mem_append.1 mem
    clear mem
    rcases parts with mem | mem
    · simp only [enterItems, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact before.1
      · exact before.2.1
      · exact before.2.2.1
    · clear laid laid'
      change item ∈ turnItems (fun left => body.items (base + 3) ((counter, BitVec.ofNat 32 left) :: facts)) (base + 3 + words body.code) counter
        (words body.code + 3) (Holds facts) turns at mem
      generalize words body.code + 3 = back at mem behind
      clear rest
      induction turns with
      | zero => cases mem
      | succ left more =>
        rcases List.mem_append.1 mem with mem | mem
        · exact ih _ _ own item mem
        rcases List.mem_append.1 mem with mem | mem
        · simp only [againItems, List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl
          · exact behind.1
          · exact behind.2.1
          · exact behind.2.2.1
        · exact more mem

/-- The list of a wave with its end. -/
def whole (nest : Nest) (base : Nat) (facts : List (Nat × Word)) : List Item :=
  nest.items base facts ++ [⟨.endpgm, .endpgm, 1, base + words nest.code, Holds facts⟩]

def outside : Nat × (Regs → Prop) := (0, fun _ => False)

def Spares (kept : List Nat) (op : Pending) : Prop := ∀ views (r : Regs), ∀ s ∈ kept, (r.setAll (op.loaded views)).sgpr s = r.sgpr s

/-- Where a wave is, and what is known of it. -/
structure Runs (kept : List Nat) (items : List Item) (begin : Nat) (w : Wave) : Prop where
  spares : ∀ op ∈ w.outstanding, Spares kept op
  at_ : w.status = .done ∨ ∃ n < items.length, w.pc = begin + far items n ∧ (spot items outside n).2 w.regs

/-- The knowledge speaks of the registers of `kept` and of `SCC`. -/
def Depends (kept : List Nat) (known : Regs → Prop) : Prop :=
  ∀ r r' : Regs, (∀ s ∈ kept, r'.sgpr s = r.sgpr s) → r'.scc = r.scc → known r → known r'

theorem loaded_scc (op : Pending) (views : Nat → Fin 64 → Memory) (r : Regs) : (r.setAll (op.loaded views)).scc = r.scc := by
  have all : ∀ (writes : List RegWrite) (r : Regs), (∀ write ∈ writes, ∀ flag, write ≠ .scc flag) → (r.setAll writes).scc = r.scc := by
    intro writes
    induction writes with
    | nil => exact fun _ _ => rfl
    | cons write writes ih =>
      intro r plain
      refine (ih (r.set write) fun write mem => plain write (.tail _ mem)).trans ?_
      cases write with
      | scc flag => exact absurd rfl (plain _ (.head _) flag)
      | _ => rfl
  refine all _ _ fun write mem flag => ?_
  rintro rfl
  cases op with
  | lanewise op =>
    simp only [Pending.loaded, Atomic.results, List.mem_flatMap] at mem
    obtain ⟨_, _, mem⟩ := mem
    split at mem <;> simp at mem
  | deliver dst mask values =>
    simp only [Pending.loaded] at mem
    split at mem <;> simp at mem
  | _ => simp [Pending.loaded] at mem

theorem spills_keep (op : Pending) (r : Regs) : (r.setAll op.spills).sgpr = r.sgpr ∧ (r.setAll op.spills).scc = r.scc := by
  have all : ∀ (writes : List RegWrite) (r : Regs), (∀ write ∈ writes, ∃ dst mask value, write = .v dst mask value) →
      (r.setAll writes).sgpr = r.sgpr ∧ (r.setAll writes).scc = r.scc := by
    intro writes
    induction writes with
    | nil => exact fun _ _ => ⟨rfl, rfl⟩
    | cons write writes ih =>
      intro r vector
      obtain ⟨dst, mask, value, rfl⟩ := vector _ (.head _)
      exact ih (r.set (.v dst mask value)) fun write mem => vector write (.tail _ mem)
  refine all _ _ fun write mem => ?_
  cases op with
  | deliver dst mask values =>
    simp only [Pending.spills] at mem
    split at mem
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      exact ⟨_, _, _, rfl⟩
    · cases mem
  | _ => cases mem

theorem items_depends {kept : List Nat} (nest : Nest) : ∀ base facts, nest.Proper kept facts → (∀ fact ∈ facts, fact.1 ∈ kept) →
    ∀ item ∈ nest.items base facts, Depends kept item.known := by
  have holds {facts : List (Nat × Word)} (inside : ∀ fact ∈ facts, fact.1 ∈ kept) : Depends kept (Holds facts) :=
    fun r r' same _ h => h.keeps fun fact mem => same _ (inside fact mem)
  induction nest with
  | block code =>
    intro base facts _ inside item mem
    obtain ⟨n, low, rfl⟩ := List.mem_mapIdx.1 mem
    exact holds inside
  | seq first second ih ih' =>
    intro base facts proper inside item mem
    rcases List.mem_append.1 mem with mem | mem
    · exact ih _ _ proper.1 inside item mem
    · exact ih' _ _ proper.2 inside item mem
  | loop counter source turns body ih =>
    intro base facts proper inside item mem
    obtain ⟨mine, -, -, -, proper⟩ := proper
    have known := holds inside
    have one (value : Word) : Depends kept fun r => Holds facts r ∧ r.sgpr counter = value :=
      fun r r' same scc h => ⟨known r r' same scc h.1, (same _ mine).trans h.2⟩
    have two (value : Word) (flag : Bool) : Depends kept fun r => Holds facts r ∧ r.sgpr counter = value ∧ r.scc = flag :=
      fun r r' same scc h => ⟨known r r' same scc h.1, (same _ mine).trans h.2.1, scc.trans h.2.2⟩
    have parts := List.mem_append.1 mem
    clear mem
    rcases parts with mem | mem
    · simp only [enterItems, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact known
      · exact one _
      · exact two _ _
    · change item ∈ turnItems _ _ _ _ _ turns at mem
      induction turns with
      | zero => cases mem
      | succ left more =>
        rcases List.mem_append.1 mem with mem | mem
        · exact ih _ _ (proper _) (List.forall_mem_cons.2 ⟨mine, inside⟩) item mem
        rcases List.mem_append.1 mem with mem | mem
        · simp only [againItems, List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl
          · exact one _
          · exact one _
          · exact two _ _
        · exact more mem

/-- What the list of a wave is used for. -/
structure Listed (kept : List Nat) (flat program : Program) (items : List Item) (begin : Nat) (place : Nat → Nat) : Prop where
  flat : ∀ (n : Nat) (item : Item), items[n]? = some item → flat (begin + far items n) = some (item.instr, item.size)
  program : ∀ (n : Nat) (item : Item), items[n]? = some item → program item.place = some (item.own, item.size)
  place : ∀ (n : Nat) (item : Item), items[n]? = some item → place (begin + far items n) = item.place
  depends : ∀ (n : Nat) (item : Item), items[n]? = some item → Depends kept item.known
  flow : ∀ (n : Nat) (item : Item), items[n]? = some item →
    Flows kept items outside n item ∨ item.instr = .endpgm ∧ item.own = .endpgm ∧ 0 < item.size

theorem spot_get {items : List Item} {n : Nat} {item : Item} (get : items[n]? = some item) : spot items outside n = (item.place, item.known) := by
  simp [spot, get]

/-- Where the knowledge holds there is an instruction. -/
theorem spot_known {items : List Item} {n : Nat} {r : Regs} (h : (spot items outside n).2 r) : ∃ item, items[n]? = some item := by
  cases get : items[n]? with
  | none => simp [spot, get, outside] at h
  | some item => exact ⟨item, rfl⟩

variable {kept : List Nat} {flat program : Program} {items : List Item} {begin : Nat} {place : Nat → Nat}

theorem far_next {n : Nat} {item : Item} (get : items[n]? = some item) : far items (n + 1) = far items n + item.size := by
  rw [far, List.take_add_one, words_append, List.getElem?_map, get]
  simp [far, words, Item.entry]

theorem Listed.placed (L : Listed kept flat program items begin place) {n : Nat} {r : Regs} (h : (spot items outside n).2 r) :
    place (begin + far items n) = (spot items outside n).1 := by
  obtain ⟨item, get⟩ := spot_known h
  rw [L.place n item get, spot_get get]

theorem Runs.issue (L : Listed kept flat program items begin place) {w w' : Wave} (runs : Runs kept items begin w) (step : Issue flat w w') :
    Runs kept items begin w' ∧ w'.aim place ≠ w.aim place := by
  have running : w.status = .running := by cases step <;> assumption
  rcases runs.at_ with done | ⟨n, low, pc, known⟩
  · rw [running] at done; cases done
  obtain ⟨item, get⟩ := spot_known known
  rw [spot_get get] at known
  have here := L.flat n item get
  rw [← pc] at here
  have mine : place w.pc = item.place := by rw [pc]; exact L.place n item get
  have move {to' : Nat} {v : Wave} (next : (spot items outside to').2 v.regs) (at_ : v.pc = begin + far items to')
      (other : (spot items outside to').1 ≠ item.place) : v.aim place ≠ w.aim place := fun same => by
    have := congrArg (fun v : Wave => v.pc) same
    change place v.pc = place w.pc at this
    rw [mine, at_, L.placed next] at this
    exact other this
  rcases L.flow n item get with ⟨positive, -, flow⟩ | ⟨last, -, -⟩
  · have behind : w.pc + item.size = begin + far items (n + 1) := by rw [pc, far_next get, Nat.add_assoc]
    rcases flow w.regs known with ⟨writes, stop, -, other, effect, -, next⟩ | ⟨effect, same, -, plain, exit, after, next, spares⟩
    · have effect := effect begin
      rw [← behind] at effect
      cases step with
      | regs _ fetch own =>
        cases here.symm.trans fetch
        cases effect.symm.trans own
        obtain ⟨item', get'⟩ := spot_known next
        exact ⟨⟨runs.spares, .inr ⟨stop, (List.getElem?_eq_some_iff.1 get').1, rfl, next⟩⟩, move (to' := stop) next rfl other⟩
      | memory _ fetch own | wait _ fetch own | barrier _ fetch own | exit _ fetch own =>
        cases here.symm.trans fetch
        cases effect.symm.trans own
    · obtain ⟨item', get'⟩ := spot_known next
      have low' := (List.getElem?_eq_some_iff.1 get').1
      have other : (spot items outside (n + 1)).1 ≠ item.place := by rw [after]; omega
      cases step with
      | regs _ fetch own => cases here.symm.trans fetch; exact absurd ((same _).symm.trans own) (plain _ _)
      | @memory _ _ queue op _ fetch own =>
        cases here.symm.trans fetch
        have next : (spot items outside (n + 1)).2 (w.enqueue queue op).regs := by
          have regs : (w.enqueue queue op).regs = w.regs.setAll op.spills := by cases queue <;> rfl
          obtain ⟨sgpr, scc⟩ := spills_keep op w.regs
          rw [spot_get get'] at next ⊢
          rw [regs]
          exact L.depends _ item' get' _ _ (fun s _ => congrFun sgpr s) scc next
        refine ⟨⟨fun old mem => ?_, .inr ⟨n + 1, low', behind, next⟩⟩, move (to' := n + 1) next behind other⟩
        have : old = op ∨ old ∈ w.outstanding := by
          cases queue <;> simp only [Wave.enqueue, Wave.outstanding, List.mem_append, List.mem_singleton] at mem ⊢ <;> tauto
        rcases this with rfl | mem
        · exact spares queue old ((same _).symm.trans own)
        · exact runs.spares old mem
      | wait _ fetch own waited =>
        cases here.symm.trans fetch
        exact ⟨⟨runs.spares, .inr ⟨n + 1, low', behind, next⟩⟩, move (to' := n + 1) next behind other⟩
      | barrier _ fetch own =>
        cases here.symm.trans fetch
        exact ⟨⟨runs.spares, .inr ⟨n + 1, low', behind, next⟩⟩, move (to' := n + 1) next behind other⟩
      | exit _ fetch own => cases here.symm.trans fetch; exact absurd ((same _).symm.trans own) exit
  · rw [last] at here
    cases step with
    | exit =>
      refine ⟨⟨runs.spares, .inl rfl⟩, fun same => ?_⟩
      have := congrArg (fun v : Wave => v.status) same
      change Status.done = w.status at this
      rw [running] at this; cases this
    | regs _ fetch own | memory _ fetch own | wait _ fetch own | barrier _ fetch own => cases here.symm.trans fetch; cases own

theorem Runs.complete (L : Listed kept flat program items begin place) {w rest : Wave} {op : Pending} (runs : Runs kept items begin w)
    (member : op ∈ w.outstanding) (views : Nat → Fin 64 → Memory) (regs : rest.regs = w.regs) (pc : rest.pc = w.pc)
    (status : rest.status = w.status) (left : ∀ other ∈ rest.outstanding, other ∈ w.outstanding) :
    Runs kept items begin { rest with regs := rest.regs.setAll (op.loaded views) } := by
  refine ⟨fun other mem => runs.spares other (left other mem), ?_⟩
  rcases runs.at_ with done | ⟨n, low, here, known⟩
  · exact .inl (status.trans done)
  · refine .inr ⟨n, low, pc.trans here, ?_⟩
    obtain ⟨item, get⟩ := spot_known known
    rw [spot_get get] at known ⊢
    rw [regs]
    exact L.depends n item get _ _ (runs.spares op member views w.regs) (loaded_scc op views w.regs) known

theorem Runs.matches (L : Listed kept flat program items begin place) {w : Wave} (runs : Runs kept items begin w) (running : w.status = .running) :
    Matches flat program place w := by
  rcases runs.at_ with done | ⟨n, low, pc, known⟩
  · rw [running] at done; cases done
  obtain ⟨item, get⟩ := spot_known known
  rw [spot_get get] at known
  have here := L.flat n item get
  rw [← pc] at here
  have mine : place w.pc = item.place := by rw [pc]; exact L.place n item get
  have theirs := L.program n item get
  have behind : w.pc + item.size = begin + far items (n + 1) := by rw [pc, far_next get, Nat.add_assoc]
  unfold Matches
  rw [mine, here, theirs]
  rcases L.flow n item get with ⟨positive, blocked, flow⟩ | ⟨last, last', -⟩
  · rcases flow w.regs known with ⟨writes, stop, -, other, effect, own, next⟩ | ⟨effect, same, own, plain, exit, after, next, spares⟩
    · have effect := effect begin
      rw [← behind] at effect
      refine ⟨?_, fun never _ => absurd effect (never _ _), blocked w⟩
      show item.own.effect w.regs (item.place + item.size) = (item.instr.effect w.regs (w.pc + item.size)).aim place
      rw [own, effect, Effect.aim, L.placed next]
    · refine ⟨?_, fun _ _ => ?_, blocked w⟩
      · show item.own.effect w.regs (item.place + item.size) = (item.instr.effect w.regs (w.pc + item.size)).aim place
        rw [own, same]
        cases effect with
        | regs writes pc => exact absurd rfl (plain _ _)
        | _ => rfl
      · show place (w.pc + item.size) = item.place + item.size
        rw [behind, L.placed next, after]
  · rw [last, last']
    exact ⟨rfl, fun _ plain => absurd rfl plain, Iff.rfl⟩

theorem far_up {items : List Item} (positive : ∀ item ∈ items, 0 < item.size) {m n : Nat} (less : m < n) (low : n ≤ items.length) :
    far items m < far items n :=
  words_up (by simpa [Item.entry] using positive) less (by simpa using low)

/-- The straight code of a wave, wherever it is laid. -/
theorem listed {nest : Nest} {base : Nat} {facts : List (Nat × Word)} (proper : nest.Proper kept facts)
    (inside : ∀ fact ∈ facts, fact.1 ∈ kept) (laid : Lays program base (nest.code ++ [(.endpgm, 1)]))
    (flat_ : Lays flat begin (nest.straight ++ [(.endpgm, 1)])) :
    (∃ place, Listed kept flat program (whole nest base facts) begin place) ∧ (∀ item ∈ whole nest base facts, 0 < item.size) ∧
      spot (whole nest base facts) outside 0 = (base, Holds facts) := by
  have entries : (whole nest base facts).map Item.entry = nest.straight ++ [(.endpgm, 1)] := by
    rw [whole, List.map_append, items_entries]; rfl
  have parts {n : Nat} {item : Item} (get : (whole nest base facts)[n]? = some item) :
      (n < (nest.items base facts).length ∧ (nest.items base facts)[n]? = some item) ∨
        item = ⟨.endpgm, .endpgm, 1, base + words nest.code, Holds facts⟩ := by
    by_cases low : n < (nest.items base facts).length
    · rw [whole, List.getElem?_append_left low] at get; exact .inl ⟨low, get⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
      rw [whole, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at get
      have := List.mem_of_getElem? get
      exact .inr (List.mem_singleton.1 this)
  have flows := nest_flow nest base facts proper inside
  have flow (n : Nat) (item : Item) (get : (whole nest base facts)[n]? = some item) :
      Flows kept (whole nest base facts) outside n item ∨ item.instr = .endpgm ∧ item.own = .endpgm ∧ 0 < item.size := by
    rcases parts get with ⟨low, get⟩ | rfl
    · exact .inl (Flows.left low (flows n item get))
    · exact .inr ⟨rfl, rfl, Nat.one_pos⟩
  have positive : ∀ item ∈ whole nest base facts, 0 < item.size := fun item mem => by
    obtain ⟨n, get⟩ := List.mem_iff_getElem?.1 mem
    exact (flow n item get).elim And.left fun h => h.2.2
  have unique {m n : Nat} (hm : m < (whole nest base facts).length) (hn : n < (whole nest base facts).length)
      (same : begin + far (whole nest base facts) m = begin + far (whole nest base facts) n) : m = n := by
    rcases Nat.lt_trichotomy m n with less | rfl | less
    · have := far_up positive less hn.le; omega
    · rfl
    · have := far_up positive less hm.le; omega
  refine ⟨?_, positive, ?_⟩
  · classical
    refine ⟨fun pc => if h : ∃ n < (whole nest base facts).length, pc = begin + far (whole nest base facts) n then
      (spot (whole nest base facts) outside h.choose).1 else 0, ?_, ?_, ?_, ?_, flow⟩
    · intro n item get
      have : (nest.straight ++ [(Instr.endpgm, 1)])[n]? = some item.entry := by rw [← entries, List.getElem?_map, get]; rfl
      have := lays_get flat_ this
      rwa [← entries] at this
    · intro n item get
      rcases parts get with ⟨low, get⟩ | rfl
      · exact items_own nest base facts (lays_head laid) item (List.mem_of_getElem? get)
      · exact laid.tail.1
    · intro n item get
      have low := (List.getElem?_eq_some_iff.1 get).1
      have h : ∃ n' < (whole nest base facts).length, begin + far (whole nest base facts) n = begin + far (whole nest base facts) n' := ⟨n, low, rfl⟩
      simp only [dif_pos h]
      rw [← unique low h.choose_spec.1 h.choose_spec.2, spot_get get]
    · intro n item get
      rcases parts get with ⟨low, get⟩ | rfl
      · exact items_depends nest base facts proper inside item (List.mem_of_getElem? get)
      · exact fun r r' same _ h => h.keeps fun fact mem => same _ (inside fact mem)
  · rw [whole, spot_left (Nat.zero_le _)]
    exact items_first nest base facts

/-- One program for the code of all. -/
theorem lay_all {ι : Type} [Fintype ι] (own : ι → List (Instr × Nat)) (positive : ∀ i, ∀ entry ∈ own i, 0 < entry.2) :
    ∃ (program : Program) (pc : ι → Nat), ∀ i, Lays program (pc i) (own i) := by
  let all := (Finset.univ : Finset ι).toList.flatMap own
  have places (i : ι) : ∃ pc, Lays (layout all) pc (own i) := by
    obtain ⟨before, after, split⟩ := List.append_of_mem (Finset.mem_toList.mpr (Finset.mem_univ i))
    have parts : all = before.flatMap own ++ (own i ++ after.flatMap own) := by
      show (Finset.univ.toList).flatMap _ = _
      rw [split, List.flatMap_append, List.flatMap_cons]
    refine ⟨_, parts ▸ layout_lays _ _ _ fun entry mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨j, -, mem⟩ := List.mem_flatMap.mp mem
      exact positive j entry mem
    · exact positive i entry mem
  choose pc laid using places
  exact ⟨layout all, pc, laid⟩

theorem nest_expected : NestExpected := by
  intro Group _ _ waves program nest kept facts start starts
  let own (i : Group × Fin waves) : List (Instr × Nat) := (nest i.1 i.2).straight ++ [(.endpgm, 1)]
  have positive (i : Group × Fin waves) : ∀ entry ∈ own i, 0 < entry.2 := by
    have := nest_flow (nest i.1 i.2) 0 (facts i.1 i.2) (starts.proper i.1 i.2) (starts.inside i.1 i.2)
    intro entry mem
    rcases List.mem_append.1 mem with mem | mem
    · rw [← items_entries (nest i.1 i.2) 0 (facts i.1 i.2)] at mem
      obtain ⟨item, known, rfl⟩ := List.mem_map.1 mem
      obtain ⟨n, get⟩ := List.mem_iff_getElem?.1 known
      exact (this n item get).1
    · rw [List.mem_singleton.1 mem]; exact Nat.one_pos
  obtain ⟨flat, pc, laid⟩ := lay_all own positive
  have lists (g : Group) (i : Fin waves) := listed (starts.proper g i) (starts.inside g i) (starts.laid g i) (laid (g, i))
  choose place L using fun g i => (lists g i).1
  let items (g : Group) (i : Fin waves) := whole (nest g i) (start.wave g i).pc (facts g i)
  let begin : Machine Group waves := { start with wave := fun g i => { start.wave g i with pc := pc (g, i) } }
  have first (g : Group) (i : Fin waves) : (spot (items g i) outside 0).2 (start.wave g i).regs := by
    rw [(lists g i).2.2]; exact starts.holds g i
  have runs (g : Group) (i : Fin waves) : Runs kept (items g i) (pc (g, i)) (begin.wave g i) := by
    obtain ⟨item, get⟩ := spot_known (first g i)
    refine ⟨fun op mem => ?_, .inr ⟨0, (List.getElem?_eq_some_iff.1 get).1, by simp [begin, far, words], first g i⟩⟩
    have : (start.wave g i).outstanding = [] := starts.idle g i
    rw [show (begin.wave g i).outstanding = (start.wave g i).outstanding from rfl, this] at mem
    cases mem
  obtain ⟨holds, unrolls⟩ := local_expected Group waves program flat place begin (fun g i => Runs kept (items g i) (pc (g, i))) runs
    (fun g i w w' runs step => (runs.issue (L g i) step).1)
    (fun g i w op rest writes runs member ⟨views, same⟩ regs pc status left => same ▸ runs.complete (L g i) member views regs pc status left)
    (fun g i w runs waits => ⟨runs.spares, runs.at_.elim (fun done => by rw [waits] at done; cases done) .inr⟩)
  refine ⟨flat, place, begin, ?_, fun g i => laid (g, i), unrolls fun g i w runs running => runs.matches (L g i) running,
    fun m reach g i w step => ((holds m reach g i).issue (L g i) step).2⟩
  have waves_ : start.wave = (aim place begin).wave := by
    funext g i
    have := (L g i).placed (first g i)
    have at_ : place g i (pc (g, i)) = (start.wave g i).pc := by
      rw [(lists g i).2.2] at this
      simpa [far, words] using this
    show start.wave g i = { start.wave g i with pc := place g i (pc (g, i)) }
    rw [at_]
  cases start
  simp only [aim, Machine.mk.injEq]
  exact ⟨rfl, rfl, waves_, rfl⟩

theorem written_expected : WrittenExpected := by
  have effects (dst : Nat) (r : Regs) (next : Nat) : (Instr.smov dst (.lit 1)).effect r next = .regs [.s dst 1] next := rfl
  constructor
  · intro proper
    obtain ⟨-, -, -, -, body⟩ := proper
    rcases (body 0).step 0 _ rfl ⟨fun _ => 0, fun _ => Vector.replicate 64 0, false⟩ with ⟨writes, stop, -, -, effect, same⟩ | ⟨effect, same, plain, -⟩
    · have := effect 0
      rw [effects] at this
      injection this with this
      have := same 3 (by simp)
      subst writes
      simp [Regs.setAll, Regs.set] at this
    · exact plain _ 0 ((same 0).symm.trans (effects ..))
  · refine ⟨by simp, by simp, by simp, by decide, fun left => ⟨by simp, fun n entry get r => ?_⟩⟩
    have low : n < 1 := (List.getElem?_eq_some_iff.1 get).1
    interval_cases n
    cases get
    refine .inl ⟨[.s 5 1], 1, le_rfl, by decide, fun start => rfl, fun s mem => ?_⟩
    have : s ≠ 5 := by rintro rfl; simp at mem
    simp [Regs.setAll, Regs.set, this]

end AMDGPU.Unroll
