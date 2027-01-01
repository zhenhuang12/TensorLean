import AMDGPU.Reconstruct.PipelineCheckSpec
import AMDGPU.Reconstruct.Pipeline
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Bitwise

/-! Proofs of the statements in `PipelineCheckSpec`. -/

namespace AMDGPU.Pipeline

namespace Listing

/-! ### The algorithm of Warshall -/

/-- There is a path from `a` to `b` whose inner vertices are below `k`. -/
def Path (E : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, a, b => E a b
  | k + 1, a, b => Path E k a b ∨ Path E k a k ∧ Path E k k b

theorem Path.join {E : Nat → Nat → Prop} : ∀ {k a b c : Nat}, Path E k a c → Path E k c b → c < k → Path E k a b
  | 0, _, _, _, _, _, low => absurd low (Nat.not_lt_zero _)
  | k + 1, a, b, c, first, second, low => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 low with below | rfl
    · rcases first with first | ⟨first, middle⟩ <;> rcases second with second | ⟨second, last⟩
      · exact .inl (first.join second below)
      · exact .inr ⟨first.join second below, last⟩
      · exact .inr ⟨first, middle.join second below⟩
      · exact .inr ⟨first, last⟩
    · have into : Path E c a c := first.elim id And.left
      have from_ : Path E c c b := second.elim id And.right
      exact .inr ⟨into, from_⟩

theorem Path.sound {E : Nat → Nat → Prop} : ∀ {k a b : Nat}, Path E k a b → Relation.TransGen E a b
  | 0, _, _, h => .single h
  | _ + 1, _, _, .inl h => h.sound
  | _ + 1, _, _, .inr h => h.1.sound.trans h.2.sound

theorem Path.mono {E : Nat → Nat → Prop} {a b : Nat} (k : Nat) (h : E a b) : Path E k a b := by
  induction k with
  | zero => exact h
  | succ _ ih => exact .inl ih

theorem path_iff {E : Nat → Nat → Prop} {n : Nat} (bound : ∀ a b, E a b → a < n) (a b : Nat) :
    Path E n a b ↔ Relation.TransGen E a b := by
  refine ⟨Path.sound, fun h => ?_⟩
  induction h with
  | single h => exact .mono n h
  | tail _ h ih => exact ih.join (.mono n h) (bound _ _ h)

theorem through_get (sets : List Nat) (k a b : Nat) :
    ((through sets k).getD b 0).testBit a =
      ((sets.getD b 0).testBit a || (sets.getD b 0).testBit k && (sets.getD k 0).testBit a) := by
  simp only [through, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : sets[b]? with
  | none => simp
  | some set => by_cases on : set.testBit k <;> simp [on]

theorem closure_get {E : Nat → Nat → Prop} {sets : List Nat} (h : ∀ a b, (sets.getD b 0).testBit a = true ↔ E a b) (n a b : Nat) :
    (((List.range n).foldl through sets).getD b 0).testBit a = true ↔ Path E n a b := by
  induction n generalizing a b with
  | zero => exact h a b
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, through_get]
    simp only [Bool.or_eq_true, Bool.and_eq_true, ih, Path]
    tauto

/-! ### The actions and their numbers -/

variable {L : Listing}

theorem mem_rows {r : (Nat × Nat) × Act × Nat} :
    r ∈ L.rows ↔ ∃ wave, L.waves[r.1.1]? = some wave ∧ wave[r.1.2]? = some r.2 := by
  obtain ⟨⟨i, k⟩, entry⟩ := r
  simp only [rows, List.mem_flatMap, List.mem_map, Prod.mk.injEq, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨wave, _, here, a, _, _, there, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨wave, here, there⟩
  · rintro ⟨wave, here, there⟩
    exact ⟨wave, i, here, entry.1, entry.2, k, there, ⟨rfl, rfl⟩, rfl⟩

/-- An action as an event of the model. -/
theorem rows_event {r : (Nat × Nat) × Act × Nat} (h : r ∈ L.rows) :
    ∃ i : Fin L.waves.length, r.1.1 = i ∧ L.model.act (i, r.1.2) = some r.2.1 ∧ L.plan.num (i, r.1.2) = r.2.2 := by
  obtain ⟨wave, here, there⟩ := mem_rows.1 h
  obtain ⟨low, same⟩ := List.getElem?_eq_some_iff.1 here
  refine ⟨⟨_, low⟩, rfl, ?_, ?_⟩
  · simp [Model.act, model, same, there]
  · simp [plan, same, there]

theorem event_rows {i : Fin L.waves.length} {k : Nat} {a : Act} (h : L.model.act (i, k) = some a) :
    ((i.val, k), a, L.plan.num (i, k)) ∈ L.rows := by
  obtain ⟨entry, there, rfl⟩ : ∃ entry, L.waves[i][k]? = some entry ∧ entry.1 = a := by
    simpa [Model.act, model] using h
  refine mem_rows.2 ⟨L.waves[i], by simp, ?_⟩
  simp only [plan, Fin.getElem_fin] at there ⊢
  simp [there]

theorem rows_act {i : Fin L.waves.length} {k : Nat} {a : Act} {n : Nat} (h : ((i.val, k), a, n) ∈ L.rows) :
    L.model.act (i, k) = some a ∧ L.plan.num (i, k) = n := by
  obtain ⟨j, same, act, num⟩ := rows_event h
  obtain rfl : i = j := Fin.ext same
  exact ⟨act, num⟩

theorem forall_rows {P : (Nat × Nat) × Act × Nat → Prop} :
    (∀ r ∈ L.rows, P r) ↔ ∀ (i : Fin L.waves.length) k a, L.model.act (i, k) = some a → P ((i.val, k), a, L.plan.num (i, k)) := by
  refine ⟨fun h i k a act => h _ (event_rows act), fun h r mem => ?_⟩
  obtain ⟨i, same, act, num⟩ := rows_event mem
  have := h i _ _ act
  rwa [num, ← same] at this

theorem exists_rows {P : (Nat × Nat) × Act × Nat → Prop} :
    (∃ r ∈ L.rows, P r) ↔ ∃ (i : Fin L.waves.length) (k : Nat) (a : Act), L.model.act (i, k) = some a ∧ P ((i.val, k), a, L.plan.num (i, k)) := by
  refine ⟨fun ⟨r, mem, h⟩ => ?_, fun ⟨i, k, a, act, h⟩ => ⟨_, event_rows act, h⟩⟩
  obtain ⟨i, same, act, num⟩ := rows_event mem
  refine ⟨i, _, _, act, ?_⟩
  rwa [num, ← same]

theorem code_inj {a b : Nat × Nat} (ha : a.1 < L.waves.length) (hb : b.1 < L.waves.length) (h : L.code a = L.code b) : a = b := by
  have first := congrArg (· % L.waves.length) h
  have second := congrArg (· / L.waves.length) h
  simp only [code, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at first
  simp only [code, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt ha), Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.zero_add] at second
  exact Prod.ext first second

theorem le_foldl_max (list : List Nat) (start : Nat) : start ≤ list.foldl max start ∧ ∀ n ∈ list, n ≤ list.foldl max start := by
  induction list generalizing start with
  | nil => simp
  | cons m list ih =>
    obtain ⟨low, all⟩ := ih (max start m)
    exact ⟨(le_max_left _ _).trans low, List.forall_mem_cons.2 ⟨(le_max_right _ _).trans low, all⟩⟩

theorem rows_lt {r : (Nat × Nat) × Act × Nat} (h : r ∈ L.rows) : r.1.1 < L.waves.length ∧ L.code r.1 < L.size := by
  obtain ⟨wave, here, there⟩ := mem_rows.1 h
  have low := (List.getElem?_eq_some_iff.1 here).1
  have short := (List.getElem?_eq_some_iff.1 there).1
  have most := (le_foldl_max (L.waves.map List.length) 0).2 _ (List.mem_map_of_mem (List.mem_of_getElem? here))
  refine ⟨low, ?_⟩
  calc L.code r.1 < L.waves.length + L.waves.length * r.1.2 := Nat.add_lt_add_right low _
    _ = L.waves.length * (r.1.2 + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ L.size := Nat.mul_le_mul_left _ (by omega)

/-! ### The sets -/

theorem foldl_bits {α : Type} (list : List α) (p : α → Bool) (f : α → Nat) (start n : Nat) :
    (list.foldl (fun set a => if p a then set ||| 1 <<< f a else set) start).testBit n = true ↔
      start.testBit n = true ∨ ∃ a ∈ list, p a = true ∧ f a = n := by
  induction list generalizing start with
  | nil => simp
  | cons a list ih =>
    rw [List.foldl_cons, ih]
    by_cases h : p a
    · simp only [h, ite_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
        List.mem_cons, exists_eq_or_imp, true_and]
      tauto
    · simp [h]

theorem foldl_set {α : Type} (list : List α) (f g : α → Nat) (start : List Nat) (n : Nat) (inj : ∀ a ∈ list, ∀ b ∈ list, f a = f b → a = b)
    (bound : ∀ a ∈ list, f a < start.length) :
    (∀ a ∈ list, (list.foldl (fun sets a => sets.set (f a) (g a)) start).getD (f a) 0 = g a) ∧
      ((∀ a ∈ list, f a ≠ n) → (list.foldl (fun sets a => sets.set (f a) (g a)) start).getD n 0 = start.getD n 0) := by
  induction list using List.reverseRecOn with
  | nil => simp
  | append_singleton list b ih =>
    obtain ⟨at_, off⟩ := ih (fun a ha c hc => inj a (by simp [ha]) c (by simp [hc])) fun a ha => bound a (by simp [ha])
    have length : ∀ l : List α, (l.foldl (fun sets a => sets.set (f a) (g a)) start).length = start.length := fun l => by
      induction l using List.reverseRecOn <;> simp_all
    have low := bound b (by simp)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD] at at_ off ⊢
    refine ⟨fun a ha => ?_, fun none => ?_⟩
    · by_cases same : f b = f a
      · obtain rfl := inj b (by simp) a ha same
        simp [length, low]
      · rw [List.getElem?_set_ne same]
        rcases List.mem_append.1 ha with ha | ha
        · exact at_ a ha
        · simp only [List.mem_singleton] at ha
          exact absurd (ha ▸ rfl) same
    · rw [List.getElem?_set_ne (none b (by simp))]
      exact off fun a ha => none a (by simp [ha])

theorem rows_inj {a b : (Nat × Nat) × Act × Nat} (ha : a ∈ L.rows) (hb : b ∈ L.rows) (h : L.code a.1 = L.code b.1) : a = b := by
  have same := code_inj (rows_lt ha).1 (rows_lt hb).1 h
  obtain ⟨wave, here, there⟩ := mem_rows.1 ha
  obtain ⟨wave', here', there'⟩ := mem_rows.1 hb
  rw [same, here', Option.some.injEq] at here
  subst here
  rw [same, there', Option.some.injEq] at there
  exact Prod.ext same there.symm

theorem edge_iff {i j : Fin L.waves.length} {k l : Nat} {a b : Act} (ha : L.model.act (i, k) = some a) (hb : L.model.act (j, l) = some b) :
    edge ((i.val, k), a, L.plan.num (i, k)) ((j.val, l), b, L.plan.num (j, l)) = true ↔ L.model.Edge L.plan (i, k) (j, l) := by
  constructor
  · intro h
    simp only [edge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨same, next⟩ | h
    · obtain rfl : i = j := Fin.ext same
      subst next
      exact .next (Model.act_lt hb)
    · split at h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, same⟩ := h
        exact .phase ⟨_, ha⟩ (.inl ⟨_, hb⟩) same
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, same⟩ := h
        exact .phase ⟨_, ha⟩ (.inr hb) same
      · cases h
  · intro h
    simp only [edge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rcases h.elim with h | h
    · obtain ⟨same, next, _⟩ := h
      left
      simp_all
    · obtain ⟨o, ⟨amount, arrive⟩, wait, same⟩ := h
      right
      cases ha.symm.trans arrive
      rcases wait with ⟨p, wait⟩ | wait <;> cases hb.symm.trans wait <;> simp [same]

/-- An edge between the numbers of two actions. -/
def Link (L : Listing) (m n : Nat) : Prop := ∃ a ∈ L.rows, ∃ b ∈ L.rows, edge a b = true ∧ L.code a.1 = m ∧ L.code b.1 = n

theorem sets_iff (m n : Nat) : ((L.sets).getD n 0).testBit m = true ↔ Relation.TransGen L.Link m n := by
  rw [sets, closure_get (E := L.Link), path_iff]
  · rintro _ _ ⟨a, ha, _, _, _, rfl, _⟩
    exact (rows_lt ha).2
  · intro m n
    obtain ⟨at_, off⟩ := foldl_set L.rows (fun b => L.code b.1) L.direct (List.replicate L.size 0) n (fun _ ha _ hb => rows_inj ha hb)
      fun a ha => by simpa using (rows_lt ha).2
    by_cases known : ∃ b ∈ L.rows, L.code b.1 = n
    · obtain ⟨b, hb, rfl⟩ := known
      rw [at_ b hb, direct, foldl_bits]
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Link]
      constructor
      · rintro ⟨a, ha, h, same⟩
        exact ⟨a, ha, b, hb, h, same, rfl⟩
      · rintro ⟨a, ha, b', hb', h, same, same'⟩
        obtain rfl := rows_inj hb' hb same'
        exact ⟨a, ha, h, same⟩
    · rw [off (by simpa using known)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      constructor
      · intro h
        split at h <;> simp at h
      · rintro ⟨_, _, b, hb, _, _, same⟩
        exact absurd ⟨b, hb, same⟩ known

theorem before_iff {i j : Fin L.waves.length} {k l : Nat} (ha : k < (L.model.prog i).length) (hb : l < (L.model.prog j).length) :
    L.before L.sets (i, k) (j, l) = true ↔ L.model.Before L.plan (i, k) (j, l) := by
  have act {e : Event (Fin L.waves.length)} (h : e.2 < (L.model.prog e.1).length) : ∃ a, L.model.act e = some a :=
    ⟨_, List.getElem?_eq_getElem h⟩
  rw [before, sets_iff]
  constructor
  · have back : ∀ n, Relation.TransGen L.Link (L.code (i.val, k)) n → ∀ (j : Fin L.waves.length) l, l < (L.model.prog j).length →
        L.code (j.val, l) = n → L.model.Before L.plan (i, k) (j, l) := by
      intro n path
      have start : ∀ {n}, L.Link (L.code (i.val, k)) n → ∀ (j : Fin L.waves.length) l, l < (L.model.prog j).length →
          L.code (j.val, l) = n → L.model.Edge L.plan (i, k) (j, l) := by
        intro n link j l low same
        obtain ⟨a, known⟩ := act (e := (i, k)) ha
        obtain ⟨b, known'⟩ := act (e := (j, l)) low
        obtain ⟨r, hr, s, hs, h, first, second⟩ := link
        obtain rfl := rows_inj hr (event_rows known) first
        obtain rfl := rows_inj hs (event_rows known') (second.trans same.symm)
        exact (edge_iff known known').1 h
      induction path with
      | single link => exact fun j l low same => .single (start link j l low same)
      | tail _ link ih =>
        intro j l low same
        obtain ⟨r, hr, s, hs, h, first, second⟩ := link
        obtain ⟨c, here, known, num⟩ := rows_event hr
        obtain ⟨b, known'⟩ := act (e := (j, l)) low
        obtain rfl := rows_inj hs (event_rows known') (second.trans same.symm)
        have middle := ih c r.1.2 (Model.act_lt known) (by rw [← here]; exact first)
        refine middle.tail ((edge_iff known known').1 ?_)
        rw [num, ← here]
        exact h
    exact fun path => back _ path j l hb rfl
  · intro path
    have step : ∀ {a b : Event (Fin L.waves.length)}, L.model.Edge L.plan a b → L.Link (L.code (a.1.val, a.2)) (L.code (b.1.val, b.2)) := by
      intro a b h
      obtain ⟨x, known⟩ := act (Model.mem_events.1 h.valid.1)
      obtain ⟨y, known'⟩ := act (Model.mem_events.1 h.valid.2)
      exact ⟨_, event_rows known, _, event_rows known', (edge_iff known known').2 h, rfl, rfl⟩
    change Relation.TransGen L.Link _ (L.code ((Prod.fst (j, l)).val, (Prod.snd (j, l))))
    generalize (j, l) = last at path
    induction path with
    | single h => exact .single (step h)
    | tail _ h ih => exact ih.tail (step h)

/-! ### The conditions -/

theorem rows_nodup : L.rows.Nodup := by
  rw [rows, List.nodup_flatMap]
  constructor
  · intro wave _
    rw [List.Nodup, List.pairwise_map, List.pairwise_iff_getElem]
    intro m n _ _ less same
    simp only [List.getElem_zipIdx, Prod.mk.injEq] at same
    omega
  · rw [List.pairwise_iff_getElem]
    intro m n _ _ less r first second
    simp only [List.getElem_zipIdx, List.mem_map] at first second
    obtain ⟨_, _, rfl⟩ := first
    obtain ⟨_, _, same⟩ := second
    simp only [Prod.mk.injEq] at same
    omega

theorem arrivals_eq (o phase : Nat) : L.arrivals o phase = ∑ e ∈ L.model.events with L.plan.num e = phase, L.model.amount o e := by
  rw [arrivals, ← List.sum_toFinset _ rows_nodup, Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun e he => ((e.1.val, e.2), (L.model.prog e.1)[e.2]'(Model.mem_events.1 he), L.plan.num e)) ?_ ?_ ?_ ?_
  · intro e he
    exact List.mem_toFinset.2 (event_rows (List.getElem?_eq_getElem (Model.mem_events.1 he)))
  · intro a _ b _ same
    simp only [Prod.mk.injEq] at same
    exact Prod.ext (Fin.ext same.1.1) same.1.2
  · intro r hr
    obtain ⟨i, here, act, num⟩ := rows_event (List.mem_toFinset.1 hr)
    refine ⟨(i, r.1.2), Model.mem_events.2 (Model.act_lt act), ?_⟩
    have same := (List.getElem?_eq_some_iff.1 act).2
    refine Prod.ext (Prod.ext here.symm rfl) (Prod.ext ?_ num)
    exact same
  · intro e he
    have known : L.model.act e = some _ := List.getElem?_eq_getElem (Model.mem_events.1 he)
    simp only [Model.amount, known]
    cases (L.model.prog e.1)[e.2]'(Model.mem_events.1 he) with
    | arrive o' amount => by_cases h : o' = o <;> simp [h]
    | parity o' p => simp
    | round o' => simp

theorem waitsFor_iff {e : Event (Fin L.waves.length)} {a : Act} (h : L.model.act e = some a) (o : Nat) :
    waitsFor a = some o ↔ L.model.Waits o e := by
  simp only [Model.Waits, h, Option.some.injEq]
  cases a <;> simp [waitsFor]

theorem arrivesAt_iff {e : Event (Fin L.waves.length)} {a : Act} (h : L.model.act e = some a) (o : Nat) :
    arrivesAt a = some o ↔ L.model.Arrives o e := by
  simp only [Model.Arrives, h, Option.some.injEq]
  cases a <;> simp [arrivesAt]

theorem before_act {a b : Event (Fin L.waves.length)} {x y : Act} (ha : L.model.act a = some x) (hb : L.model.act b = some y) :
    L.before L.sets (a.1.val, a.2) (b.1.val, b.2) = true ↔ L.model.Before L.plan a b :=
  before_iff (Model.act_lt ha) (Model.act_lt hb)

/-- The condition on every action. -/
def Loose (L : Listing) (e : Event (Fin L.waves.length)) : Prop := ¬L.model.Before L.plan e e

theorem rowHolds_arrive {e : Event (Fin L.waves.length)} {o amount : Nat} (h : L.model.act e = some (.arrive o amount)) :
    L.rowHolds L.sets ((e.1.val, e.2), .arrive o amount, L.plan.num e) = true ↔
      L.Loose e ∧ 0 < amount ∧ L.plan.num e ≤ L.plan.phases o ∧
      ∑ e ∈ L.model.events with L.plan.num e = L.plan.phases o, L.model.amount o e < L.model.need o (L.plan.phases o) ∧
      ∀ b, L.model.Arrives o b → L.plan.num b = L.plan.num e + 1 → L.model.Before L.plan e b := by
  have all : (L.rows.all fun b => arrivesAt b.2.1 != some o || b.2.2 != L.plan.num e + 1 || L.before L.sets (e.1.val, e.2) b.1) = true ↔
      ∀ b, L.model.Arrives o b → L.plan.num b = L.plan.num e + 1 → L.model.Before L.plan e b := by
    rw [List.all_eq_true, forall_rows]
    constructor
    · intro all b arrives next
      have known := arrives.choose_spec
      have := all b.1 b.2 _ known
      simp only [arrivesAt, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
      exact (before_act h known).1 (this.resolve_left (not_not.2 next))
    · intro all i k a known
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]
      by_cases arrives : arrivesAt a = some o
      · by_cases next : L.plan.num (i, k) = L.plan.num e + 1
        · exact .inr ((before_act h known).2 (all _ ((arrivesAt_iff known o).1 arrives) next))
        · exact .inl (.inr next)
      · exact .inl (.inl arrives)
  simp only [rowHolds, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, all, arrivals_eq, Loose, ← before_act h h,
    Bool.not_eq_true]
  simp only [and_assoc]
  rfl

/-- What both kinds of waits have to meet. -/
def Waiting (L : Listing) (e : Event (Fin L.waves.length)) (o : Nat) : Prop :=
  L.Loose e ∧ L.plan.num e < L.plan.phases o ∧ (L.plan.num e + 1 < L.plan.phases o →
    ∃ a, L.model.Arrives o a ∧ L.plan.num a = L.plan.num e + 1 ∧ L.model.Before L.plan e a)

theorem waiting_iff {e : Event (Fin L.waves.length)} {x : Act} {o : Nat} (h : L.model.act e = some x) :
    ((!L.before L.sets (e.1.val, e.2) (e.1.val, e.2)) = true ∧ L.plan.num e < L.phases.getD o 0 ∧
      (L.phases.getD o 0 ≤ L.plan.num e + 1 ∨ (L.rows.any fun a => arrivesAt a.2.1 == some o && a.2.2 == L.plan.num e + 1 &&
        L.before L.sets (e.1.val, e.2) a.1) = true)) ↔ L.Waiting e o := by
  have any : (L.rows.any fun a => arrivesAt a.2.1 == some o && a.2.2 == L.plan.num e + 1 && L.before L.sets (e.1.val, e.2) a.1) = true ↔
      ∃ a, L.model.Arrives o a ∧ L.plan.num a = L.plan.num e + 1 ∧ L.model.Before L.plan e a := by
    rw [List.any_eq_true, exists_rows]
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨i, k, a, known, ⟨arrives, next⟩, order⟩
      exact ⟨_, (arrivesAt_iff known o).1 arrives, next, (before_act h known).1 order⟩
    · rintro ⟨a, arrives, next, order⟩
      have known := arrives.choose_spec
      exact ⟨a.1, a.2, _, known, ⟨rfl, next⟩, (before_act h known).2 order⟩
  rw [any, Waiting, Loose, ← before_act h h, Bool.not_eq_true', Bool.not_eq_true]
  have : L.plan.phases o = L.phases.getD o 0 := rfl
  rw [this, ← not_lt, ← imp_iff_not_or]

theorem rowHolds_parity {e : Event (Fin L.waves.length)} {o p : Nat} (h : L.model.act e = some (.parity o p)) :
    L.rowHolds L.sets ((e.1.val, e.2), .parity o p, L.plan.num e) = true ↔
      L.Waiting e o ∧ p % 2 = L.plan.num e % 2 ∧ (L.plan.num e = 0 ∨ ∃ w, L.model.Waits o w ∧ L.plan.num e ≤ L.plan.num w + 1 ∧
        ∃ earlier < e.2, w = (e.1, earlier) ∨ L.model.Before L.plan w (e.1, earlier)) := by
  have any : (L.rows.any fun w => waitsFor w.2.1 == some o && decide (L.plan.num e ≤ w.2.2 + 1) &&
      (List.range e.2).any fun earlier => w.1 == (e.1.val, earlier) || L.before L.sets w.1 (e.1.val, earlier)) = true ↔
      ∃ w, L.model.Waits o w ∧ L.plan.num e ≤ L.plan.num w + 1 ∧
        ∃ earlier < e.2, w = (e.1, earlier) ∨ L.model.Before L.plan w (e.1, earlier) := by
    rw [List.any_eq_true, exists_rows]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, List.mem_range, Bool.or_eq_true, Prod.mk.injEq]
    have order {w : Event (Fin L.waves.length)} {a : Act} {earlier : Nat} (known : L.model.act w = some a) (low : earlier < e.2) :
        L.before L.sets (w.1.val, w.2) (e.1.val, earlier) = true ↔ L.model.Before L.plan w (e.1, earlier) :=
      before_iff (Model.act_lt known) (low.trans (Model.act_lt h))
    constructor
    · rintro ⟨i, k, a, known, ⟨waits, le⟩, earlier, low, same | before⟩
      · exact ⟨_, (waitsFor_iff known o).1 waits, le, earlier, low, .inl (Prod.ext (Fin.ext same.1) same.2)⟩
      · exact ⟨_, (waitsFor_iff known o).1 waits, le, earlier, low, .inr ((order known low).1 before)⟩
    · rintro ⟨w, waits, le, earlier, low, same⟩
      have known := List.getElem?_eq_getElem waits.lt
      refine ⟨w.1, w.2, _, known, ⟨(waitsFor_iff known o).2 waits, le⟩, earlier, low, ?_⟩
      rcases same with rfl | before
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ((order known low).2 before)
  rw [← waiting_iff h, ← any]
  simp only [rowHolds, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

theorem rowHolds_round {e : Event (Fin L.waves.length)} {o : Nat} (h : L.model.act e = some (.round o)) :
    L.rowHolds L.sets ((e.1.val, e.2), .round o, L.plan.num e) = true ↔
      L.Waiting e o ∧ ∃ before, e.2 = before + 1 ∧ L.model.Arrives o (e.1, before) ∧ L.plan.num (e.1, before) = L.plan.num e := by
  have any : (L.rows.any fun a => arrivesAt a.2.1 == some o && a.1.1 == e.1.val && a.1.2 + 1 == e.2 && a.2.2 == L.plan.num e) = true ↔
      ∃ before, e.2 = before + 1 ∧ L.model.Arrives o (e.1, before) ∧ L.plan.num (e.1, before) = L.plan.num e := by
    rw [List.any_eq_true, exists_rows]
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨i, k, a, known, ⟨⟨arrives, same⟩, next⟩, num⟩
      obtain rfl : i = e.1 := Fin.ext same
      exact ⟨k, next.symm, (arrivesAt_iff known o).1 arrives, num⟩
    · rintro ⟨before, next, arrives, num⟩
      exact ⟨e.1, before, _, arrives.choose_spec, ⟨⟨rfl, rfl⟩, next.symm⟩, num⟩
  rw [← waiting_iff h, ← any]
  simp only [rowHolds, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

theorem acyclic_iff : (∃ rank : Event (Fin L.waves.length) → Nat, ∀ a b, L.model.Edge L.plan a b → rank a < rank b) ↔
    ∀ e ∈ L.model.events, L.Loose e := by
  classical
  constructor
  · rintro ⟨rank, up⟩ e _ loop
    have climb : ∀ {a b}, L.model.Before L.plan a b → rank a < rank b := fun path => by
      induction path with
      | single h => exact up _ _ h
      | tail _ h ih => exact ih.trans (up _ _ h)
    exact Nat.lt_irrefl _ (climb loop)
  · intro loose
    refine ⟨fun e => (L.model.events.filter fun a => L.model.Before L.plan a e).card, fun a b h => Finset.card_lt_card ?_⟩
    refine Finset.ssubset_iff_of_subset (fun c hc => ?_) |>.2 ⟨a, ?_, ?_⟩
    · obtain ⟨known, path⟩ := Finset.mem_filter.1 hc
      exact Finset.mem_filter.2 ⟨known, path.tail h⟩
    · exact Finset.mem_filter.2 ⟨h.valid.1, .single h⟩
    · exact fun own => loose a h.valid.1 (Finset.mem_filter.1 own).2

theorem need_pos_iff : L.need.all (0 < ·) = true ↔ ∀ o phase, 0 < L.model.need o phase := by
  simp only [List.all_eq_true, decide_eq_true_eq, model, List.getD_eq_getElem?_getD]
  constructor
  · intro all o _
    cases h : L.need[o]? with
    | none => simp
    | some n => simpa using all n (List.mem_of_getElem? h)
  · intro all n mem
    obtain ⟨o, h⟩ := List.mem_iff_getElem?.1 mem
    simpa [h] using all o 0

theorem exact_iff : ((List.range L.phases.length).all fun o => (List.range (L.phases.getD o 0)).all fun phase =>
    L.arrivals o phase == L.need.getD o 1) = true ↔
    ∀ o, ∀ phase < L.plan.phases o, ∑ e ∈ L.model.events with L.plan.num e = phase, L.model.amount o e = L.model.need o phase := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq, arrivals_eq]
  refine ⟨fun all o phase low => all o ?_ phase low, fun all o _ phase low => all o phase low⟩
  by_contra high
  have : L.plan.phases o = 0 := by simp [plan, List.getElem?_eq_none (Nat.le_of_not_lt high)]
  omega

theorem check_iff : L.check = true ↔ L.model.Scheduled L.plan := by
  simp only [check, Bool.and_eq_true, need_pos_iff, exact_iff]
  rw [List.all_eq_true, forall_rows, and_assoc]
  constructor
  · rintro ⟨need, exact_, rows⟩
    have arrive {e : Event (Fin L.waves.length)} {o amount} (h : L.model.act e = some (.arrive o amount)) := (rowHolds_arrive h).1 (rows _ _ _ h)
    have parity {e : Event (Fin L.waves.length)} {o p} (h : L.model.act e = some (.parity o p)) := (rowHolds_parity h).1 (rows _ _ _ h)
    have round {e : Event (Fin L.waves.length)} {o} (h : L.model.act e = some (.round o)) := (rowHolds_round h).1 (rows _ _ _ h)
    have waiting {e : Event (Fin L.waves.length)} {o} (h : L.model.Waits o e) : L.Waiting e o :=
      h.elim (fun ⟨_, h⟩ => (parity h).1) fun h => (round h).1
    refine ⟨need, ?_, exact_, ?_, fun o e h => (waiting h).2.1, ?_, fun o e h => (waiting h).2.2, acyclic_iff.2 ?_, fun i k o p h => (parity h).2,
      fun i k o h => (round h).2⟩
    · rintro o e ⟨amount, h⟩
      rw [Model.amount_arrive h]
      exact ⟨(arrive h).2.1, (arrive h).2.2.1⟩
    · intro o
      by_cases used : ∃ e, L.model.Arrives o e
      · obtain ⟨_, _, h⟩ := used
        exact (arrive h).2.2.2.1
      · refine lt_of_eq_of_lt (Finset.sum_eq_zero fun e _ => ?_) (need o _)
        by_contra some_
        exact used ⟨e, Model.arrives_of_amount some_⟩
    · rintro o a b ⟨_, h⟩ other next
      exact (arrive h).2.2.2.2 b other next
    · intro e known
      have h := List.getElem?_eq_getElem (Model.mem_events.1 known)
      cases act : (L.model.prog e.1)[e.2]'(Model.mem_events.1 known) with
      | arrive o amount => exact (arrive (h.trans (congrArg some act))).1
      | parity o p => exact (parity (h.trans (congrArg some act))).1.1
      | round o => exact (round (h.trans (congrArg some act))).1.1
  · intro S
    have loose {e : Event (Fin L.waves.length)} {a} (h : L.model.act e = some a) : L.Loose e :=
      acyclic_iff.1 S.acyclic e (Model.mem_events.2 (Model.act_lt h))
    refine ⟨S.need, S.exact, fun i k a h => ?_⟩
    cases a with
    | arrive o amount =>
      have arrives : L.model.Arrives o (i, k) := ⟨_, h⟩
      have := S.arrives o _ arrives
      rw [Model.amount_arrive h] at this
      exact (rowHolds_arrive (e := (i, k)) h).2 ⟨loose h, this.1, this.2, S.rest o, fun b other next => S.early o _ b arrives other next⟩
    | parity o p =>
      have waits : L.model.Waits o (i, k) := .inl ⟨_, h⟩
      exact (rowHolds_parity (e := (i, k)) h).2 ⟨⟨loose h, S.enough o _ waits, S.lapping o _ waits⟩, S.parity i k o p h⟩
    | round o =>
      have waits : L.model.Waits o (i, k) := .inr h
      exact (rowHolds_round (e := (i, k)) h).2 ⟨⟨loose h, S.enough o _ waits, S.lapping o _ waits⟩, S.round i k o h⟩

end Listing

open Listing

theorem before_expected : BeforeExpected := fun _ _ _ hb ha => before_iff ha hb

theorem listing_expected : ListingExpected := fun _ => check_iff

theorem listing_finishes_expected : ListingFinishesExpected := fun _ accepted => finishes_expected _ _ _ (check_iff.1 accepted)

theorem listing_cases_expected : ListingCasesExpected := by
  unfold ListingCasesExpected
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem numbered_expected : NumberedExpected := by
  refine ⟨fun ι _ M P own i k o p h => ?_, by decide +kernel, fun own => ?_⟩
  · obtain ⟨same, first | ⟨earlier, less, p', act, near⟩⟩ := own i k o p h
    · exact ⟨same, .inl first⟩
    · exact ⟨same, .inr ⟨(i, earlier), .inl ⟨p', act⟩, near, earlier, less, .inl rfl⟩⟩
  · obtain ⟨-, first | ⟨earlier, less, p', act, -⟩⟩ := own ⟨1, by decide⟩ 1 0 1 rfl
    · cases first
    · obtain rfl : earlier = 0 := by omega
      cases act

end AMDGPU.Pipeline
