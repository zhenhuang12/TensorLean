import AMDGPU.Reconstruct.Crossing
import AMDGPU.Reconstruct.WalkSpec

/-! LDS accesses on all paths of a graph of runs. -/

namespace AMDGPU.Timeline

open Symbolic

variable {waves nodes : Nat}

theorem check_never {count : Nat} {uses : List (Use waves)} (short : ∀ use ∈ uses, use.last < count) :
    check count uses = true ↔ uses.Pairwise Never := by
  rw [check_iff]
  constructor
  · refine fun apart => apart.imp_of_mem fun {a b} inA _ clear many t _ a₁ a₂ => ?_
    exact clear t (Nat.lt_of_le_of_lt a₂ (short a inA)) a₁ a₂
  · exact fun apart => apart.imp fun clear => clear _

/-- Only the intervals up to the end of the first access matter for two accesses. -/
theorem check_pair {count : Nat} {left right : List (Use waves)} (short : ∀ use ∈ left, use.last < count)
    (h : check count (left ++ right) = true) : ∀ a ∈ left, ∀ b ∈ right, Never a b := by
  rw [check_iff, List.pairwise_append] at h
  exact fun a inA b inB many t _ a₁ a₂ => h.2.2 a inA b inB t (Nat.lt_of_le_of_lt a₂ (short a inA)) a₁ a₂

theorem pair_check {count : Nat} {left right : List (Use waves)} (own : left.Pairwise Never) (other : right.Pairwise Never)
    (apart : ∀ a ∈ left, ∀ b ∈ right, Never a b) : check count (left ++ right) = true := by
  rw [check_iff, List.pairwise_append]
  exact ⟨own.imp fun never => never _, other.imp fun never => never _, fun a inA b inB => apart a inA b inB _⟩

variable {piece : Fin nodes → Piece waves} {next : Fin nodes → List (Fin nodes)} {reach : Nat}

/-- The accesses of a path from interval `start` on. -/
def walkedFrom (piece : Fin nodes → Piece waves) (start : Nat) (path : List (Fin nodes)) : List (Use waves) :=
  laid start (path.map piece) (path.map fun _ => 1)

theorem walked_cons (start : Nat) (first : Fin nodes) (rest : List (Fin nodes)) :
    walkedFrom piece start (first :: rest) =
      (piece first).uses.map (·.shift start) ++ walkedFrom piece (start + (piece first).period) rest := by
  simp [walkedFrom, laid]

theorem walked_move (start distance : Nat) (path : List (Fin nodes)) :
    walkedFrom piece (start + distance) path = (walkedFrom piece start path).map (·.shift distance) :=
  laid_shift distance _ _ _

theorem barriers_length (path : List (Fin nodes)) : barriers (path.map piece) (path.map fun _ => 1) = length piece path := by
  induction path with
  | nil => rfl
  | cons first rest ih => simp only [List.map_cons, barriers, Nat.one_mul, ih, length, List.sum_cons]

theorem never_moved {left right : List (Use waves)} (distance : Nat) :
    (∀ a ∈ left.map (·.shift distance), ∀ b ∈ right.map (·.shift distance), Never a b) ↔
      ∀ a ∈ left, ∀ b ∈ right, Never a b := by
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, never_shift]

theorem shift_none (use : Use waves) : use.shift 0 = use := rfl

/-- The accesses of a path from a run on that starts at `distance`, if all arrivals on it are in a closed set. -/
theorem closed_sound (first : Fin nodes) (short : ∀ use ∈ (piece first).uses, use.last < (piece first).period + reach)
    {closed : Arrival nodes → Prop} (step : ∀ later, closed later → ∀ more ∈ onwards piece next reach first later, closed more)
    (good : ∀ later, closed later → apart piece reach first later = true) :
    ∀ {rest : List (Fin nodes)} {distance : Nat} {node : Fin nodes}, closed (distance, node) → Path next (node :: rest) →
      ∀ a ∈ (piece first).uses, ∀ b ∈ walkedFrom piece distance (node :: rest), Never a b
  | rest, distance, node, here, path, a, inA, b, inB => by
    rw [walked_cons] at inB
    rcases List.mem_append.mp inB with inB | inB
    · exact check_pair short (good _ here) a inA b inB
    · by_cases near : distance + (piece node).period < (piece first).period + reach
      · cases rest with
        | nil => cases inB
        | cons second rest =>
          have path := List.isChain_cons_cons.mp path
          refine closed_sound first short step good (step _ here _ ?_) path.2 a inA b inB
          rw [onwards, Nat.blt_eq.mpr near, Bool.cond_true]
          exact List.mem_map_of_mem path.1
      · have := laid_first b inB
        have := short a inA
        exact never_before (by omega)

theorem explore_closed (first : Fin nodes) : ∀ {steps : Nat} {front seen : List (Arrival nodes)},
    explore piece next reach first steps front seen = true →
    (∀ later ∈ seen, ∀ more ∈ onwards piece next reach first later, more ∈ front ++ seen) →
    ∃ closed : Arrival nodes → Prop, (∀ later ∈ front ++ seen, closed later) ∧
      (∀ later, closed later → ∀ more ∈ onwards piece next reach first later, closed more) ∧
      ∀ later, closed later → later ∈ seen ∨ apart piece reach first later = true
  | 0, front, seen, h, inside => by
    obtain rfl := List.isEmpty_iff.mp h
    exact ⟨(· ∈ seen), fun _ member => member, inside, fun _ member => .inl member⟩
  | steps + 1, front, seen, h, inside => by
    rw [explore, Bool.and_eq_true] at h
    obtain ⟨closed, listed, step, good⟩ := explore_closed first h.2 (fun later member more follows => by
      rcases List.mem_append.mp member with member | member
      · by_cases known : more ∈ front ++ seen
        · exact List.mem_append_right _ known
        · refine List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨_, member, follows⟩), ?_⟩)
          simpa using known
      · exact List.mem_append_right _ (inside _ member _ follows))
    refine ⟨closed, fun later member => listed _ (List.mem_append_right _ member), step, fun later here => ?_⟩
    rcases good later here with member | passed
    · rcases List.mem_append.mp member with member | member
      · exact .inr (List.all_eq_true.mp h.1 _ member)
      · exact .inl member
    · exact .inr passed

theorem path_never (short : ∀ node, ∀ use ∈ (piece node).uses, use.last < (piece node).period + reach) {steps : Nat}
    (h : walk piece next reach steps = true) : ∀ {path : List (Fin nodes)} {start : Nat}, Path next path →
      (walkedFrom piece start path).Pairwise Never
  | [], _, _ => .nil
  | first :: rest, start, path => by
    have here := List.all_eq_true.mp h first (List.mem_finRange _)
    rw [Bool.and_eq_true] at here
    have own := (check_never (short first)).mp here.1
    have same : walkedFrom piece start (first :: rest) = (walkedFrom piece 0 (first :: rest)).map (·.shift start) := by
      rw [← walked_move, Nat.zero_add]
    rw [same, List.pairwise_map]
    refine List.Pairwise.imp (fun never => (never_shift start).mpr never) ?_
    rw [walked_cons, List.pairwise_append]
    refine ⟨by simpa [shift_none] using own, path_never short h (List.isChain_of_isChain_cons path), fun a inA b inB => ?_⟩
    have inA : a ∈ (piece first).uses := by simpa [shift_none] using inA
    cases rest with
    | nil => cases inB
    | cons second rest =>
      have path := List.isChain_cons_cons.mp path
      rw [Nat.zero_add] at inB
      obtain ⟨closed, listed, step, good⟩ := explore_closed first here.2 (by simp)
      exact closed_sound first (short first) step (fun later here => (good later here).resolve_left List.not_mem_nil)
        (listed _ (List.mem_append_left _ (List.mem_map_of_mem path.1))) path.2 a inA b inB

/-- An arrival at the end of a path with `count` runs in between. -/
def Arrives (piece : Fin nodes → Piece waves) (next : Fin nodes → List (Fin nodes)) (reach : Nat) (first : Fin nodes) (count : Nat)
    (later : Arrival nodes) : Prop := ∃ middle, Path next (first :: (middle ++ [later.2])) ∧ middle.length = count ∧
  length piece middle < reach ∧ later.1 = (piece first).period + length piece middle

theorem length_append (left right : List (Fin nodes)) : length piece (left ++ right) = length piece left + length piece right := by
  simp [length]

theorem path_longer {first node more : Fin nodes} {middle : List (Fin nodes)} (path : Path next (first :: (middle ++ [node])))
    (member : more ∈ next node) : Path next (first :: ((middle ++ [node]) ++ [more])) := by
  rw [← List.cons_append]
  refine List.isChain_append.mpr ⟨path, List.isChain_singleton _, ?_⟩
  intro x inX y inY
  rw [← List.cons_append, List.getLast?_concat] at inX
  cases inX
  cases inY
  exact member

theorem mem_after {first : Fin nodes} {later more : Arrival nodes} : more ∈ onwards piece next reach first later ↔
    later.1 + (piece later.2).period < (piece first).period + reach ∧ more.2 ∈ next later.2 ∧
      more.1 = later.1 + (piece later.2).period := by
  rw [onwards]
  cases near : Nat.blt (later.1 + (piece later.2).period) ((piece first).period + reach) with
  | false =>
    have : ¬(later.1 + (piece later.2).period < (piece first).period + reach) := fun less => by
      rw [Nat.blt_eq.mpr less] at near; cases near
    simp [this]
  | true =>
    simp only [Bool.cond_true, List.mem_map, Nat.blt_eq.mp near, true_and]
    constructor
    · rintro ⟨node, member, rfl⟩; exact ⟨member, rfl⟩
    · rintro ⟨member, same⟩; exact ⟨more.2, member, Prod.ext same.symm rfl⟩

theorem Arrives.step {first : Fin nodes} {count : Nat} {later more : Arrival nodes}
    (h : Arrives piece next reach first count later) (follows : more ∈ onwards piece next reach first later) :
    Arrives piece next reach first (count + 1) more := by
  obtain ⟨middle, path, rfl, near, distance⟩ := h
  obtain ⟨less, member, same⟩ := mem_after.mp follows
  have single : length piece [later.2] = (piece later.2).period := by simp [length]
  refine ⟨middle ++ [later.2], path_longer path member, by simp, ?_, ?_⟩
  · rw [length_append, single]; omega
  · rw [length_append, single, same, distance]; omega

theorem Arrives.back {first : Fin nodes} {count : Nat} {more : Arrival nodes}
    (h : Arrives piece next reach first (count + 1) more) :
    ∃ later, Arrives piece next reach first count later ∧ more ∈ onwards piece next reach first later := by
  obtain ⟨middle, path, size, near, distance⟩ := h
  obtain ⟨front, node, rfl⟩ : ∃ front node, middle = front ++ [node] := by
    rcases List.eq_nil_or_concat middle with rfl | ⟨front, node, same⟩
    · cases size
    · exact ⟨front, node, by simpa using same⟩
  have single : length piece [node] = (piece node).period := by simp [length]
  rw [length_append, single] at near distance
  rw [← List.cons_append] at path
  obtain ⟨before, -, joins⟩ := List.isChain_append.mp path
  refine ⟨((piece first).period + length piece front, node), ⟨front, before, by simpa using size, by omega, rfl⟩, mem_after.mpr
    ⟨by dsimp only; omega, ?_, by dsimp only; omega⟩⟩
  exact joins node (by rw [← List.cons_append, List.getLast?_concat]; rfl) more.2 rfl

/-- The accesses of the last run of a path come last. -/
theorem walked_last (list : List (Fin nodes)) (node : Fin nodes) (start : Nat) : walkedFrom piece start (list ++ [node]) =
    walkedFrom piece start list ++ (piece node).uses.map (·.shift (start + length piece list)) := by
  induction list generalizing start with
  | nil => simp [walkedFrom, laid, length]
  | cons head tail ih =>
    rw [List.cons_append, walked_cons, ih, walked_cons, List.append_assoc]
    simp only [length, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem Arrives.apart {first : Fin nodes} {count : Nat} {later : Arrival nodes} (h : Arrives piece next reach first count later)
    (never : ∀ path, Path next path → (walkedFrom piece 0 path).Pairwise Never) : apart piece reach first later = true := by
  obtain ⟨middle, path, -, -, distance⟩ := h
  have whole := never _ path
  rw [walked_cons, walked_last, List.pairwise_append] at whole
  obtain ⟨own, rest, across⟩ := whole
  obtain ⟨-, last, -⟩ := List.pairwise_append.mp rest
  rw [Nat.zero_add, ← distance] at last across
  rw [Timeline.apart]
  refine pair_check (by simpa [shift_none] using own) last fun a inA b inB => ?_
  exact across a (by simpa [shift_none] using inA) b (List.mem_append_right _ inB)

theorem explore_complete (first : Fin nodes) (never : ∀ path, Path next path → (walkedFrom piece 0 path).Pairwise Never)
    {limit : Nat} (few : ∀ count later, Arrives piece next reach first count later →
      ∃ less < limit, Arrives piece next reach first less later) :
    ∀ {steps count : Nat} {front seen : List (Arrival nodes)}, count + steps = limit →
      (∀ later ∈ front, Arrives piece next reach first count later ∧ later ∉ seen) →
      (∀ later, Arrives piece next reach first count later → later ∈ front ++ seen) →
      (∀ later, later ∈ seen ↔ ∃ less < count, Arrives piece next reach first less later) →
      explore piece next reach first steps front seen = true
  | 0, count, front, seen, total, arrives, _, known => by
    refine List.isEmpty_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr fun later member => ?_)
    obtain ⟨here, new⟩ := arrives later member
    obtain ⟨less, small, short⟩ := few _ _ here
    exact new ((known later).mpr ⟨less, by omega, short⟩)
  | steps + 1, count, front, seen, total, arrives, all, known => by
    rw [explore, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun later member => (arrives later member).1.apart never, ?_⟩
    refine explore_complete first never few (count := count + 1) (by omega) (fun later member => ?_) (fun later here => ?_)
      (fun later => ?_)
    · obtain ⟨member, new⟩ := List.mem_filter.mp member
      obtain ⟨before, inside, follows⟩ := List.mem_flatMap.mp (List.mem_dedup.mp member)
      exact ⟨(arrives before inside).1.step follows, by simpa using new⟩
    · by_cases old : later ∈ front ++ seen
      · exact List.mem_append_right _ old
      refine List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_dedup.mpr ?_, by simpa using old⟩)
      obtain ⟨before, there, follows⟩ := here.back
      rcases List.mem_append.mp (all before there) with inside | inside
      · exact List.mem_flatMap.mpr ⟨before, inside, follows⟩
      · obtain ⟨less, small, there⟩ := (known before).mp inside
        have arrived := there.step follows
        rcases Nat.lt_or_ge (less + 1) count with small | big
        · exact (old (List.mem_append_right _ ((known later).mpr ⟨_, small, arrived⟩))).elim
        · obtain rfl : less + 1 = count := by omega
          exact (old (all later arrived)).elim
    · rw [List.mem_append, known]
      constructor
      · rintro (member | ⟨less, small, there⟩)
        · exact ⟨count, Nat.lt_succ_self _, (arrives later member).1⟩
        · exact ⟨less, by omega, there⟩
      · rintro ⟨less, small, there⟩
        rcases Nat.lt_or_ge less count with small | big
        · exact .inr ⟨less, small, there⟩
        · obtain rfl : less = count := by omega
          exact (List.mem_append.mp (all later there)).imp id (known later).mp

/-- The search finds every near arrival within its steps. -/
theorem explore_near (first : Fin nodes) : ∀ {steps count : Nat} {front seen : List (Arrival nodes)},
    explore piece next reach first steps front seen = true →
    (∀ later ∈ front, Arrives piece next reach first count later) →
    (∀ later ∈ seen, ∃ less < count, Arrives piece next reach first less later) →
    (∀ later ∈ seen, ∀ more ∈ onwards piece next reach first later, more ∈ front ++ seen) →
    ∃ closed : Arrival nodes → Prop, (∀ later ∈ front ++ seen, closed later) ∧
      (∀ later, closed later → ∀ more ∈ onwards piece next reach first later, closed more) ∧
      ∀ later, closed later → ∃ less < count + steps, Arrives piece next reach first less later
  | 0, count, front, seen, h, _, known, inside => by
    obtain rfl := List.isEmpty_iff.mp h
    exact ⟨(· ∈ seen), fun _ member => member, inside, known⟩
  | steps + 1, count, front, seen, h, arrives, known, inside => by
    rw [explore, Bool.and_eq_true] at h
    obtain ⟨closed, listed, step, good⟩ := explore_near first (count := count + 1) h.2 (fun later member => by
        obtain ⟨before, inside, follows⟩ := List.mem_flatMap.mp (List.mem_dedup.mp (List.mem_filter.mp member).1)
        exact (arrives before inside).step follows) (fun later member => by
        rcases List.mem_append.mp member with member | member
        · exact ⟨count, Nat.lt_succ_self _, arrives later member⟩
        · obtain ⟨less, small, there⟩ := known later member
          exact ⟨less, by omega, there⟩) (fun later member more follows => by
        rcases List.mem_append.mp member with member | member
        · by_cases known : more ∈ front ++ seen
          · exact List.mem_append_right _ known
          · refine List.mem_append_left _ (List.mem_filter.mpr
              ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨_, member, follows⟩), ?_⟩)
            simpa using known
        · exact List.mem_append_right _ (inside _ member _ follows))
    refine ⟨closed, fun later member => listed _ (List.mem_append_right _ member), step, fun later here => ?_⟩
    obtain ⟨less, small, there⟩ := good later here
    exact ⟨less, by omega, there⟩

theorem first_arrivals (positive : 0 < reach) (first : Fin nodes) (later : Arrival nodes) :
    later ∈ ((next first).map fun node => ((piece first).period, node)) ↔ Arrives piece next reach first 0 later := by
  rw [List.mem_map]
  constructor
  · rintro ⟨node, member, rfl⟩
    exact ⟨[], List.isChain_cons_cons.mpr ⟨member, List.isChain_singleton _⟩, rfl, positive, rfl⟩
  · rintro ⟨middle, path, size, -, distance⟩
    obtain rfl := List.length_eq_zero_iff.mp size
    exact ⟨later.2, (List.isChain_cons_cons.mp path).1, Prod.ext distance.symm rfl⟩

theorem path_short (path : List (Fin nodes))
    (short : ∀ node, ∀ use ∈ (piece node).uses, use.last < (piece node).period + reach) :
    (check (length piece path + reach) (walked piece path) = true ↔ (walkedFrom piece 0 path).Pairwise Never) := by
  refine check_never fun use member => ?_
  have := laid_last (reach := reach) (pieces := path.map fun n => { piece n with repeats := false })
    (counts := path.map fun _ => 1) (start := 0) (fun p inP => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.mp inP
      exact ⟨nofun, short n⟩) use (by
        have same : ∀ (list : List (Fin nodes)) start, laid start (list.map fun n => { piece n with repeats := false })
            (list.map fun _ => 1) = laid start (list.map piece) (list.map fun _ => 1) := by
          intro list
          induction list with
          | nil => intro; rfl
          | cons head tail ih => intro start; simp only [List.map_cons, laid, ih]
        rw [same]; exact member)
  have same : barriers (path.map fun n => { piece n with repeats := false }) (path.map fun _ => 1) = length piece path := by
    clear this member
    induction path with
    | nil => rfl
    | cons head tail ih => simp only [List.map_cons, barriers, Nat.one_mul, ih, length, List.sum_cons]
  rw [same] at this
  omega

theorem walk_expected : WalkExpected := by
  intro waves nodes reach steps piece next positive short
  constructor
  · intro h
    refine ⟨fun path chain => (path_short path short).mpr (path_never short h chain), ?_⟩
    intro first middle last path near
    have here := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h first (List.mem_finRange _))).2
    obtain ⟨closed, listed, step, good⟩ := explore_near first (count := 0) here
      (fun later member => (first_arrivals positive first later).mp member) (by simp) (by simp)
    -- Every arrival is in the closed set.
    have all : ∀ {count : Nat} {later : Arrival nodes}, Arrives piece next reach first count later → closed later := by
      intro count
      induction count with
      | zero => exact fun here => listed _ (List.mem_append_left _ ((first_arrivals positive first _).mpr here))
      | succ count ih =>
        intro later here
        obtain ⟨before, there, follows⟩ := here.back
        exact step _ (ih there) _ follows
    obtain ⟨less, small, shorter, path, size, -, distance⟩ := good _
      (all (later := ((piece first).period + length piece middle, last)) ⟨middle, path, rfl, near, rfl⟩)
    dsimp only at distance
    exact ⟨shorter, path, by omega, by omega⟩
  · rintro ⟨apart, few⟩
    have never (path : List (Fin nodes)) (chain : Path next path) := (path_short path short).mp (apart path chain)
    refine List.all_eq_true.mpr fun first _ => Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · refine (check_never (short first)).mpr ?_
      simpa [walkedFrom, laid, shift_none] using never [first] (List.isChain_singleton _)
    · refine explore_complete first never (limit := steps) (fun count later here => ?_) (count := 0) (Nat.zero_add _)
        (fun later member => ⟨(first_arrivals positive first later).mp member, List.not_mem_nil⟩)
        (fun later here => List.mem_append_left _ ((first_arrivals positive first later).mpr here)) (by simp)
      obtain ⟨middle, path, rfl, near, distance⟩ := here
      obtain ⟨shorter, path, same, small⟩ := few first middle later.2 path near
      exact ⟨_, small, shorter, path, rfl, by omega, by omega⟩

theorem shapes_expected : ShapesExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### Programs -/

variable {limit registers : Nat} {twin : Fin waves → Fin waves} {node : Fin nodes → Node waves}

/-- A path as a program in which each run is executed once. -/
def listed (node : Fin nodes → Node waves) (path : List (Fin nodes)) : List (Stretch waves × (Fin waves → List (Use waves))) :=
  path.map fun n => ({ (node n).1.crossed with repeats := false }, (node n).2)

theorem listed_pieces (path : List (Fin nodes)) : pieces (listed node path) = path.map fun n => (node n).piece := by
  simp only [pieces, listed, List.map_map]
  rfl

theorem issued_listed (path : List (Fin nodes)) (env : Env) :
    issuedThrough ((listed node path).map Prod.fst) (path.map fun _ => 1) env = liveOn node path env := by
  induction path generalizing env with
  | nil => rfl
  | cons first rest ih =>
    simp only [listed, List.map_cons, issuedThrough, liveOn, List.range_one, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact congrArg _ (ih _)

theorem bounded_crossed {G : Graph} {events : List Event} (bounded : Bounded G events) : Bounded G (crossed events) := by
  intro event member
  rcases mem_crossed.mp member with ⟨here, -⟩ | ⟨pc, interval, ops, op, here, inside, rfl⟩
  · exact bounded event here
  · exact fun id used => bounded _ here id (List.mem_flatMap.mpr ⟨op, inside, used⟩)

theorem listed_fit (flow : Flow limit registers twin node next) : ∀ {path : List (Fin nodes)}, Path next path →
    Fit limit registers twin (listed node path)
  | [], _ => trivial
  | first :: rest, path => by
    refine ⟨{ wf := flow.wf first, within := flow.within first, bounded := bounded_crossed (flow.bounded first)
              view := flow.view first, again := nofun, left := nofun, onward := fun _ after member => ?_ },
      listed_fit flow (List.isChain_of_isChain_cons path)⟩
    cases rest with
    | nil => cases member
    | cons second rest =>
      cases member
      exact flow.onward first second (List.isChain_cons_cons.mp path).1

theorem issued_live (path : List (Fin nodes)) (env : Env) : ∀ entry ∈ issuedOn node path env, entry ∈ liveOn node path env := by
  induction path generalizing env with
  | nil => exact fun entry member => member
  | cons first rest ih =>
    intro entry member
    rcases List.mem_append.mp member with member | member
    · refine List.mem_append_left _ ?_
      obtain ⟨event, here, found⟩ := List.mem_filterMap.mp member
      refine List.mem_filterMap.mpr ⟨event, mem_crossed.mpr (.inl ⟨here, ?_⟩), found⟩
      rintro _ _ _ rfl
      cases found
    · exact List.mem_append_right _ (ih _ entry member)

theorem flow_expected : FlowExpected := by
  intro waves nodes limit registers reach steps twin node next env path involution flow positive short walked chain starts holds
  have never := path_never (piece := fun n => (node n).piece) short walked (start := 0) chain
  have runs : Runs (pieces (listed node path)) (path.map fun _ => 1) := by
    rw [listed_pieces]
    clear chain holds never
    induction path with
    | nil => exact .nil
    | cons first rest ih => exact .cons (fun _ => rfl) ih
  obtain ⟨-, meet, solo, allowed⟩ := program_holds involution (env := env) (start := 0) (listed_fit flow chain) runs
    (fun head member => by
      cases path with
      | nil => cases member
      | cons first rest =>
        cases member
        exact ⟨starts, fun wave => (holds first rfl wave).1, fun wave => (holds first rfl wave).2⟩)
    (by rw [listed_pieces]; exact never)
  simp only [issued_listed] at meet solo allowed
  exact ⟨fun wave => issued_live path (env wave), meet, solo, fun wave entry member =>
    ⟨(allowed wave entry member).reads, (allowed wave entry member).stores⟩⟩

theorem flows_expected : FlowsExpected := by
  intro waves nodes limit registers reach steps twin stretch next formed passed node
  rw [flows, Bool.and_eq_true, List.all_eq_true] at passed
  obtain ⟨each, walked⟩ := passed
  have whole (n : Fin nodes) := Bool.and_eq_true_iff.mp (each n (List.mem_finRange _))
  have here (n : Fin nodes) : _ ∧ _ := ⟨(Bool.and_eq_true_iff.mp (whole n).1).2, (whole n).2⟩
  have idle (n : Fin nodes) := (Bool.and_eq_true_iff.mp (whole n).1).1
  have wave (n : Fin nodes) (wave : Fin waves) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (here n).1 wave (List.mem_finRange _))
  refine ⟨⟨fun n => (formed n).1, fun n => (formed n).2.1, fun n => (formed n).2.2, fun n w => ?_, fun n some => ?_, fun n after member w =>
    List.all_eq_true.mp (wave n w).2 after member⟩, fun n use member => Nat.blt_eq.mp (List.all_eq_true.mp (here n).2 use member),
    walked⟩
  swap
  · refine (Bool.or_eq_true_iff.mp (idle n)).resolve_left fun none => some (List.isEmpty_iff.mp none)
  obtain ⟨list, found⟩ := Option.isSome_iff_exists.mp (wave n w).1
  show (stretch n).found limit twin w = some (((stretch n).found limit twin w).getD [])
  rw [found]; rfl

end AMDGPU.Timeline
