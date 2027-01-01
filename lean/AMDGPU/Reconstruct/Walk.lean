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

theorem clear_sound (first : Fin nodes) (short : ∀ use ∈ (piece first).uses, use.last < (piece first).period + reach) :
    ∀ {steps distance : Nat} {node : Fin nodes} {rest : List (Fin nodes)}, clear piece next reach first steps distance node = true →
      Path next (node :: rest) → ∀ a ∈ (piece first).uses, ∀ b ∈ walkedFrom piece distance (node :: rest), Never a b
  | 0, _, _, _, h, _ => by cases h
  | steps + 1, distance, node, rest, h, path => by
    rw [clear, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    intro a inA b inB
    rw [walked_cons] at inB
    rcases List.mem_append.mp inB with inB | inB
    · exact check_pair short h.1 a inA b inB
    · rcases h.2 with far | deeper
      · have := laid_first b inB
        have := short a inA
        exact never_before (by omega)
      · cases rest with
        | nil => cases inB
        | cons second rest =>
          have path := List.isChain_cons_cons.mp path
          exact clear_sound first short (List.all_eq_true.mp deeper second path.1) path.2 a inA b inB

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
      exact clear_sound first (short first) (List.all_eq_true.mp here.2 second path.1) path.2 a inA b inB

/-- The steps suffice if the runs in between are few. -/
theorem clear_complete (positive : 0 < reach) (first : Fin nodes)
    (never : ∀ path, Path next path → (walkedFrom piece 0 path).Pairwise Never) :
    ∀ {steps : Nat} {middle : List (Fin nodes)} {node : Fin nodes}, Path next (first :: (middle ++ [node])) →
      length piece middle < reach →
      (∀ more last, Path next (first :: (middle ++ node :: (more ++ [last]))) →
        length piece (middle ++ node :: more) < reach → more.length + 1 < steps) → 0 < steps →
      clear piece next reach first steps ((piece first).period + length piece middle) node = true
  | 0, _, _, _, _, _, h => by omega
  | steps + 1, middle, node, path, near, few, _ => by
    have whole := never _ path
    have total (list : List (Fin nodes)) (start : Nat) : walkedFrom piece start (list ++ [node]) =
        walkedFrom piece start list ++ (piece node).uses.map (·.shift (start + length piece list)) := by
      induction list generalizing start with
      | nil => simp [walkedFrom, laid, length]
      | cons head tail ih =>
        rw [List.cons_append, walked_cons, ih, walked_cons, List.append_assoc]
        simp only [length, List.map_cons, List.sum_cons, Nat.add_assoc]
    rw [walked_cons, total, List.pairwise_append] at whole
    obtain ⟨own, later, apart⟩ := whole
    obtain ⟨-, last, -⟩ := List.pairwise_append.mp later
    rw [clear, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
    constructor
    · refine pair_check (by simpa [shift_none] using own) (by simpa using last) fun a inA b inB => ?_
      exact apart a (by simpa [shift_none] using inA) b (List.mem_append_right _ (by simpa using inB))
    · by_cases far : (piece first).period + reach ≤ (piece first).period + length piece middle + (piece node).period
      · exact .inl far
      refine .inr (List.all_eq_true.mpr fun after member => ?_)
      have joined : length piece (middle ++ [node]) = length piece middle + (piece node).period := by simp [length]
      have path' : Path next (first :: ((middle ++ [node]) ++ [after])) := by
        rw [← List.cons_append, ← List.cons_append]
        refine List.isChain_append.mpr ⟨path, List.isChain_singleton _, ?_⟩
        intro x inX y inY
        rw [List.getLast?_concat] at inX
        cases inX
        cases inY
        exact member
      have bound := few [] after (by simpa using path') (by rw [joined]; omega)
      have := clear_complete positive first never (steps := steps) (middle := middle ++ [node]) path' (by rw [joined]; omega)
        (fun more last path small => by
          have := few (after :: more) last (by simpa using path) (by simpa using small)
          simpa using this) (by simpa using bound)
      rwa [joined, ← Nat.add_assoc] at this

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
    -- The search visits every run that is near.
    have visit : ∀ {steps distance : Nat} {node : Fin nodes} {middle : List (Fin nodes)},
        clear piece next reach first steps distance node = true → Path next (node :: (middle ++ [last])) →
        distance + length piece (node :: middle) < (piece first).period + reach → middle.length + 1 < steps := by
      intro steps
      induction steps with
      | zero => intro _ _ _ h; cases h
      | succ steps ih =>
        intro distance node middle h path near
        rw [clear, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
        simp only [length, List.map_cons, List.sum_cons] at near
        have deeper := h.2.resolve_left (by omega)
        cases middle with
        | nil =>
          have path := List.isChain_cons_cons.mp path
          have := List.all_eq_true.mp deeper last path.1
          cases steps with
          | zero => cases this
          | succ => simp
        | cons second rest =>
          have path := List.isChain_cons_cons.mp path
          have := ih (List.all_eq_true.mp deeper second path.1) path.2 (by
            simpa only [length, List.map_cons, List.sum_cons, Nat.add_assoc] using near)
          simpa using this
    cases middle with
    | nil =>
      have path := List.isChain_cons_cons.mp path
      have := List.all_eq_true.mp here last path.1
      cases steps with
      | zero => cases this
      | succ => exact Nat.succ_pos _
    | cons second rest =>
      have path := List.isChain_cons_cons.mp path
      exact visit (List.all_eq_true.mp here second path.1) path.2 (by omega)
  · rintro ⟨apart, few⟩
    have never (path : List (Fin nodes)) (chain : Path next path) := (path_short path short).mp (apart path chain)
    refine List.all_eq_true.mpr fun first _ => Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr fun second member => ?_⟩
    · refine (check_never (short first)).mpr ?_
      simpa [walkedFrom, laid, shift_none] using never [first] (List.isChain_singleton _)
    · have path : Path next (first :: ([] ++ [second])) := List.isChain_cons_cons.mpr ⟨member, List.isChain_singleton _⟩
      have := clear_complete positive first never (steps := steps) (middle := []) path positive
        (fun more last path small => by
          have := few first (second :: more) last (by simpa using path) (by simpa using small)
          simpa using this) (Nat.lt_of_le_of_lt (Nat.zero_le _) (few first [] second path positive))
      simpa [length] using this

theorem shapes_expected : ShapesExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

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
  exact ⟨fun wave => issued_live path (env wave), meet, solo, allowed⟩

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
