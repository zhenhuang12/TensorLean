import AMDGPU.Reconstruct.Choices
import AMDGPU.Reconstruct.Refute

/-! A program whose lanes store different words to one LDS address. -/

namespace AMDGPU.Plan.EitherLane

/-- Lanes 0 and 1 are active. Register 2 holds 1 and 2 in them, and every address is 0. -/
def regs : Regs where
  sgpr index := if index = execReg then 3 else 0
  vgpr index := Vector.ofFn fun lane : Fin 64 =>
    if index = 2 then BitVec.ofNat 32 (lane.val + 1) else 0
  scc := false

/-- Store register 2 to LDS, load the word after a barrier, and store it to global memory. -/
def code : List Instr :=
  [.store 1 2 (.lds 1 0), .waitcnt none true, .barrier, .load 1 3 (.lds 1 0),
    .waitcnt none true, .store 1 3 (.global 4 0), .endpgm]

def program : Program := fun pc => code[pc]?.map (·, 1)

def access : Access := ⟨fun _ => False, (· < 4), 4⟩

def start : Machine Unit 1 where
  global _ := 0
  lds _ _ := 0
  wave _ _ := { regs, pc := 0 }

def share : Pending := .store .lds [(0, 1), (0, 2)]

def fetch : Pending := .vload .lds 3 regs.exec [Vector.replicate 64 (some 0)]

/-- The word that remains in LDS. -/
def word (c : Fin 2) : Word := BitVec.ofNat 32 (c.val + 1)

def result (c : Fin 2) : Pending := .store .global [(0, word c), (0, word c)]

def zero : Memory := fun _ => 0

def plan (c : Fin 2) : Plan Unit 1 where
  globalStart := zero
  globalEnd := zero.put 4 [(0, word c)]
  ldsAt _ interval := if interval = 0 then zero else zero.put 4 [(0, word c)]
  globalOwner byte := if byte < 4 then some ((), 0) else none
  ldsOwner _ interval byte := if interval = 0 ∧ byte < 4 then some 0 else none

/-- The first interval stores both words. -/
def cells : Cells Unit 1 where
  mixed _ interval byte := interval = 0 ∧ byte < 4

/-- The registers after the load. -/
def loaded (c : Fin 2) : Regs := regs.setAll (fetch.regWrites ((plan c).target () 1))

def point (c : Fin 2) : Nat → Point
  | 0 => { regs, pc := 0 }
  | 1 => { regs, pc := 1, lgkm := [share], issued := [share], recent := [share] }
  | 2 => { regs, pc := 2, issued := [share], recent := [share] }
  | 3 => { regs, pc := 3, interval := 1, issued := [share] }
  | 4 => { regs := loaded c, pc := 4, interval := 1, lgkm := [fetch], issued := [fetch, share]
           recent := [fetch] }
  | 5 => { regs := loaded c, pc := 5, interval := 1, issued := [fetch, share], recent := [fetch] }
  | 6 => { regs := loaded c, pc := 6, interval := 1, vm := [result c]
           issued := [result c, fetch, share], recent := [result c, fetch] }
  | _ => { regs := loaded c, pc := 6, interval := 1, issued := [result c, fetch, share]
           recent := [result c, fetch], finished := true }

def path (c : Fin 2) : Path Unit 1 where
  point _ _ := point c
  length _ _ := 7
  barriers _ := 1

theorem shares (next : Nat) :
    Instr.effect (.store 1 2 (.lds 1 0)) regs next = .memory .lgkm share := by
  refine congrArg (fun writes => Effect.memory .lgkm (.store .lds writes)) ?_
  decide +kernel

theorem fetches (next : Nat) :
    Instr.effect (.load 1 3 (.lds 1 0)) regs next = .memory .lgkm fetch := by
  refine congrArg (fun words => Effect.memory .lgkm (.vload .lds 3 regs.exec words)) ?_
  decide +kernel

theorem results (c : Fin 2) (next : Nat) :
    Instr.effect (.store 1 3 (.global 4 0)) (loaded c) next = .memory .vm (result c) := by
  refine congrArg (fun writes => Effect.memory .vm (.store .global writes)) ?_
  revert c
  decide +kernel

theorem quiet_share : ∀ op ∈ ([] : List Pending) ++ [share],
    op.hazard (.waitcnt none true) = false := by decide +kernel

theorem quiet_fetch : ∀ op ∈ ([] : List Pending) ++ [fetch],
    op.hazard (.waitcnt none true) = false := by decide +kernel

theorem quiet_result (c : Fin 2) : ∀ op ∈ [result c] ++ ([] : List Pending),
    op.hazard .endpgm = false := by revert c; decide +kernel

theorem fetch_reads : ∀ entry ∈ fetch.reads, entry = (.lds, 0) := by decide +kernel

theorem fetch_inside : 0 % fetch.size = 0 ∧ 0 + fetch.size ≤ access.ldsBytes := by
  simp [fetch, Pending.size, access]

attribute [local irreducible] loaded in
theorem stores_next (c : Fin 2) :
    (plan c).NextWith cells program access () 0 (point c 5) (point c 6) := by
  refine .plan (.vm (instr := .store 1 3 (.global 4 0)) (size := 1) (op := result c) rfl rfl
    (by simp [point]) (results c _) { allowed := ⟨?_, ?_, ?_⟩, reads := ?_, stores := ?_ })
  · intro entry member; simp [result, Pending.reads] at member
  · intro entry member
    have here : entry = (0, word c) := by
      simpa [result, Pending.written, Pending.stores] using member
    subst here
    exact ⟨rfl, fun k small => by simpa [access, result, Pending.size] using small⟩
  · intro entry member; simp [result, Pending.written, Pending.stores] at member
  · intro entry member; simp [result, Pending.reads] at member
  · intro space entry member k small
    cases space with
    | lds => simp [result, Pending.stores] at member
    | global =>
      have here : entry = (0, word c) := by simpa [result, Pending.stores] using member
      subst here
      have small : k < 4 := small
      simp [Owned, target, plan, Memory.put, small]

theorem next (c : Fin 2) (n : Nat) (less : n < 7) :
    (plan c).NextWith cells program access () 0 (point c n) (point c (n + 1)) := by
  match n with
  | 0 =>
    refine .share (op := share) (queue := .lgkm) (size := 1) (instr := .store 1 2 (.lds 1 0))
      rfl rfl (by simp [point]) (shares _) ⟨by simp [share, Pending.reads], ?_, ?_⟩ rfl ?_
    · intro entry member; simp [share, Pending.written, Pending.stores] at member
    · decide +kernel
    · intro space entry member
      cases space with
      | global => simp [share, Pending.stores] at member
      | lds =>
        have here : entry.1 = 0 := by
          simp only [share, Pending.stores, ite_true, List.mem_cons, List.not_mem_nil,
            or_false] at member
          rcases member with rfl | rfl <;> rfl
        refine .inr (.inr (.inl ⟨rfl, fun k small => ?_⟩))
        have small : k < 4 := small
        simp [Owned, plan, cells, point, here, small]
  | 1 => exact .plan (.wait (instr := .waitcnt none true) (size := 1) rfl rfl quiet_share rfl)
  | 2 => exact .plan (.barrier (instr := .barrier) (size := 1) rfl rfl rfl rfl (by simp [point]))
  | 3 =>
    refine .plan (.lgkm (instr := .load 1 3 (.lds 1 0)) (size := 1) (op := fetch) rfl rfl
      (by simp [point]) (fetches _) { allowed := ⟨?_, ?_, ?_⟩, reads := ?_, stores := ?_ })
    · intro entry member; obtain rfl := fetch_reads entry member; exact fetch_inside
    · intro entry member; simp [fetch, Pending.written, Pending.stores] at member
    · intro entry member; simp [fetch, Pending.written, Pending.stores] at member
    · intro entry member k _
      obtain rfl := fetch_reads entry member
      exact ⟨by simp [Free, plan, point], rfl⟩
    · intro space entry member; simp [fetch, Pending.stores] at member
  | 4 => exact .plan (.wait (instr := .waitcnt none true) (size := 1) rfl rfl quiet_fetch rfl)
  | 5 => exact stores_next c
  | 6 => exact .plan (.exit (instr := .endpgm) (size := 1) rfl rfl (quiet_result c) rfl)

theorem valid (c : Fin 2) : (plan c).ValidWith cells program access start (path c) where
  waves_start _ _ := rfl
  points_start _ _ := rfl
  global_start := rfl
  lds_start _ := rfl
  next _ i n less := by obtain rfl := Subsingleton.elim i 0; exact next c n less
  finished _ _ := rfl
  barriers _ _ := Nat.le_refl _
  stale_start _ _ _ _ h := h
  reads_apart _ _ _ _ _ _ := .inl ⟨rfl, rfl, rfl⟩
  stores_apart _ _ _ _ _ _ := rfl
  cells_apart _ shared := absurd rfl shared
  cells_covered _ shared := absurd rfl shared
  sums _ _ _ sum := by cases sum
  global_covered byte _ := by
    by_cases small : byte < 4
    · exact .inr ⟨(), 0, result c, by simp [path, point], (0, word c),
        by simp [result, Pending.stores], Nat.zero_le _, by simpa [result,
            Pending.size] using small⟩
    · exact .inl (by simp [plan, Memory.put, small])
  lds_covered _ interval less byte := by
    obtain rfl : interval = 0 := by simpa [path] using less
    by_cases small : byte < 4
    · exact .inr ⟨0, 2, by simp [path], rfl, fun _ => rfl, share, by simp [path, point], (0, 1),
        by simp [share, Pending.stores], Nat.zero_le _, by simpa [share, Pending.size] using small⟩
    · exact .inl (by simp [plan, Memory.put, small])
  mixed_once _ _ n less op issued byte mixed _ old member := by
    have less : n < 7 := less
    match n with
    | 0 => simp [path, point] at member
    | 1 | 2 => simp [path, point] at issued
    | 3 | 4 | 5 | 6 => exact absurd mixed.1 (by simp [path, point])
  mixed_lands _ _ n less opens op member := by
    have less : n < 7 := less
    match n with
    | 2 => simp [path, point, Point.carried] at member
    | 0 | 1 | 3 | 4 | 5 | 6 => exact absurd rfl opens

/-- Lane order decides which word remains. -/
theorem family : Choices plan (fun _ => cells) path program access start where
  valid := valid
  adapts c g i n less op order issued mixed perm := by
    have less : n < 7 := less
    match n with
    | 1 | 2 => simp [path, point] at issued
    | 3 | 4 | 5 | 6 =>
      obtain ⟨_, ⟨first, _⟩, _⟩ := mixed
      exact absurd first (by simp [path, point])
    | 0 =>
      obtain rfl : op = share := by simpa [path, point, eq_comm] using issued
      have orders : order = [(0, 1), (0, 2)] ∨ order = [(0, 2), (0, 1)] := by
        have perm : order.Perm [(0, 1), (0, 2)] := perm
        obtain ⟨first, last, rfl⟩ := List.length_eq_two.mp perm.length_eq
        have one := perm.subset (List.mem_cons_self (a := first) (l := [last]))
        have two := perm.subset (List.mem_cons_of_mem first (List.mem_singleton_self last))
        have different : first ≠ last := by
          have := perm.nodup_iff.mpr (by decide)
          simpa using this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at one two
        rcases one with rfl | rfl <;> rcases two with rfl | rfl <;> simp_all
      have remains : ∃ c' : Fin 2, ∀ memory : Memory,
          memory.put 4 order = memory.put 4 [(0, word c')] := by
        rcases orders with rfl | rfl
        · refine ⟨1, fun memory => funext fun byte => ?_⟩
          by_cases small : byte < 4 <;> simp [Memory.put, word, small]
        · refine ⟨0, fun memory => funext fun byte => ?_⟩
          by_cases small : byte < 4 <;> simp [Memory.put, word, small]
      obtain ⟨c', remains⟩ := remains
      refine ⟨c', fun h interval before => ?_, ?_⟩
      · obtain rfl : interval = 0 :=
          Nat.le_zero.mp (before.resolve_left fun other => other rfl)
        rfl
      · refine Eq.trans ?_ (remains _).symm
        funext byte
        by_cases small : byte < 4 <;> simp [plan, path, point, Memory.put, small]

/-- The machine after the store of the lanes was issued. -/
def issued : Machine Unit 1 := start.setWave () 0 { regs, pc := 1, lgkm := [share] }

/-- The words land with lane 0 last. -/
def swapped : Completion := ⟨fun _ _ => issued.lds (), fun space =>
  if space = .lds then [(0, 2), (0, 1)] else [], issued.global⟩

def landed : Machine Unit 1 := issued.complete () 0 share { regs, pc := 1 } swapped

theorem reaches_issued : Machine.Reachable program start issued :=
  .step .start (.issue () 0 (.memory (w := { regs, pc := 0 }) (queue := .lgkm)
    (instr := .store 1 2 (.lds 1 0)) (size := 1) rfl rfl (shares _)))

theorem reaches_landed : Machine.Reachable program start landed := by
  refine .step reaches_issued (.completeLgkm () 0 (before := []) (after := []) rfl
    (.inr (by simp)) ⟨fun _ _ _ _ => .inl rfl, fun _ => nofun, fun _ => .inl rfl, fun space => ?_⟩)
  cases space with
  | global => exact .refl _
  | lds => exact .swap _ _ _

/-- The rest of the program on coherent memory. -/
def rest : List (Machine.Agent Unit 1) :=
  [.issue () 0, .issue () 0, .barrier (), .issue () 0, .lgkm () 0 0, .issue () 0, .issue () 0,
    .vm () 0, .issue () 0]

/-- A finished machine whose first global word is `value`. -/
def ends (value : Word) (m : Machine Unit 1) : Bool :=
  decide ((m.wave () 0).status = .done) && decide (m.global.read 0 = value)

theorem reaches_value {middle : Machine Unit 1} (reached : Machine.Reachable program start middle)
    {schedule : List (Machine.Agent Unit 1)} {value : Word}
    (run : (middle.run? program schedule).any (ends value) = true) :
    ∃ m, Machine.Reachable program start m ∧ m.Finished ∧ m.global.read 0 = value := by
  cases found : middle.run? program schedule with
  | none => rw [found] at run; cases run
  | some m =>
    rw [found] at run
    simp only [Option.any_some, ends, Bool.and_eq_true, decide_eq_true_eq] at run
    refine ⟨m, reached.trans (Machine.schedule_expected _ _ _ _ _ _ found).reachable,
      fun _ i => ?_, run.2⟩
    obtain rfl := Subsingleton.elim i 0
    exact run.1

end EitherLane

open EitherLane in
theorem either_lane_expected : EitherLaneExpected := by
  have correct := choices_expected _ _ _ _ _ _ _ _ _ 7 (fun _ _ _ => Nat.le_refl _) family
  obtain ⟨bound, correct⟩ := correct
  have holds (memory : Memory) (ends : ∃ c, (plan c).Outcome cells memory) :
      (fun memory => memory.read 0 = 1 ∨ memory.read 0 = 2) memory := by
    obtain ⟨c, outcome⟩ := ends
    have final : memory = (plan c).globalEnd := funext fun byte => outcome.1 byte rfl
    rw [final]
    clear outcome final
    revert c
    decide +kernel
  refine ⟨program, access, start, ⟨bound, { correct with
    races := fun m r g i h j different a ha b hb space byte shared conflict => ?_
    result := fun m r finished => holds _ (correct.result m r finished)
    leaves := fun m r finished memory left => holds _ (correct.leaves m r finished memory left) }⟩, ?_⟩
  · rcases correct.races m r g i h j different a ha b hb space byte shared conflict with
      ⟨-, ⟨_, cell⟩, -⟩ | ⟨-, ⟨_, _, joint⟩, -⟩
    · exact absurd rfl cell
    · exact absurd rfl joint
  · intro value member
    rcases List.mem_cons.mp member with rfl | member
    · exact reaches_value reaches_landed (schedule := rest) (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp member
      exact reaches_value reaches_issued (schedule := .lgkm () 0 0 :: rest) (by decide +kernel)

end AMDGPU.Plan
