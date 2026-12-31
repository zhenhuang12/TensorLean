import AMDGPU.Reconstruct.CarrySpec
import AMDGPU.Reconstruct.Choices
import AMDGPU.Reconstruct.Refute

/-! Two programs whose LDS operations cross a barrier. They are test inputs of the verifier and
correspond to no kernel. -/

namespace AMDGPU.Plan

/-- A computed schedule that brings both waves to a barrier while an operation of wave 0 that passes
`test` is outstanding. -/
theorem crossed_of_run {program : Program} {start : Machine Unit 2} {test : Pending → Bool}
    {schedule : List (Machine.Agent Unit 2)}
    (run : (start.run? program schedule).any (fun m =>
      decide (∀ i, (m.wave () i).status = .barrier) && (m.wave () 0).lgkm.any test) = true) :
    ∃ op, Crossed program start op ∧ test op = true := by
  cases found : start.run? program schedule with
  | none => rw [found] at run; cases run
  | some m =>
    rw [found] at run
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at run
    obtain ⟨waiting, op, member, passes⟩ := run
    refine ⟨op, ⟨m, .step (Machine.schedule_expected _ _ _ _ _ _ found).reachable
      (.release () ⟨0, waiting 0⟩ fun j running => ?_), waiting, 0, ?_⟩, passes⟩
    · rw [waiting j] at running; cases running
    · simp [Wave.outstanding, member]

/-- The operation loads or stores the first LDS word. -/
def loadsFirst (op : Pending) : Bool := op.reads.any (· = (.lds, 0)) && op.size == 4

def storesFirst (op : Pending) : Bool := (op.placed .lds).any (·.1 = 0) && op.size == 4

theorem loadsFirst_reads {op : Pending} (loads : loadsFirst op = true) : op.ReadsAt .lds 0 := by
  simp only [loadsFirst, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq] at loads
  obtain ⟨⟨entry, member, rfl⟩, size⟩ := loads
  exact ⟨_, member, rfl, Nat.le_refl _, by simp [size]⟩

theorem storesFirst_stores {op : Pending} (stores : storesFirst op = true) :
    op.StoresAt .lds 0 := by
  simp only [storesFirst, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq] at stores
  obtain ⟨⟨entry, member, first⟩, size⟩ := stores
  exact ⟨entry, member, by omega, by omega⟩

namespace Carry

/-- Lane 0 is active. Registers 1 and 5 hold the address of the wave's word, and register 2 its
value. -/
def regs (i : Fin 2) : Regs where
  sgpr index := if index = execReg then 1 else 0
  vgpr index := if index = 1 ∨ index = 5 then Vector.replicate 64 (BitVec.ofNat 32 (4 * i.val))
    else if index = 2 then Vector.replicate 64 (BitVec.ofNat 32 (i.val + 1))
    else Vector.replicate 64 0
  scc := false

def code : List Instr :=
  [.store 1 2 (.lds 1 0), .barrier, .waitcnt none true, .load 1 3 (.lds 1 0), .barrier,
    .waitcnt none true, .store 1 0 (.lds 1 0), .store 1 3 (.global 5 0), .endpgm]

def program : Program := fun pc => code[pc]?.map (·, 1)

def access : Access := ⟨fun _ => False, (· < 8), 8⟩

def start : Machine Unit 2 where
  global _ := 0
  lds _ _ := 0
  wave _ i := { regs := regs i, pc := 0 }

/-- The word of a wave and its address. -/
def own (i : Fin 2) (value : Word) : List (Nat × Word) := [(4 * i.val, value)]

def value (i : Fin 2) : Word := BitVec.ofNat 32 (i.val + 1)

def share (i : Fin 2) : Pending := .store .lds (own i (value i))

def fetch (i : Fin 2) : Pending := .vload .lds 3 (regs i).exec [Vector.replicate 64 (some (4 * i.val))]

def clear (i : Fin 2) : Pending := .store .lds (own i 0)

def result (i : Fin 2) : Pending := .store .global (own i (value i))

def zero : Memory := fun _ => 0

/-- Both waves have stored their word. -/
def filled : Memory := zero.put 4 [(0, 1), (4, 2)]

def owner (byte : Nat) : Option (Fin 2) :=
  if byte < 4 then some 0 else if byte < 8 then some 1 else none

def plan : Plan Unit 2 where
  globalStart := zero
  globalEnd := filled
  ldsAt _ interval := if interval = 1 ∨ interval = 2 then filled else zero
  globalOwner byte := (owner byte).map ((), ·)
  ldsOwner _ _ := owner

/-- In the last interval each wave overwrites the word that its outstanding load reads. -/
def cells : Cells Unit 2 where
  handed _ interval _ := interval = 2

/-- The registers after the load. -/
def loaded (i : Fin 2) : Regs := (regs i).setAll ((fetch i).regWrites (plan.target () 1))

def point (i : Fin 2) : Nat → Point
  | 0 => { regs := regs i, pc := 0 }
  | 1 => { regs := regs i, pc := 1, lgkm := [share i], issued := [share i], recent := [share i] }
  | 2 => { regs := regs i, pc := 2, interval := 1, lgkm := [share i], issued := [share i]
           recent := [share i] }
  | 3 => { regs := regs i, pc := 3, interval := 1, issued := [share i], recent := [share i] }
  | 4 => { regs := loaded i, pc := 4, interval := 1, lgkm := [fetch i], issued := [fetch i, share i]
           recent := [fetch i, share i] }
  | 5 => { regs := loaded i, pc := 5, interval := 2, lgkm := [fetch i], issued := [fetch i, share i]
           recent := [fetch i] }
  | 6 => { regs := loaded i, pc := 6, interval := 2, issued := [fetch i, share i]
           recent := [fetch i] }
  | 7 => { regs := loaded i, pc := 7, interval := 2, lgkm := [clear i]
           issued := [clear i, fetch i, share i], recent := [clear i, fetch i] }
  | 8 => { regs := loaded i, pc := 8, interval := 2, vm := [result i], lgkm := [clear i]
           issued := [result i, clear i, fetch i, share i]
           recent := [result i, clear i, fetch i] }
  | _ => { regs := loaded i, pc := 8, interval := 2
           issued := [result i, clear i, fetch i, share i]
           recent := [result i, clear i, fetch i], finished := true }

def path : Path Unit 2 where
  point _ := point
  length _ _ := 9
  barriers _ := 2

theorem shares (i : Fin 2) (next : Nat) :
    Instr.effect (.store 1 2 (.lds 1 0)) (regs i) next = .memory .lgkm (share i) := by
  refine congrArg (fun writes => Effect.memory .lgkm (.store .lds writes)) ?_
  revert i
  decide +kernel

theorem fetches (i : Fin 2) (next : Nat) :
    Instr.effect (.load 1 3 (.lds 1 0)) (regs i) next = .memory .lgkm (fetch i) := by
  refine congrArg (fun words => Effect.memory .lgkm (.vload .lds 3 (regs i).exec words)) ?_
  revert i
  decide +kernel

theorem clears (i : Fin 2) (next : Nat) :
    Instr.effect (.store 1 0 (.lds 1 0)) (loaded i) next = .memory .lgkm (clear i) := by
  refine congrArg (fun writes => Effect.memory .lgkm (.store .lds writes)) ?_
  revert i
  decide +kernel

theorem results (i : Fin 2) (next : Nat) :
    Instr.effect (.store 1 3 (.global 5 0)) (loaded i) next = .memory .vm (result i) := by
  refine congrArg (fun writes => Effect.memory .vm (.store .global writes)) ?_
  revert i
  decide +kernel

theorem quiet : ∀ i : Fin 2, (∀ op ∈ [share i, fetch i], op.hazard (.waitcnt none true) = false) ∧
    (clear i).hazard (.store 1 3 (.global 5 0)) = false ∧
    ∀ op ∈ [result i, clear i], op.hazard .endpgm = false := by decide +kernel

theorem fetch_reads : ∀ i : Fin 2, ∀ entry ∈ (fetch i).reads, entry = (.lds, 4 * i.val) := by
  decide +kernel

theorem fetch_silent (i : Fin 2) (space : Space) : (fetch i).written space = [] := by
  cases space <;> rfl

theorem owner_own : ∀ i : Fin 2, ∀ k < 4, owner (4 * i.val + k) = some i := by decide +kernel

theorem filled_own : ∀ i : Fin 2, ∀ k < 4, filled (4 * i.val + k) = wordByte (value i) k := by
  decide +kernel

theorem zero_own (i : Fin 2) (k : Nat) : zero (4 * i.val + k) = wordByte 0 k := by
  simp [zero, wordByte]

theorem owned (i : Fin 2) (interval : Nat) (space : Space) {k : Nat} (small : k < 4) :
    plan.Owned () i interval space (4 * i.val + k) := by
  cases space with
  | global => simp [Owned, plan, owner_own i k small]
  | lds => exact owner_own i k small

/-- A store to the own word is allowed and has its planned value. -/
theorem store_valid (i : Fin 2) (interval : Nat) (space : Space) (word : Word)
    (planned : ∀ k < 4, plan.target () interval space (4 * i.val + k) = wordByte word k) :
    plan.OpValid access () i interval (.store space (own i word)) where
  allowed := by
    have low : 4 * i.val + 4 ≤ 8 := by omega
    have aligned : 4 * i.val % 4 = 0 := by omega
    refine ⟨by simp [Pending.reads], fun entry member => ?_, fun entry member => ?_⟩ <;>
      cases space <;> simp [Pending.written, Pending.stores, own] at member <;> subst member
    · exact ⟨aligned, fun k small => show 4 * i.val + k < 8 by
        have : k < 4 := small
        omega⟩
    · exact ⟨aligned, low⟩
  reads := by simp [Pending.reads]
  stores := by
    intro space' entry member k small
    by_cases same : space = space'
    · subst same
      obtain rfl : entry = (4 * i.val, word) := by simpa [Pending.stores, own] using member
      exact ⟨owned i interval space small, planned k small⟩
    · simp [Pending.stores, same] at member

theorem stores_own {i : Fin 2} {space space' : Space} {word : Word} {entry : Nat × Word}
    (member : entry ∈ Pending.stores space' (.store space (own i word))) :
    space = space' ∧ entry = (4 * i.val, word) := by
  by_cases same : space = space'
  · exact ⟨same, by simpa [Pending.stores, own, same] using member⟩
  · simp [Pending.stores, same] at member

theorem next (i : Fin 2) (n : Nat) (less : n < 9) :
    plan.NextWith cells program access () i (point i n) (point i (n + 1)) := by
  match n with
  | 0 =>
    exact .plan (.lgkm (instr := .store 1 2 (.lds 1 0)) (size := 1) (op := share i) rfl rfl
      (by simp [point]) (shares i _) (store_valid i 0 .lds _ (filled_own i)))
  | 1 =>
    -- The store crosses, and its bytes stay with the wave.
    refine .plan (.carry (instr := .barrier) (size := 1) rfl rfl rfl fun op member => ?_)
    obtain rfl : op = share i := by
      simpa [point] using (Point.mem_carried.mp member).1
    refine ⟨fun entry member k small => ?_, by simp [share, Pending.reads], nofun⟩
    rw [Pending.puts_plain rfl] at member
    obtain ⟨-, rfl⟩ := stores_own member
    exact ⟨owned i 1 .lds small, filled_own i k small⟩
  | 2 =>
    exact .plan (.wait (instr := .waitcnt none true) (size := 1) rfl rfl
      (fun op member => (quiet i).1 op (by simp [point] at member; simp [member])) rfl)
  | 3 =>
    refine .plan (.readback (instr := .load 1 3 (.lds 1 0)) (size := 1) (queue := .lgkm)
      (op := fetch i) rfl rfl (by simp [point]) (fetches i _) ⟨?_, ?_, ?_⟩ (fetch_silent i) ?_)
    · intro entry member
      rw [fetch_reads i entry member]
      exact ⟨show 4 * i.val % 4 = 0 by omega, show 4 * i.val + 4 ≤ 8 by omega⟩
    · simp [fetch_silent]
    · simp [fetch_silent]
    · intro entry member k small
      rw [fetch_reads i entry member]
      have small : k < 4 := small
      exact .inr ⟨rfl, owned i 1 .lds small, share i, by simp [point, Point.stored],
        by simp [point], (4 * i.val, value i), by simp [share, Pending.stores, own],
        Nat.le_add_right _ _, Nat.add_lt_add_left small _⟩
  | 4 =>
    -- The load crosses, and the wave will store to its bytes.
    refine .carry (instr := .barrier) (size := 1) rfl rfl rfl fun op member => ?_
    obtain rfl : op = fetch i := by
      simpa [point] using (Point.mem_carried.mp member).1
    refine ⟨by simp [fetch, Pending.puts, Pending.stores], fun entry member _ k small => .inr ?_, nofun⟩
    rw [fetch_reads i entry member]
    refine ⟨owned i 2 .lds small, rfl, id, fun store member stores => ?_⟩
    obtain rfl : store = fetch i := by simpa [point] using member
    obtain ⟨_, never, _⟩ := stores
    simp [fetch, Pending.stores] at never
  | 5 =>
    exact .plan (.wait (instr := .waitcnt none true) (size := 1) rfl rfl
      (fun op member => (quiet i).1 op (by simp [point] at member; simp [member])) rfl)
  | 6 =>
    exact .plan (.lgkm (instr := .store 1 0 (.lds 1 0)) (size := 1) (op := clear i) rfl rfl
      (by simp [point]) (clears i _) (store_valid i 2 .lds 0 fun k _ => zero_own i k))
  | 7 =>
    exact .plan (.vm (instr := .store 1 3 (.global 5 0)) (size := 1) (op := result i) rfl rfl
      (fun op member => by
        obtain rfl : op = clear i := by simpa [point] using member
        exact (quiet i).2.1) (results i _) (store_valid i 2 .global _ (filled_own i)))
  | 8 => exact .plan (.exit (instr := .endpgm) (size := 1) rfl rfl (quiet i).2.2 rfl)

theorem owner_some {byte : Nat} (small : byte < 8) :
    ∃ i : Fin 2, 4 * i.val ≤ byte ∧ byte < 4 * i.val + 4 := by
  by_cases low : byte < 4
  · exact ⟨0, by simp, by simpa using low⟩
  · exact ⟨1, by simp; omega, by simp; omega⟩

theorem filled_outside {byte : Nat} (large : ¬byte < 8) : filled byte = zero byte := by
  simp [filled, Memory.put, show ¬byte < 4 by omega, large]

theorem valid : plan.ValidWith cells program access start path where
  waves_start _ _ := rfl
  points_start _ _ := rfl
  global_start := rfl
  lds_start _ := rfl
  next _ i n less := next i n less
  finished _ _ := rfl
  barriers _ _ := Nat.le_refl _
  stale_start _ _ _ _ h := h
  reads_apart _ _ _ _ _ _ := .inl ⟨rfl, rfl, rfl⟩
  stores_apart _ _ _ _ _ _ := rfl
  cells_apart _ shared := absurd rfl shared
  cells_covered _ shared := absurd rfl shared
  sums _ _ _ sum := by cases sum
  global_covered byte _ := by
    by_cases small : byte < 8
    · obtain ⟨i, low, high⟩ := owner_some small
      exact .inr ⟨(), i, result i, by simp [path, point], (4 * i.val, value i),
        by simp [result, Pending.stores, own], low, high⟩
    · exact .inl (filled_outside small)
  lds_covered _ interval less byte := by
    have less : interval < 2 := less
    by_cases small : byte < 8
    · obtain ⟨i, low, high⟩ := owner_some small
      match interval with
      | 0 => exact .inr ⟨i, 1, by simp [path], rfl, fun _ => rfl, share i, by simp [path, point],
          (4 * i.val, value i), by simp [share, Pending.stores, own], low, high⟩
      | 1 => exact .inl rfl
    · match interval with
      | 0 => exact .inl (filled_outside small)
      | 1 => exact .inl rfl
  handed_loads _ i n less op issued byte handed stores old member := by
    have less : n < 9 := less
    match n with
    | 0 | 1 | 2 | 3 | 4 => cases handed
    | 5 | 6 | 8 => simp [path, point] at member issued
    | 7 =>
      obtain rfl : old = clear i := by simpa [path, point] using member
      rintro ⟨_, never, _⟩
      simp [clear, Pending.reads] at never

/-- Both waves run to their first or second barrier while the memory operation is outstanding. -/
def first : List (Machine.Agent Unit 2) :=
  [.issue () 0, .issue () 0, .issue () 1, .issue () 1]

def second : List (Machine.Agent Unit 2) :=
  first ++ [.barrier (), .lgkm () 0 0, .lgkm () 1 0, .issue () 0, .issue () 1, .issue () 0,
    .issue () 1, .issue () 0, .issue () 1]

/-! ### A load that another wave overwrites -/

namespace Race

/-- Register 1 holds the address that a wave loads, and register 2 the other wave's. -/
def regs (i : Fin 2) : Regs where
  sgpr index := if index = execReg then 1 else 0
  vgpr index := if index = 1 then Vector.replicate 64 (BitVec.ofNat 32 (4 * i.val))
    else if index = 2 then Vector.replicate 64 (BitVec.ofNat 32 (4 - 4 * i.val))
    else Vector.replicate 64 0
  scc := false

def program : Program := fun pc =>
  [Instr.load 1 3 (.lds 1 0), .barrier, .store 1 0 (.lds 2 0), .waitcnt none true,
    .endpgm][pc]?.map (·, 1)

def start : Machine Unit 2 where
  global _ := 0
  lds _ _ := 0
  wave _ i := { regs := regs i, pc := 0 }

def access : Access := ⟨fun _ => False, fun _ => False, 8⟩

/-- Both waves pass the barrier, and wave 1 stores while the load of wave 0 is outstanding. -/
def schedule : List (Machine.Agent Unit 2) :=
  first ++ [.barrier (), .issue () 1]

end Race

end Carry

open Carry in
theorem carry_expected : CarryExpected := by
  obtain ⟨bound, correct⟩ := single_result_expected Unit Unit 2 _ _ _ _ _ _ 9 filled
    (fun _ _ _ => Nat.le_refl _) (one_choice_expected _ _ _ _ _ _ _ _ (fun _ _ _ => id) (fun _ _ _ => rfl) valid)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl)
  obtain ⟨store, crossed, stores⟩ := crossed_of_run (start := start) (program := program)
    (schedule := first) (test := storesFirst) (by decide +kernel)
  obtain ⟨load, crossed', loads⟩ := crossed_of_run (start := start) (program := program)
    (schedule := second) (test := loadsFirst) (by decide +kernel)
  exact ⟨program, access, start, filled, ⟨bound, correct⟩, by decide +kernel, by decide +kernel,
    ⟨store, crossed, storesFirst_stores stores⟩, ⟨load, crossed', loadsFirst_reads loads⟩⟩

/-- Wave 0 has a load and wave 1 a store of the first LDS word outstanding. -/
def races (m : Machine Unit 2) : Bool :=
  (m.wave () 0).lgkm.any loadsFirst && (m.wave () 1).lgkm.any fun op =>
    storesFirst op && !op.isLate

theorem race_of_races {m : Machine Unit 2} (races : races m = true) : m.Race := by
  simp only [Plan.races, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at races
  obtain ⟨⟨load, inside, loads⟩, store, inside', stores, plain⟩ := races
  obtain ⟨entry, member, covers⟩ := storesFirst_stores stores
  refine ⟨(), 1, (), 0, by simp, store, by simp [Wave.outstanding, inside'], load,
    by simp [Wave.outstanding, inside], .lds, 0, fun _ => rfl,
    ⟨entry, (Pending.plain_land plain).2 .lds ▸ Pending.placed_plain plain ▸ member, covers⟩, .inl (loadsFirst_reads loads), ?_⟩
  rintro ⟨atomic, -⟩
  cases store with
  | rmw | lanewise => cases plain
  | _ => cases atomic

open Carry in
theorem carry_race_expected : CarryRaceExpected := by
  obtain ⟨load, crossed, loads⟩ := crossed_of_run (start := Race.start) (program := Race.program)
    (schedule := first) (test := loadsFirst) (by decide +kernel)
  have run : (Race.start.run? Race.program Race.schedule).any races = true := by decide +kernel
  cases found : Race.start.run? Race.program Race.schedule with
  | none => rw [found] at run; cases run
  | some m =>
    rw [found] at run
    have race := race_of_races run
    have reached := (Machine.schedule_expected _ _ _ _ _ _ found).reachable
    exact ⟨Race.program, Race.access, Race.start, ⟨load, crossed, loadsFirst_reads loads⟩,
      ⟨m, reached, race⟩, fun ⟨_, _, correct⟩ => correct.no_race m reached race⟩

end AMDGPU.Plan
