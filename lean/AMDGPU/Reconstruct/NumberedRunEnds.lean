import AMDGPU.Reconstruct.NumberedRun
import AMDGPU.Reconstruct.NumberedRunEndsSpec
import AMDGPU.Reconstruct.PlainCode
import AMDGPU.Reconstruct.Sharing

/-! Runs of two barriers that end and meet the premises of `NumberedRunExpected`. What the waves do follows from checks of the list of instructions
(`PlainCode`). That the runs end follows from the barrier of PTX that they are an execution of. -/

namespace AMDGPU.Lowering.Rows

namespace BarEnds

open Plain

/-- The wait for the warps of the list. -/
def waitsFor (c : WarpRegs) (warps : List Nat) : List Instr :=
  warps.flatMap fun other => c.watch other ++ [.cbranch .scc1 (-((c.watch other).length + 1 : Nat))]

/-- The code of a wave with the warps `2 * wave` and `2 * wave + 1`. -/
def part (wave : Nat) : List Instr :=
  ([0, 16].flatMap fun base => (someRegs base).arrive 4 (2 * wave) ++ (someRegs base).arrive 4 (2 * wave + 1) ++ waitsFor (someRegs base) [0, 1, 2, 3]) ++
    (([0, 16].flatMap fun base => (someRegs base).leave (2 * wave) ++ (someRegs base).leave (2 * wave + 1)) ++ [.endpgm])

/-- The code of wave 0, and behind it that of wave 1. -/
def code : List Instr := part 0 ++ part 1

abbrev held : List (Nat × Word) := [(3, 0)]

/-- Lane 0 is active, and all VGPRs hold 0. -/
def regs : Regs where
  sgpr index := if index = execReg then 1 else 0
  vgpr _ := Vector.replicate 64 0
  scc := false

/-- Each wave is at the beginning of its code. -/
def launch : Machine Unit 2 where
  global _ := 0
  lds _ _ := 0
  wave _ i := { regs, pc := 289 * i }

def site (warp : Nat) : Fin 2 := Fin.ofNat 2 (warp / 2)

/-! Where the pieces of code are. -/

def first (warp : Nat) : Nat := 289 * (warp / 2)
def arrives (barrier warp : Nat) : Nat := 289 * (warp / 2) + 136 * barrier + 48 * (warp % 2)
def waitsAt (barrier warp : Nat) : Nat := 289 * (warp / 2) + 136 * barrier + 96
def leaves (barrier warp : Nat) : Nat := 289 * (warp / 2) + 272 + 8 * barrier + 4 * (warp % 2)

/-! ### Checks of the list -/

theorem size : code.length = 578 := by decide +kernel

theorem checked (pc : Nat) : plain code held pc = true := by
  rcases Nat.lt_or_ge pc 578 with small | large
  · exact (by decide +kernel : ∀ pc < 578, plain code held pc = true) pc small
  · rw [plain, List.getElem?_eq_none (by rw [size]; exact large)]

theorem entered_arrival : ∀ barrier < 2, ∀ warp < 4, Entered code (arrives barrier warp) (arrives barrier warp + 48) := by decide +kernel
theorem entered_leave : ∀ barrier < 2, ∀ warp < 4, Entered code (leaves barrier warp) (leaves barrier warp + 4) := by decide +kernel
theorem entered_end : ∀ barrier < 2, ∀ warp < 4, Entered code (leaves barrier warp) (first warp + 289) := by decide +kernel

/-- No instruction from `low` to `high` leads out of there. -/
def Closed (low high : Nat) : Prop := ∀ pc < 578, low ≤ pc ∧ pc < high → ∀ next ∈ leads code pc, low ≤ next ∧ next < high

instance (low high : Nat) : Decidable (Closed low high) := by unfold Closed; infer_instance

theorem Closed.all {low high : Nat} (closed : Closed low high) : ∀ pc, low ≤ pc ∧ pc < high → ∀ next ∈ leads code pc, low ≤ next ∧ next < high :=
  fun pc inside next member => closed pc (by rw [← size]; exact leads_inside member) inside next member

theorem closed_part : ∀ warp < 4, Closed (first warp) (first warp + 289) := by decide +kernel
theorem closed_arrival : ∀ barrier < 2, ∀ warp < 4, Closed (arrives barrier warp + 1) (first warp + 289) := by decide +kernel
theorem closed_leave : ∀ barrier < 2, ∀ warp < 4, Closed (leaves barrier warp) (first warp + 289) ∧ Closed (leaves barrier warp + 1) (first warp + 289) := by decide +kernel

/-- An atomic instruction that changes a word is at the end of an arrival or of the code for the end, and its address is the word of that warp. -/
def Changes (pc wave : Nat) : Prop :=
  match code[pc]? with
  | some (.atomic op _ (.lds addr _) data _) => op = .add ∧ data = 3 ∨
      ∃ barrier < 2, ∃ warp < 4, warp / 2 = wave ∧ (addr, BitVec.ofNat 32 (16 * barrier + 4 * warp)) ∈ known code held pc ∧
        (arrives barrier warp ≤ pc ∧ pc + 1 < arrives barrier warp + 48 ∨ leaves barrier warp < pc ∧ pc + 1 < leaves barrier warp + 4)
  | _ => True

instance (pc wave : Nat) : Decidable (Changes pc wave) := by unfold Changes; split <;> infer_instance

theorem changes : ∀ wave < 2, ∀ pc < 578, 289 * wave ≤ pc → pc < 289 * wave + 289 → Changes pc wave := by decide +kernel

theorem no_atom_before : ∀ barrier < 2, ∀ warp < 4, isAtom code (arrives barrier warp - 1) = false ∧ isAtom code (leaves barrier warp - 1) = false := by decide +kernel

theorem placed_arrival : ∀ barrier < 2, ∀ warp < 4, PlacedAt (listed code) (arrives barrier warp) ((someRegs (16 * barrier)).arrive 4 warp) (arrives barrier warp + 48) := by
  have same : ∀ barrier < 2, ∀ warp < 4, ((someRegs (16 * barrier)).arrive 4 warp).length = 48 ∧ ∀ k < ((someRegs (16 * barrier)).arrive 4 warp).length,
      code[arrives barrier warp + k]? = ((someRegs (16 * barrier)).arrive 4 warp)[k]? := by decide +kernel
  intro barrier small warp small'
  have := get_placed (same barrier small warp small').2
  rwa [(same barrier small warp small').1] at this

theorem placed_watch : ∀ barrier < 2, ∀ warp < 4, ∀ other < 4, PlacedAt (listed code) (waitsAt barrier warp + 10 * other)
    ((someRegs (16 * barrier)).watch other) (waitsAt barrier warp + 10 * other + 9) := by
  have same : ∀ barrier < 2, ∀ warp < 4, ∀ other < 4, ((someRegs (16 * barrier)).watch other).length = 9 ∧ ∀ k < ((someRegs (16 * barrier)).watch other).length,
      code[waitsAt barrier warp + 10 * other + k]? = ((someRegs (16 * barrier)).watch other)[k]? := by decide +kernel
  intro barrier small warp small' other small''
  have := get_placed (same barrier small warp small' other small'').2
  rwa [(same barrier small warp small' other small'').1] at this

theorem placed_waits : ∀ barrier < 2, ∀ warp < 4, (someRegs (16 * barrier)).Waits (listed code) (List.range 4) (waitsAt barrier warp) (waitsAt barrier warp + 40) := by
  intro barrier small warp small'
  have back : ∀ barrier < 2, ∀ warp < 4, ∀ other < 4, code[waitsAt barrier warp + 10 * other + 9]? = some (.cbranch .scc1 (-10)) := by decide +kernel
  have loop : ∀ other < 4, LoopAt (listed code) (waitsAt barrier warp + 10 * other) ((someRegs (16 * barrier)).watch other) (waitsAt barrier warp + 10 + 10 * other) :=
    fun other small'' => ⟨_, -10, 1, placed_watch barrier small warp small' other small'', by rw [listed, back barrier small warp small' other small'']; rfl,
      by omega, by omega⟩
  exact ⟨_, loop 0 (by omega), _, loop 1 (by omega), _, loop 2 (by omega), _, loop 3 (by omega), rfl⟩

theorem placed_leave : ∀ barrier < 2, ∀ warp < 4, PlacedAt (listed code) (leaves barrier warp) ((someRegs (16 * barrier)).leave warp) (leaves barrier warp + 4) := by
  have same : ∀ barrier < 2, ∀ warp < 4, ((someRegs (16 * barrier)).leave warp).length = 4 ∧ ∀ k < ((someRegs (16 * barrier)).leave warp).length,
      code[leaves barrier warp + k]? = ((someRegs (16 * barrier)).leave warp)[k]? := by decide +kernel
  intro barrier small warp small'
  have := get_placed (same barrier small warp small').2
  rwa [(same barrier small warp small').1] at this

/-- What a wave does between the code for the end of a warp at a barrier and `s_endpgm`. -/
def remaining (barrier warp : Nat) : List (WarpRegs × Nat) :=
  ([0, 16].flatMap fun base => [(someRegs base, 2 * (warp / 2)), (someRegs base, 2 * (warp / 2) + 1)]).drop (2 * barrier + warp % 2 + 1)

theorem placed_remaining : ∀ barrier < 2, ∀ warp < 4,
    PlacedAt (listed code) (leaves barrier warp + 4) ((remaining barrier warp).flatMap fun next => next.1.leave next.2) (first warp + 288) := by
  have same : ∀ barrier < 2, ∀ warp < 4, leaves barrier warp + 4 + ((remaining barrier warp).flatMap fun next => next.1.leave next.2).length = first warp + 288 ∧
      ∀ k < ((remaining barrier warp).flatMap fun next => next.1.leave next.2).length,
        code[leaves barrier warp + 4 + k]? = ((remaining barrier warp).flatMap fun next => next.1.leave next.2)[k]? := by decide +kernel
  intro barrier small warp small'
  have := get_placed (same barrier small warp small').2
  rwa [(same barrier small warp small').1] at this

theorem at_end : ∀ warp < 4, code[first warp + 288]? = some .endpgm := by decide +kernel
theorem ends_there : ∀ warp < 4, ∀ pc < 578, (first warp ≤ pc ∧ pc < first warp + 289) ∧ code[pc]? = some .endpgm → pc = first warp + 288 := by decide +kernel

def isSmov : Instr → Bool
  | .smov _ _ => true
  | _ => false

def isOr : Instr → Bool
  | .atomic .or _ _ _ _ => true
  | _ => false

/-- The literal that the instruction at `pc` moves. -/
def moved (pc : Nat) : Option Word := (code[pc]?.bind literal).map Prod.snd

theorem arrival_unique : ∀ barrier < 2, ∀ warp < 4, ∀ pc < 578, moved pc = some (BitVec.ofNat 32 (16 * barrier + 4 * warp)) ∧
    code[pc + 4]?.map isSmov = some true → pc = arrives barrier warp := by decide +kernel

/-- The code for the end of a warp with its word at `place` begins at `pc`. -/
def Leaving (pc place : Nat) : Prop := (moved pc = some 1 ∧ moved (pc + 1) = some (BitVec.ofNat 32 place)) ∧ code[pc + 2]?.map isOr = some true

instance (pc place : Nat) : Decidable (Leaving pc place) := by unfold Leaving; infer_instance

theorem leave_unique : ∀ barrier < 2, ∀ warp < 4, ∀ pc < 578, Leaving pc (16 * barrier + 4 * warp) → pc = leaves barrier warp := by decide +kernel

/-- An arrival stands nowhere else. -/
theorem only_arrival {c : WarpRegs} {barrier warp pc stop : Nat} (small : barrier < 2) (small' : warp < 4) (at_ : c.At (16 * barrier))
    (placed : PlacedAt (listed code) pc (c.arrive 4 warp) stop) : pc = arrives barrier warp := by
  obtain ⟨words, low, flag, base, space⟩ := c
  obtain ⟨-, rfl, rfl⟩ := at_
  have start := placed_get placed 0 _ rfl
  have move := placed_get placed 4 (.smov low (.lit 0)) rfl
  rw [Nat.add_zero] at start
  refine arrival_unique barrier small warp small' pc ?_ ⟨by rw [moved, start]; rfl, by rw [move]; rfl⟩
  by_contra out
  rw [List.getElem?_eq_none (by rw [size]; omega)] at start
  cases start

/-- The code for the end stands nowhere else. -/
theorem only_leave {c : WarpRegs} {barrier warp pc stop : Nat} (small : barrier < 2) (small' : warp < 4) (at_ : c.At (16 * barrier))
    (placed : PlacedAt (listed code) pc (c.leave warp) stop) : pc = leaves barrier warp := by
  obtain ⟨words, low, flag, base, space⟩ := c
  obtain ⟨-, rfl, rfl⟩ := at_
  have start := placed_get placed 0 _ rfl
  have next := placed_get placed 1 _ rfl
  have act := placed_get placed 2 _ rfl
  rw [Nat.add_zero] at start
  refine leave_unique barrier small warp small' pc ?_ ⟨⟨by rw [moved, start]; rfl, by rw [moved, next]; rfl⟩, by rw [act]; rfl⟩
  by_contra out
  rw [List.getElem?_eq_none (by rw [size]; omega)] at start
  cases start

/-! ### Every run -/

section Run

variable {run : Nat → Machine Unit 2}

theorem launch_fits (i : Fin 2) : Fits code held 0 (launch.wave () i) where
  one := (by decide : ∀ other : Fin 64, regs.exec[other] = decide (other = 0))
  fixed := fun entry member => by cases List.mem_singleton.mp member; rfl
  aimed := by
    have none : ∀ i : Fin 2, aimed code (289 * i) = none := by decide +kernel
    change Has _ _ (aimed code (289 * i)).toList
    rw [none]
    nofun
  status := .inl rfl
  pending := .inl rfl

/-- A run from the start. -/
structure Goes (run : Nat → Machine Unit 2) : Prop where
  start : run 0 = launch
  steps : Machine.Trace (listed code) run

theorem Goes.fits (G : Goes run) (n : Nat) (i : Fin 2) : Fits code held 0 ((run n).wave () i) :=
  fits_all checked G.steps (by rw [G.start]; exact launch_fits i) n

theorem site_val {warp : Nat} (small : warp < 4) : (site warp).val = warp / 2 := Nat.mod_eq_of_lt (by omega)

theorem Goes.pc (G : Goes run) (n : Nat) {warp : Nat} (small : warp < 4) :
    first warp ≤ ((run n).wave () (site warp)).pc ∧ ((run n).wave () (site warp)).pc < first warp + 289 :=
  stays_in checked G.steps (fun n => G.fits n _) (closed_part warp small).all (Nat.zero_le n) (by
    rw [G.start]
    change _ ≤ 289 * (site warp).val ∧ 289 * (site warp).val < _
    rw [site_val small, first]
    omega)

/-- A wave that has come to a place behind the beginning of its code rests there first. -/
theorem Goes.visit (G : Goes run) {low high warp : Nat} (small : warp < 4) (entered : Entered code low high) (after : low = first warp ∨ first warp < low) (n : Nat)
    (inside : low ≤ ((run n).wave () (site warp)).pc) (inside' : ((run n).wave () (site warp)).pc < high) :
    ∃ from' ≤ n, Rests () (site warp) low (run from') ∧ ∀ m, from' ≤ m → m ≤ n → low ≤ ((run m).wave () (site warp)).pc ∧ ((run m).wave () (site warp)).pc < high :=
  Plain.visit checked G.steps (fun n => G.fits n _) entered (fun there _ => by
    rw [G.start] at there ⊢
    change low ≤ 289 * (site warp).val at there
    rw [site_val small] at there
    have : low = first warp := by unfold first at after ⊢; omega
    exact ⟨rfl, by change 289 * (site warp).val = low; rw [site_val small, this, first], rfl⟩) n inside inside'

theorem Goes.ready (G : Goes run) (n base : Nat) (i : Fin 2) : (someRegs base).toWordRegs.Ready ((run n).wave () i).regs 0 :=
  ⟨(G.fits n i).one, (G.fits n i).fixed (3, 0) (List.mem_singleton.mpr rfl)⟩

theorem arrives_bounds {barrier warp : Nat} (small : barrier < 2) : arrives barrier warp = first warp ∨ first warp < arrives barrier warp := by
  unfold arrives first; omega

/-- Before the wave leaves a piece of code it is in it. -/
theorem Goes.in_code (G : Goes run) {low size barrier warp n : Nat} {piece : WarpRegs → List Instr} (small : warp < 4)
    (entered : Entered code low (low + size)) (after : low = first warp ∨ first warp < low)
    (placed : PlacedAt (listed code) low (piece (someRegs (16 * barrier))) (low + size)) (inside : low ≤ ((run n).wave () (site warp)).pc)
    (inside' : ((run n).wave () (site warp)).pc < low + size) : ∃ from', InCode (listed code) run () (site warp) (16 * barrier) piece from' n := by
  obtain ⟨from', before, rests, all⟩ := G.visit small entered after n inside inside'
  refine ⟨from', _, _, _, 0, someRegs_at _, placed, rests, G.ready .., before, fun b low' high' there => ?_⟩
  have := (all b low'.le high').2
  have := there.pc
  omega

/-- What a step does to LDS. -/
theorem Goes.change (G : Goes run) (n : Nat) : (run (n + 1)).lds () = (run n).lds () ∨ ∃ warp < 4, ∃ barrier < 2, ∃ pc,
    ((run n).wave () (site warp)).pc = pc + 1 ∧ ((run (n + 1)).wave () (site warp)).pc = pc + 1 ∧
    (arrives barrier warp ≤ pc ∧ pc + 1 < arrives barrier warp + 48 ∨ leaves barrier warp < pc ∧ pc + 1 < leaves barrier warp + 4) ∧
    (run (n + 1)).wave () (site warp) ≠ (run n).wave () (site warp) ∧
    ∀ byte, byte < 16 * barrier + 4 * warp ∨ 16 * barrier + 4 * warp + 4 ≤ byte → (run (n + 1)).lds () byte = (run n).lds () byte := by
  rcases lds_turn checked G.steps (G.fits n) with same | ⟨i, pc, op, dst, addr, data, hit⟩
  · exact .inl same
  have small : 2 * i.val < 4 := by omega
  have mine {warp : Nat} (inside : warp < 4) (half : warp / 2 = i.val) : site warp = i := Fin.ext ((site_val inside).trans half)
  have range := G.pc n small
  rw [mine small (by omega), hit.here, first, show 2 * i.val / 2 = i.val by omega] at range
  have at_ : 289 * i.val ≤ pc := by
    by_contra low
    have equal : pc + 1 = 289 * i.val := by omega
    have none : ∀ wave < 2, isAtom code (289 * wave - 1) = false := by decide +kernel
    have := none i.val i.isLt
    rw [← equal, Nat.add_sub_cancel, isAtom, hit.fetch] at this
    cases this
  have change := changes i.val i.isLt pc (by omega) at_ (by omega)
  rw [Changes, hit.fetch] at change
  rcases change with ⟨rfl, rfl⟩ | ⟨barrier, small', warp, inside, half, address, there⟩
  · left
    have zero : (((run n).wave () i).regs.vgpr 3)[(0 : Fin 64)] = 0 := (G.fits n i).fixed (3, 0) (List.mem_singleton.mpr rfl)
    have step := hit.step.written
    rw [zero] at step
    refine step.trans ((congrArg _ (?_ : _ = _)).trans (write_back _ _))
    exact BitVec.add_zero _
  · refine .inr ⟨warp, inside, barrier, small', pc, ?_, ?_, there, ?_, fun byte outside => ?_⟩
    · rw [mine inside half]; exact hit.here
    · rw [mine inside half]; exact hit.here'
    · rw [mine inside half]
      intro same
      have := hit.idle
      rw [same] at this
      exact hit.pending this
    · refine hit.step.place.2 byte ?_
      rw [hit.has _ address, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact outside

theorem Goes.words (G : Goes run) {barrier : Nat} (small : barrier < 2) : BarrierWords (listed code) run () (16 * barrier) 4 site where
  steps := G.steps
  positive := listed_positive
  some := by decide
  bound := by omega
  start := fun warp _ => by unfold barWord; rw [G.start]; simp [launch, Memory.read]
  own := fun n => by
    rcases G.change n with same | ⟨warp, inside, barrier', small', pc, here, -, there, moved, others⟩
    · exact .inl fun _ _ byte _ _ => by rw [same]
    by_cases equal : barrier' = barrier
    · subst equal
      refine .inr ⟨warp, inside, ?_, fun other _ apart byte low high => others byte (by omega), moved⟩
      rcases there with ⟨low, high⟩ | ⟨low, high⟩
      · obtain ⟨from', visit⟩ := G.in_code (piece := (·.arrive 4 warp)) inside (entered_arrival barrier' small warp inside) (arrives_bounds small) (placed_arrival barrier' small warp inside) (n := n)
          (by rw [here]; omega) (by rw [here]; exact high)
        exact ⟨from', .inl visit⟩
      · obtain ⟨from', visit⟩ := G.in_code (piece := (·.leave warp)) inside (entered_leave barrier' small warp inside) (.inr (by unfold leaves first; omega))
          (placed_leave barrier' small warp inside) (n := n) (by rw [here]; omega) (by rw [here]; exact high)
        exact ⟨from', .inr visit⟩
    · exact .inl fun other _ byte low high => others byte (by omega)

/-- A word that changes, changes behind the beginning of the piece of code. -/
theorem Goes.changed (G : Goes run) {barrier warp n : Nat} (small : barrier < 2) (inside : warp < 4)
    (changed : barWord run () (16 * barrier) (n + 1) warp ≠ barWord run () (16 * barrier) n warp) : ∃ pc, ((run n).wave () (site warp)).pc = pc + 1 ∧
      ((run (n + 1)).wave () (site warp)).pc = pc + 1 ∧
      (arrives barrier warp ≤ pc ∧ pc + 1 < arrives barrier warp + 48 ∨ leaves barrier warp < pc ∧ pc + 1 < leaves barrier warp + 4) := by
  rcases G.change n with same | ⟨warp', inside', barrier', small', pc, here, here', there, -, others⟩
  · exact (changed (by unfold barWord; rw [same])).elim
  by_cases equal : barrier' = barrier ∧ warp' = warp
  · obtain ⟨rfl, rfl⟩ := equal
    exact ⟨pc, here, here', there⟩
  · refine (changed (SameWord.word fun byte low high => others byte ?_)).elim
    omega

theorem Goes.odd (G : Goes run) {barrier warp : Nat} (small : barrier < 2) (inside : warp < 4) (n : Nat)
    (odd : barWord run () (16 * barrier) n warp % 2 = 1) : leaves barrier warp + 1 ≤ ((run n).wave () (site warp)).pc := by
  have W := G.words small
  induction n with
  | zero => rw [W.start warp inside] at odd; cases odd
  | succ n before =>
    have onward (there : leaves barrier warp + 1 ≤ ((run n).wave () (site warp)).pc) : leaves barrier warp + 1 ≤ ((run (n + 1)).wave () (site warp)).pc :=
      (stays_in checked G.steps (fun n => G.fits n _) (closed_leave barrier small warp inside).2.all (Nat.le_succ n) ⟨there, (G.pc n inside).2⟩).1
    rcases W.change n with all | ⟨other, inside', moved, others, from', visit⟩
    · rw [all warp inside] at odd; exact onward (before odd)
    by_cases equal : warp = other
    swap
    · rw [others warp inside equal] at odd; exact onward (before odd)
    subst equal
    obtain ⟨pc, here, here', there⟩ := G.changed small inside moved
    rcases visit with ⟨-, -, word⟩ | ⟨visit, -, -⟩
    · exact onward (before (by omega))
    · obtain ⟨c, start, stop, lane, at_, placed, rests, -, after, -⟩ := visit
      have := only_leave small inside at_ placed
      have later := (stays_in checked G.steps (fun n => G.fits n _) (closed_leave barrier small warp inside).1.all after
            ⟨by rw [rests.pc, this], by rw [rests.pc, this]; unfold leaves first; omega⟩).1
      rw [here] at later
      rw [here']
      unfold arrives at there
      unfold leaves at there later ⊢
      omega

theorem Goes.numbered (G : Goes run) {barrier : Nat} (small : barrier < 2) : NumberedRun (listed code) run () (16 * barrier) 4 site where
  toBarrierWords := G.words small
  last := fun n warp inside visit => by
    by_contra odd
    have behind := G.odd small inside n (by omega)
    rcases visit with ⟨c, pc, _, _, at_, placed, rests, -⟩ | ⟨c, pc, _, _, at_, placed, rests, -⟩
    · rw [rests.pc, only_arrival small inside at_ placed] at behind
      unfold leaves arrives at behind
      omega
    · rw [rests.pc, only_leave small inside at_ placed] at behind
      omega
  ends := fun n warp inside ended => by
    have stop : code[((run n).wave () (site warp)).pc]? = some .endpgm := by
      rcases (G.fits n (site warp)).status with running | ⟨-, -, stop⟩
      · rw [ended] at running; cases running
      · exact stop
    have range := G.pc n inside
    have here := ends_there warp inside _ (by unfold first at range; omega) ⟨range, stop⟩
    obtain ⟨from', before, rests, -⟩ := G.visit inside (entered_end barrier small warp inside) (.inr (by unfold leaves first; omega)) n
      (by rw [here]; unfold leaves first; omega) range.2
    exact ⟨_, _, _, _, 1, from', 0, _, someRegs_at _, placed_leave barrier small warp inside, placed_remaining barrier small warp inside,
      by rw [listed, at_end warp inside]; rfl, before, rests, G.ready ..⟩

/-! ### Fair runs end -/

/-- Each warp arrives at each barrier at most once. -/
theorem Goes.once (G : Goes run) {barrier warp : Nat} (small : barrier < 2) (inside : warp < 4) (n : Nat) :
    (((run n).wave () (site warp)).pc ≤ arrives barrier warp → barLevel run () (16 * barrier) n warp = 0) ∧ barLevel run () (16 * barrier) n warp ≤ 1 := by
  have R := G.numbered small
  induction n using Nat.strong_induction_on with
  | _ n before =>
    cases n with
    | zero => exact ⟨fun _ => rfl, Nat.zero_le _⟩
    | succ n =>
      have onward (there : arrives barrier warp < ((run n).wave () (site warp)).pc) : arrives barrier warp < ((run (n + 1)).wave () (site warp)).pc :=
        (stays_in checked G.steps (fun n => G.fits n _) (closed_arrival barrier small warp inside).all (Nat.le_succ n) ⟨there, (G.pc n inside).2⟩).1
      have old := before n (by omega)
      have same (level : barLevel run () (16 * barrier) (n + 1) warp = barLevel run () (16 * barrier) n warp) :
          (((run (n + 1)).wave () (site warp)).pc ≤ arrives barrier warp → barLevel run () (16 * barrier) (n + 1) warp = 0) ∧
            barLevel run () (16 * barrier) (n + 1) warp ≤ 1 := by
        rw [level]
        exact ⟨fun low => old.1 (by by_contra high; have := onward (by omega); omega), old.2⟩
      by_cases moved : barWord run () (16 * barrier) (n + 1) warp = barWord run () (16 * barrier) n warp
      · exact same (barLevel_same moved)
      rcases R.change n with all | ⟨other, inside', even, others, from', visit⟩
      · exact (moved (all warp inside)).elim
      by_cases equal : warp = other
      swap
      · exact (moved (others warp inside equal)).elim
      subst equal
      rcases visit with ⟨visit, -⟩ | ⟨-, word⟩
      swap
      · exact same (by rw [barLevel, ite_eq_right (by rw [word]; omega), Nat.add_zero])
      obtain ⟨c, pc, stop, lane, at_, placed, rests, ready, after, lives⟩ := visit
      have here := only_arrival small inside at_ placed
      have bound : AtMostOne run () (16 * barrier) warp from' (n + 1) := (R.arrival_bound inside at_ placed rests ready).inside (fun _ there => ⟨there.1, there.2.1, there.2.2.1⟩) (Nat.le_succ_of_le after)
        fun q _ high b low high' => lives b low (by omega)
      have begin' := (before from' (by omega)).1 (by rw [rests.pc, here])
      refine ⟨fun low => ?_, by have := bound.2.2; omega⟩
      obtain ⟨place, -, here', there⟩ := G.changed small inside moved
      rw [here'] at low
      unfold leaves arrives at there
      unfold arrives at low
      omega

theorem moved_on {rounds : Nat → WarpRound} {barrier warp t : Nat} (B : BarrierRun (listed code) run () (16 * barrier) 4 site rounds)
    (arrives : ArrivesIn 4 rounds warp t) (n : Nat) (after : t + 1 ≤ n) : (rounds t).number < (rounds n).number ∨ warp ∈ (rounds n).arrived ∧ (rounds t).number = (rounds n).number := by
  induction n, after using Nat.le_induction with
  | base =>
    rcases arrives with next | ⟨member, same⟩
    · rw [next, WarpRound.arrive]
      rcases settle_cases (warps := 4) { rounds t with arrived := (rounds t).arrived ++ [warp] } with same | ⟨-, same⟩ <;> rw [same]
      · exact .inr ⟨List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
      · exact .inl (Nat.lt_succ_self _)
    · rw [same]; exact .inr ⟨member, rfl⟩
  | succ n _ step =>
    have grows : rounds (n + 1) = rounds n ∨ (rounds n).number < (rounds (n + 1)).number ∨
        (rounds (n + 1)).number = (rounds n).number ∧ ∀ other ∈ (rounds n).arrived, other ∈ (rounds (n + 1)).arrived := by
      rcases B.moves n with same | ⟨other, -, -, _, ⟨-, next⟩ | ⟨-, next⟩⟩
      · exact .inl same
      · rw [next, WarpRound.arrive]
        rcases settle_cases (warps := 4) { rounds n with arrived := (rounds n).arrived ++ [other] } with same | ⟨-, same⟩ <;> rw [same]
        · exact .inr (.inr ⟨rfl, fun _ member => List.mem_append_left _ member⟩)
        · exact .inr (.inl (Nat.lt_succ_self _))
      · rw [next, WarpRound.exit]
        rcases settle_cases (warps := 4) { rounds n with ended := (rounds n).ended ++ [other] } with same | ⟨-, same⟩ <;> rw [same]
        · exact .inr (.inr ⟨rfl, fun _ member => member⟩)
        · exact .inr (.inl (Nat.lt_succ_self _))
    rcases grows with same | more | ⟨same, keeps⟩
    · rw [same]; exact step
    · left; rcases step with step | step <;> omega
    · rw [same]; exact step.imp_right fun there => ⟨keeps _ there.1, there.2⟩

/-- In a fair run both waves get past `barrier.sync` once both have come to it. -/
theorem Goes.passes (G : Goes run) (fair : Machine.Fair (listed code) run) {barrier : Nat} (small : barrier < 2)
    (come : ∀ wave < 2, ∃ k, Rests () (site (2 * wave)) (arrives barrier (2 * wave)) (run k)) :
    ∀ wave < 2, ∃ k, Rests () (site (2 * wave)) (waitsAt barrier (2 * wave) + 40) (run k) := by
  have R := G.numbered small
  obtain ⟨rounds, start, stands⟩ := R.stands
  have B := R.barrier start stands
  have arrival {warp : Nat} (inside : warp < 4) : (∃ k, Rests () (site warp) (arrives barrier warp) (run k)) →
      (∃ k, Rests () (site warp) (arrives barrier warp + 48) (run k)) ∧ ∃ t, ArrivesIn 4 rounds warp t := fun ⟨k, rests⟩ => by
    obtain ⟨n, there, -, t, -, -, arrives⟩ := (B.arrival warp inside _ k _ _ 0 (someRegs_at _) (placed_arrival barrier small warp inside) rests (G.ready ..)).2 fair
    exact ⟨⟨n, there⟩, t, arrives⟩
  -- The second warp of a wave is at its arrival once the first has arrived.
  have second : ∀ wave < 2, ∃ k, Rests () (site (2 * wave + 1)) (arrives barrier (2 * wave + 1)) (run k) := fun wave inside => by
    obtain ⟨⟨k, rests⟩, -⟩ := arrival (by omega) (come wave inside)
    have same : site (2 * wave) = site (2 * wave + 1) := Fin.ext (by rw [site_val (by omega), site_val (by omega)]; omega)
    exact ⟨k, by rwa [same, show arrives barrier (2 * wave) + 48 = arrives barrier (2 * wave + 1) by unfold arrives; omega] at rests⟩
  have arrived : ∀ warp < 4, ∃ t, ArrivesIn 4 rounds warp t := fun warp inside => by
    rcases Nat.mod_two_eq_zero_or_one warp with even | odd
    · have := (arrival (by omega) (come (warp / 2) (by omega))).2
      rwa [show 2 * (warp / 2) = warp by omega] at this
    · have := (arrival (by omega) (second (warp / 2) (by omega))).2
      rwa [show 2 * (warp / 2) + 1 = warp by omega] at this
  choose! time comes using arrived
  have over : ∃ later, 1 ≤ (rounds later).number := by
    let last := max (max (time 0) (time 1)) (max (time 2) (time 3)) + 1
    refine ⟨last, ?_⟩
    by_contra none
    have inside : ∀ warp < 4, warp ∈ (rounds last).arrived := fun warp small => by
      have before : time warp + 1 ≤ last := by
        match warp with
        | 0 | 1 | 2 | 3 => omega
      exact ((moved_on B (comes warp small) last before).resolve_left (by omega)).1
    exact (stands last).1.opened ⟨List.ne_nil_of_mem (inside 0 (by decide)), fun warp small => .inr (inside warp small)⟩
  obtain ⟨later, one⟩ := over
  intro wave inside
  obtain ⟨k, rests⟩ := second wave inside
  have inside' : 2 * wave + 1 < 4 := by omega
  have placed := placed_arrival barrier small (2 * wave + 1) inside'
  rw [show arrives barrier (2 * wave + 1) + 48 = waitsAt barrier (2 * wave + 1) by unfold arrives waitsAt; omega] at placed
  have waits' := placed_waits barrier small (2 * wave + 1) inside'
  have ready := G.ready k (16 * barrier) (site (2 * wave + 1))
  obtain ⟨n, there, -⟩ := (B.sync _ inside' _ k _ _ _ 0 (someRegs_at _) placed waits' rests ready).2 fair fun t after lives arrives => by
    by_cases zero : (rounds t).number = 0
    · exact ⟨later, by omega⟩
    refine ⟨t + 1, (moved_on B arrives (t + 1) le_rfl).resolve_right fun ⟨member, same⟩ => ?_⟩
    have bound := (R.sync_bound inside' (someRegs_at _) placed waits' rests ready).inside (fun _ there => there) (Nat.le_succ_of_le after)
      fun q _ high b low high' => lives b low (by omega)
    have level := ((stands (t + 1)).1.live _ inside' ((stands (t + 1)).1.alive inside' bound.1)).2
    rw [ite_eq_left member] at level
    have := (G.once small inside' (t + 1)).2
    omega
  have same : site (2 * wave + 1) = site (2 * wave) := Fin.ext (by rw [site_val (by omega), site_val (by omega)]; omega)
  exact ⟨n, by rwa [same, show waitsAt barrier (2 * wave + 1) = waitsAt barrier (2 * wave) by unfold waitsAt; omega] at there⟩

theorem Goes.reaches (G : Goes run) (fair : Machine.Fair (listed code) run) :
    (∀ barrier < 2, ∀ wave < 2, ∃ k, Rests () (site (2 * wave)) (arrives barrier (2 * wave)) (run k)) ∧ ∀ i, ∃ n, ((run n).wave () i).status = .done := by
  have zero : ∀ wave < 2, ∃ k, Rests () (site (2 * wave)) (arrives 0 (2 * wave)) (run k) := fun wave inside => ⟨0, by
    rw [G.start]
    exact ⟨rfl, by change 289 * (site (2 * wave)).val = _; rw [site_val (by omega)]; unfold arrives; omega, rfl⟩⟩
  have moved {wave pc pc' : Nat} (same : pc = pc') (there : ∃ k, Rests () (site (2 * wave)) pc (run k)) : ∃ k, Rests () (site (2 * wave)) pc' (run k) := same ▸ there
  have one : ∀ wave < 2, ∃ k, Rests () (site (2 * wave)) (arrives 1 (2 * wave)) (run k) := fun wave inside =>
    moved (by unfold waitsAt arrives; omega) (G.passes fair (by decide) zero wave inside)
  have two := G.passes fair (by decide : 1 < 2) one
  have leave : ∀ barrier < 2, ∀ warp < 4, (∃ k, Rests () (site (2 * (warp / 2))) (leaves barrier warp) (run k)) →
      ∃ k, Rests () (site (2 * (warp / 2))) (leaves barrier warp + 4) (run k) := by
    rintro barrier small warp inside ⟨k, rests⟩
    have same : site (2 * (warp / 2)) = site warp := Fin.ext (by rw [site_val (by omega), site_val inside]; omega)
    rw [same] at rests ⊢
    obtain ⟨rounds, B⟩ := numbered_run_expected _ _ _ _ _ _ (G.numbered small)
    obtain ⟨n, there, -⟩ := (B.exit warp inside _ k _ _ 0 (someRegs_at _) (placed_leave barrier small warp inside) rests (G.ready ..)).2 fair
    exact ⟨n, there⟩
  refine ⟨fun barrier small => ?_, fun i => ?_⟩
  · match barrier with
    | 0 => exact zero
    | 1 => exact one
  · have ends : ∀ wave < 2, ∃ k, Rests () (site (2 * wave)) (289 * wave + 288) (run k) := fun wave inside => by
      match wave with
      | 0 => exact leave 1 (by decide) 1 (by decide) (leave 1 (by decide) 0 (by decide) (leave 0 (by decide) 1 (by decide) (leave 0 (by decide) 0 (by decide) (two 0 (by decide)))))
      | 1 => exact leave 1 (by decide) 3 (by decide) (leave 1 (by decide) 2 (by decide) (leave 0 (by decide) 3 (by decide) (leave 0 (by decide) 2 (by decide) (two 1 (by decide)))))
    obtain ⟨k, rests⟩ := ends i.val i.isLt
    rw [show site (2 * i.val) = i from Fin.ext ((site_val (by omega)).trans (by omega))] at rests
    have stop := at_end (2 * i.val) (by omega)
    rw [first, show 2 * i.val / 2 = i.val by omega] at stop
    exact comes_to_end checked G.steps (fun n => G.fits n i) fair stop rests

end Run

end BarEnds

open BarEnds in
theorem numbered_run_ends_expected : NumberedRunEndsExpected := by
  refine ⟨_, launch, ⟨fun _ _ => nofun, fun _ _ => rfl, fun _ _ _ _ => nofun⟩, Machine.fair_run_expected Unit 2 (Plain.listed code) launch, fun run start steps => ?_⟩
  have G : BarEnds.Goes run := ⟨start, steps⟩
  refine ⟨site, by decide, fun barrier small => G.numbered small, fun fair => ⟨fun barrier small wave inside => ?_, Plain.ended_for_good steps G.fits (G.reaches fair).2⟩⟩
  obtain ⟨k, rests⟩ := (G.reaches fair).1 barrier small wave inside
  have one := placed_arrival barrier small (2 * wave) (by omega)
  have two := placed_arrival barrier small (2 * wave + 1) (by omega)
  rw [show arrives barrier (2 * wave) + 48 = arrives barrier (2 * wave + 1) by unfold arrives; omega] at one
  rw [show arrives barrier (2 * wave + 1) + 48 = waitsAt barrier (2 * wave + 1) by unfold arrives waitsAt; omega] at two
  exact ⟨_, k, _, _, _, _, 0, someRegs_at _, one, two, placed_waits barrier small (2 * wave + 1) (by omega), rests, G.ready ..⟩

end AMDGPU.Lowering.Rows
