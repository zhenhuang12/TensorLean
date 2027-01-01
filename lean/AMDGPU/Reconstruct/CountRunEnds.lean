import AMDGPU.Lowering.Instr.CountRun
import AMDGPU.Reconstruct.CountRunEndsSpec
import AMDGPU.Reconstruct.HandOff
import AMDGPU.Reconstruct.PlainCode
import AMDGPU.Reconstruct.Sharing

/-! Runs of a barrier with a thread count that end and meet the premises of `CountRowExpected`. What the waves do follows from checks of the list of
instructions (`PlainCode`). -/

namespace AMDGPU.Lowering.Rows

namespace CountEnds

open Plain

def words : CountRegs := { blank := 3, limit := 4, addr := 5, old := 2, expected := 10, s := 0, t := 1, base := 2 }

def code : List Instr := words.code true 1 ++ [.cbranch .scc1 (-6), .endpgm]

abbrev held : List (Nat × Word) := [(3, 0), (4, 3), (5, 0)]

/-- Lane 0 is active. A round has 2 arrivals, and the word counts modulo 4. -/
def regs : Regs where
  sgpr index := if index = execReg then 1 else if index = 10 then 2 else 0
  vgpr index := if index = 4 then Vector.replicate 64 3 else Vector.replicate 64 0
  scc := false

def launch : Machine Unit 2 where
  global _ := 0
  lds _ _ := 0
  wave _ _ := { regs, pc := 0 }

theorem size : code.length = 16 := by decide +kernel

theorem checked (pc : Nat) : plain code held pc = true := by
  rcases Nat.lt_or_ge pc 16 with small | large
  · exact (by decide +kernel : ∀ pc < 16, plain code held pc = true) pc small
  · rw [plain, List.getElem?_eq_none (by rw [size]; exact large)]

theorem apart : words.Apart := by constructor <;> decide

theorem placed : words.Placed (listed code) true 1 0 15 := by
  have first := get_placed (code := code) (part := arriveCode (some words.old) words.limit words.addr ++ words.origin 1) (pc := 0) (by decide +kernel)
  have second := get_placed (code := code) (part := words.turn) (pc := 9) (by decide +kernel)
  exact ⟨9, 14, -6, 1, first, second, by rw [listed, show code[14]? = some (.cbranch .scc1 (-6)) by decide +kernel]; rfl, by decide, rfl⟩

theorem placed_arrival : words.Placed (listed code) false 1 0 3 :=
  get_placed (code := code) (part := arriveCode (some words.old) words.limit words.addr) (pc := 0) (by decide +kernel)

/-- The atomic instructions are the arrival and the one that reads the word. -/
theorem atoms {pc : Nat} {op dst addr data} (fetch : code[pc]? = some (.atomic op dst (.lds addr 0) data 0)) :
    pc = 1 ∧ op = .inc ∧ dst = some 2 ∧ addr = 5 ∧ data = 4 ∨ pc = 9 ∧ op = .add ∧ dst = some 2 ∧ addr = 5 ∧ data = 3 := by
  have small : pc < 16 := by
    rw [← size]
    exact (List.getElem?_eq_some_iff.mp fetch).1
  have all : ∀ pc < 16, pc = 1 ∨ pc = 9 ∨ isAtom code pc = false := by decide +kernel
  rcases all pc small with rfl | rfl | none
  · cases (show code[1]? = some (.atomic .inc (some 2) (.lds 5 0) 4 0) by decide +kernel).symm.trans fetch
    exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases (show code[9]? = some (.atomic .add (some 2) (.lds 5 0) 3 0) by decide +kernel).symm.trans fetch
    exact .inr ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [isAtom, fetch] at none
    cases none

/-- The operation of an atomic instruction with a result knows which one it is. -/
theorem action_of {op : AtomicOp} {dst : Nat} {address : Address} {data : Nat} {r : Regs} {next : Nat} {queue : Queue} {pending : Pending}
    (effect : (Instr.atomic op (some dst) address data 0).effect r next = .memory queue pending) :
    ∃ atomic : Atomic, pending = .lanewise atomic ∧ ∃ data compare, atomic.action = .word op data compare := by
  simp only [Instr.effect] at effect
  split at effect
  · cases effect
  · rw [Location.issue] at effect
    split at effect
    · cases effect
      exact ⟨_, rfl, _, _, rfl⟩
    · cases effect

section Run

variable {run : Nat → Machine Unit 2}

theorem launch_fits (i : Fin 2) : Fits code held 0 (launch.wave () i) where
  one := (by decide : ∀ other : Fin 64, regs.exec[other] = decide (other = 0))
  fixed := by
    have values : ∀ entry ∈ held, (regs.vgpr entry.1)[(0 : Fin 64)] = entry.2 := by decide
    exact values
  aimed := nofun
  status := .inl rfl
  pending := .inl rfl

/-- A run from the start. -/
structure Goes (run : Nat → Machine Unit 2) : Prop where
  start : run 0 = launch
  steps : Machine.Trace (listed code) run

theorem Goes.fits (G : Goes run) (n : Nat) (i : Fin 2) : Fits code held 0 ((run n).wave () i) :=
  fits_all checked G.steps (by rw [G.start]; exact launch_fits i) n

/-- The operation that is outstanding. -/
theorem outstanding {w : Wave} {pc : Nat} (fits : Fits code held 0 w) (pends : Pends code held 0 w pc) : ∃ pending, w.outstanding = [pending] ∧
    (pc = 1 ∧ IsArrival 0 4 pending ∨ pc = 9 ∧ ¬IsArrival 0 4 pending ∧ ∀ byte, Pipeline.Leaves Unit 2 pending .lds byte) := by
  obtain ⟨op, dst, addr, data, pending, queue, fetch, -, all, effect, -, -⟩ := pends
  have value : ∀ entry ∈ held, (w.regs.vgpr entry.1)[(0 : Fin 64)] = entry.2 := fits.fixed
  refine ⟨pending, all, ?_⟩
  rcases atoms fetch with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨location, queue', located, space, queued, -⟩ := word_place .lds w.regs 5
    have lgkm : queue = .lgkm := by
      have first := effect 0
      simp only [Instr.effect] at first
      change Location.issue _ _ = _ at first
      cases first
      rfl
    exact .inl ⟨rfl, w.regs, 2, 4, 5, 0, 0, fits.one, value (4, 3) (by simp), by rw [value (5, 0) (by simp)]; rfl, lgkm ▸ effect 0⟩
  · refine .inr ⟨rfl, ?_, ?_⟩
    · rintro ⟨r, old, limit, addr, next, lane, -, -, -, same⟩
      obtain ⟨atomic, rfl, _, _, add⟩ := action_of (effect 0)
      obtain ⟨atomic', equal, _, _, inc⟩ := action_of same
      cases equal
      cases add.symm.trans inc
    · obtain ⟨location, queue', located, space, queued, -⟩ := word_place .lds w.regs 5
      obtain ⟨op', effect', leaves, -⟩ := Pipeline.add_zero_expected Unit 2 w.regs (.lds 5 0) location queue' 2 3 0 located queued fun lane active => by
        rw [fits.one lane, decide_eq_true_eq] at active
        subst active
        exact value (3, 0) (by simp)
      cases effect'.symm.trans (effect 0)
      exact leaves .lds

theorem Goes.counts (G : Goes run) : CountRun (listed code) run () 0 (2 ^ 1 * 2) where
  steps := G.steps
  start := by
    rw [G.start]
    exact ⟨by simp [launch, Memory.read], fun _ => rfl⟩
  own := fun n i op member => by
    rcases (G.fits n i).pending with idle | ⟨-, pc, -, pends⟩
    · rw [idle] at member; cases member
    obtain ⟨pending, all, there⟩ := outstanding (G.fits n i) pends
    rw [all] at member
    cases List.mem_singleton.mp member
    exact there.imp And.right fun there byte _ _ => there.2.2 byte

/-- A wave arrives once, when the operation of its second instruction completes. -/
theorem Goes.once (G : Goes run) (n : Nat) (i : Fin 2) : arrivedBy run () 0 4 n i + underWay 0 4 ((run n).wave () i) =
    if ((run n).wave () i).pc ≤ 1 then 0 else 1 := by
  have none {w : Wave} (idle : w.outstanding = []) : underWay 0 4 w = 0 := by rw [underWay, idle]; rfl
  have rises : ∀ pc, 2 ≤ pc ∧ pc < 16 → ∀ next ∈ leads code pc, 2 ≤ next ∧ next < 16 := fun pc inside =>
    (by decide +kernel : ∀ pc < 16, 2 ≤ pc → ∀ next ∈ leads code pc, 2 ≤ next ∧ next < 16) pc inside.2 inside.1
  have early : ∀ pc, pc ≤ 1 → ∀ next ∈ leads code pc, next = pc + 1 := fun pc low =>
    (by decide +kernel : ∀ pc < 2, ∀ next ∈ leads code pc, next = pc + 1) pc (by omega)
  induction n with
  | zero => rw [G.start]; exact none (w := launch.wave () i) rfl
  | succ n before =>
    rw [arrivedBy]
    have fits := G.fits (n + 1) i
    rcases (fits_turn checked G.steps (G.fits n i)).2 with same | ⟨-, -, -, idle, next, idle', issued⟩ | ⟨-, -, idle, after⟩ | hit
    · rw [same, Nat.sub_self, Nat.add_zero]; exact before
    · rw [none idle, Nat.add_zero] at before
      rw [none idle, Nat.zero_sub, Nat.add_zero, before]
      by_cases low : ((run n).wave () i).pc ≤ 1
      · have here := early _ low _ next
        rw [ite_eq_left low, here]
        by_cases zero : ((run n).wave () i).pc = 0
        · rw [ite_eq_left (by omega), none (idle' fun op dst addr data fetch => by have := atoms fetch; omega)]
        · rw [ite_eq_right (by omega)]
          rcases fits.pending with calm | ⟨-, pc, at_, pends⟩
          · -- The arrival has been issued in this step.
            exfalso
            refine issued .inc (some 2) 5 4 ?_ calm
            rw [show ((run n).wave () i).pc = 1 by omega]
            decide +kernel
          · obtain ⟨pending, all, ⟨-, arrival⟩ | ⟨nine, -⟩⟩ := outstanding fits pends
            · rw [underWay, all, List.filter_cons, ite_eq_left (by simpa using arrival)]
              rfl
            · omega
      · have inside : ((run n).wave () i).pc < 16 := by rw [← size]; exact leads_inside next
        have here := rises _ ⟨by omega, inside⟩ _ next
        rw [ite_eq_right low, ite_eq_right (by omega)]
        rcases fits.pending with calm | ⟨-, pc, at_, pends⟩
        · rw [none calm]
        · obtain ⟨pending, all, ⟨one, -⟩ | ⟨-, other, -⟩⟩ := outstanding fits pends
          · have : ∀ pc < 16, 2 ≤ pc → 2 ∉ leads code pc := by decide +kernel
            have two : ((run (n + 1)).wave () i).pc = 2 := by omega
            rw [two] at next
            exact (this _ inside (by omega) next).elim
          · rw [underWay, all, List.filter_cons, ite_eq_right (by simpa using other)]
            rfl
    · have same : ((run (n + 1)).wave () i).outstanding = ((run n).wave () i).outstanding := by rw [after]; rfl
      rw [underWay, underWay, same, Nat.sub_self, Nat.add_zero, show ((run (n + 1)).wave () i).pc = ((run n).wave () i).pc by rw [after]]
      exact before
    · rw [hit.here', ← hit.here, none hit.idle]
      omega

theorem Goes.total (G : Goes run) (n : Nat) : arrivedIn run () 0 4 n ≤ 2 ∧
    ((∀ i, 2 < ((run n).wave () i).pc ∨ ((run n).wave () i).pc = 2 ∧ ((run n).wave () i).outstanding = []) → arrivedIn run () 0 4 n = 2) := by
  have sum : arrivedIn run () 0 4 n = arrivedBy run () 0 4 n 0 + arrivedBy run () 0 4 n 1 := Fin.sum_univ_two _
  have most (i : Fin 2) : arrivedBy run () 0 4 n i ≤ 1 := by
    have := G.once n i
    split_ifs at this <;> omega
  refine ⟨by have := most 0; have := most 1; omega, fun past => ?_⟩
  have one (i : Fin 2) : arrivedBy run () 0 4 n i = 1 := by
    have once := G.once n i
    rw [ite_eq_right (by have := past i; omega)] at once
    have idle : underWay 0 4 ((run n).wave () i) = 0 := by
      rcases (G.fits n i).pending with calm | ⟨-, pc, at_, pends⟩
      · rw [underWay, calm]; rfl
      · obtain ⟨pending, all, ⟨one, -⟩ | ⟨-, other, -⟩⟩ := outstanding (G.fits n i) pends
        · rcases past i with late | ⟨-, calm⟩
          · omega
          · rw [underWay, calm]; rfl
        · rw [underWay, all, List.filter_cons, ite_eq_right (by simpa using other)]
          rfl
    omega
  rw [sum, one, one]

/-- In a fair run both waves get behind the row. -/
theorem Goes.behind (G : Goes run) (fair : Machine.Fair (listed code) run) (i : Fin 2) :
    ∃ n, Behind run (arrivedIn run () 0 (2 ^ 1 * 2)) () i words true 2 0 15 n := by
  -- The premises on the registers hold at the start.
  have row (i : Fin 2) (sync : Bool) (stop : Nat) (place : words.Placed (listed code) sync 1 0 stop) :=
    count_row_expected (Group := Unit) (waves := 2) (listed code) run () i words sync 1 2 0 0 0 stop 0 G.counts place apart (by decide) (by decide) (by decide)
      (by rw [G.start]; rfl) (by rw [G.start]; rfl) (by rw [G.start]; nofun) (by rw [G.start]; exact (launch_fits i).one) (by rw [G.start]; rfl)
      (by rw [G.start]; rfl) (by rw [G.start]; rfl) (by rw [G.start]; rfl)
  have arrive (i : Fin 2) : ∃ n, ((run n).wave () i).pc = 3 := by
    obtain ⟨n, there, -⟩ := (row i false 3 placed_arrival).2 fair nofun
    exact ⟨n, there.pc⟩
  have onward (i : Fin 2) {k n : Nat} (before : k ≤ n) (there : ((run k).wave () i).pc = 3) : 3 ≤ ((run n).wave () i).pc :=
    (stays_in checked G.steps (fun n => G.fits n i) (inside := fun pc => 3 ≤ pc) (fun pc low next member =>
      (by decide +kernel : ∀ pc < 16, 3 ≤ pc → ∀ next ∈ leads code pc, 3 ≤ next) pc (by rw [← size]; exact leads_inside member) low next member) before (by omega))
  refine (row i true 15 placed).2 fair fun _ t arrives _ => ?_
  obtain ⟨a, thereA⟩ := arrive 0
  obtain ⟨b, thereB⟩ := arrive 1
  have first : arrivedIn run () 0 (2 ^ 1 * 2) t / 2 = 0 := by
    have := arrives.counts
    have := (G.total (t + 1)).1
    change arrivedIn run () 0 4 t / 2 = 0
    change arrivedIn run () 0 4 (t + 1) = arrivedIn run () 0 4 t + 1 at *
    omega
  rw [first]
  refine ⟨max (t + 1) (max a b), by omega, ?_, fun k _ _ => ?_⟩
  · refine ((G.total _).2 fun i => .inl ?_).ge
    match i with
    | 0 => have := onward 0 (show a ≤ max (t + 1) (max a b) by omega) thereA; omega
    | 1 => have := onward 1 (show b ≤ max (t + 1) (max a b) by omega) thereB; omega
  · exact (G.total k).1.trans_lt (by decide)

end Run

end CountEnds

open CountEnds in
theorem count_run_ends_expected : CountRunEndsExpected := by
  refine ⟨_, launch, words, 15, ⟨fun _ _ => nofun, fun _ _ => rfl, fun _ _ _ _ => nofun⟩, apart, placed,
    Machine.fair_run_expected Unit 2 (Plain.listed code) launch, fun run start steps => ?_⟩
  have G : CountEnds.Goes run := ⟨start, steps⟩
  refine ⟨G.counts, fun fair => ⟨G.behind fair, Plain.ended_for_good steps G.fits fun i => ?_⟩⟩
  obtain ⟨n, there, -⟩ := G.behind fair i
  exact Plain.comes_to_end checked steps (fun n => G.fits n i) fair (by decide +kernel) there

end AMDGPU.Lowering.Rows
