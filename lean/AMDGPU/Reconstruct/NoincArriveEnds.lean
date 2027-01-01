import AMDGPU.Lowering.Instr.AnnouncedRun
import AMDGPU.Lowering.Instr.FairRow
import AMDGPU.Reconstruct.HandOff
import AMDGPU.Reconstruct.NoincArriveEndsSpec
import AMDGPU.Reconstruct.PlainCode

/-! Runs of `cp.async.mbarrier.arrive.noinc` that end and meet the premises of `NoincArriveExpected`. -/

namespace AMDGPU.Lowering.Rows

namespace NoincEnds

open Plain

def code : List Instr := arriveCode none 4 5 ++ [.endpgm]

abbrev held : List (Nat × Word) := [(4, 3), (5, 0)]

/-- Lane 0 is active. The limit is that of a phase with 2 arrivals. -/
def regs : Regs where
  sgpr index := if index = execReg then 1 else 0
  vgpr index := if index = 4 then Vector.replicate 64 3 else Vector.replicate 64 0
  scc := false

def launch : Machine Unit 1 where
  global _ := 0
  lds _ _ := 0
  wave _ _ := { regs, pc := 0 }

/-- One arrival of 2 is done, and 4 bytes are missing. -/
def phase : Phase := ⟨0, 1, 2, 4⟩

/-- The word counts an arrival once its copy is done. -/
def counted : Phase := ⟨0, 2, 2, 0⟩

theorem checked (pc : Nat) : plain code held pc = true := by
  rcases Nat.lt_or_ge pc 4 with small | large
  · exact (by decide +kernel : ∀ pc < 4, plain code held pc = true) pc small
  · rw [plain, List.getElem?_eq_none (by simpa [code, arriveCode] using large)]

theorem launch_fits : Fits code held 0 (launch.wave () 0) where
  one := (by decide : ∀ other : Fin 64, regs.exec[other] = decide (other = 0))
  fixed := by
    have values : ∀ entry ∈ held, (regs.vgpr entry.1)[(0 : Fin 64)] = entry.2 := by decide
    exact values
  aimed := nofun
  status := .inl rfl
  pending := .inl rfl

theorem placed : PlacedAt (listed code) 0 (arriveCode none 4 5) 3 :=
  get_placed (code := code) (part := arriveCode none 4 5) (pc := 0) (by decide +kernel)

theorem rests : Rests () 0 0 launch := ⟨rfl, rfl, rfl⟩

theorem operands (lane : Fin 64) (active : regs.exec[lane] = true) : (regs.vgpr 4)[lane] = phaseLimit 2 ∧ ((regs.vgpr 5)[lane]).toNat = 0 := by
  have : lane = 0 := by simpa using (launch_fits.one lane).symm.trans active
  subst this
  decide

theorem defers : Deferred phase counted [4] where
  number := rfl
  expected := rfl
  pending := rfl
  tx := rfl
  none := rfl
  sizes := by decide
  valid := ⟨by decide, by decide, by decide⟩

theorem all_plain : ∀ instr ∈ arriveCode none 4 5, instr.Plain := by
  intro instr member r next
  simp only [arriveCode, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> trivial

theorem one_active : activeCount regs = 1 := by decide +kernel

end NoincEnds

open NoincEnds in
theorem noinc_arrive_ends_expected : NoincArriveEndsExpected := by
  have defined : ∀ k < activeCount regs, 0 < (phase.arrivals k).pending := fun k small => by
    rw [one_active] at small
    obtain rfl : k = 0 := by omega
    decide
  refine ⟨_, launch, 4, 5, 3, phase, counted, [4], ⟨fun _ _ => nofun, fun _ _ => rfl, fun _ _ _ _ => nofun⟩, placed, rests, operands, defers, List.cons_ne_nil _ _,
    by change 0 < activeCount regs; rw [one_active]; decide, defined, by simp [launch, Memory.read, counted, Phase.word], Machine.fair_run_expected Unit 1 (Plain.listed code) launch,
    fun run start steps fair => ?_⟩
  have fits (n : Nat) (i : Fin 1) : Plain.Fits code held 0 ((run n).wave () i) :=
    Plain.fits_all checked steps (by rw [start, Subsingleton.elim i 0]; exact launch_fits) n
  refine Plain.ended_for_good steps fits fun i => ?_
  obtain rfl := Subsingleton.elim i 0
  have row := noinc_arrive_expected (Plain.listed code) () 0 (fun _ _ => False) (run 0) none 4 5 0 2 0 3 placed (by rw [start]; rfl) (by rw [start]; rfl)
    (by rw [start]; nofun) (by rw [start]; exact operands)
  obtain ⟨n, -, -, -, -, -, -, there⟩ := fair_reaches_expected _ _ _ _ run 0 3 3 _ ⟨steps, fun _ _ _ _ _ inside => inside.elim, fair⟩
    (awake_expected _ _ _ _ _ _ _ _ placed (start ▸ rests) all_plain) row
  exact Plain.comes_to_end checked steps (fun n => fits n 0) fair (by decide +kernel) there

end AMDGPU.Lowering.Rows
