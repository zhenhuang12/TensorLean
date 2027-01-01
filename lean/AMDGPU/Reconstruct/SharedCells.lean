import AMDGPU.Reconstruct.SharedCellsSpec
import AMDGPU.Reconstruct.Sound

/-! Programs whose waves store to the same global cells, with a program of two waves as an example.
-/

namespace AMDGPU.Plan

theorem shared_cells_expected : SharedCellsExpected :=
  fun _ _ _ _ _ _ _ _ _ _ single sole valid => ⟨_, valid.correct single sole⟩

theorem single_writer_expected : SingleWriterExpected :=
  fun _ _ _ _ _ _ _ _ _ valid => ⟨_, valid.correct⟩

theorem correct_with_expected : CorrectWithExpected := by
  intro Group _ waves program access start final bound
  constructor
  · intro h
    exact { h with
      no_race := fun m reachable ⟨g, i, h', j, different, a, ha, b, hb, space, byte, shared,
          conflict⟩ =>
        (h.races m reachable g i h' j different a ha b hb space byte shared conflict).elim (·.2.1) fun ⟨_, _, never, _⟩ => never }
  · intro h
    exact { h with
      races := fun m reachable g i h' j different a ha b hb space byte shared conflict =>
        absurd ⟨g, i, h', j, different, a, ha, b, hb, space, byte, shared, conflict⟩
          (h.no_race m reachable) }

namespace TwoWriters

/-- Lane 0 is active, and register 2 holds the number of the wave. -/
def regs (i : Fin 2) : Regs where
  sgpr index := if index = execReg then 1 else 0
  vgpr index := Vector.replicate 64 (if index = 2 then BitVec.ofNat 32 i else 0)
  scc := false

def program : Program := fun pc =>
  [.store 1 2 (.global 0 0), .endpgm][pc]?.map (·, 1)

def access : Access := ⟨fun _ => False, (· < 4), 0⟩

def start : Machine Unit 2 where
  global _ := 0
  lds _ _ := 0
  wave _ i := { regs := regs i, pc := 0 }

def store (i : Fin 2) : Pending := .store .global [(0, BitVec.ofNat 32 i)]

/-- What lane 0 stores, computed from the registers. -/
theorem written (i : Fin 2) : ((List.finRange 64).flatMap fun lane : Fin 64 =>
    if (regs i).exec[lane] then (List.range 1).filterMap fun k =>
      (Location.address
        { space := .global, queue := some .vm, offsets := Vector.ofFn fun lane : Fin 64 =>
          ((((regs i).vgpr 1)[lane] ++ ((regs i).vgpr 0)[lane]) + BitVec.ofInt 64 0).toNat }
        (4 * k))[lane].map
          (·, ((regs i).block 2 1 k)[lane])
    else []) = [(0, BitVec.ofNat 32 i)] := by
  revert i; decide +kernel

theorem issues (i : Fin 2) (next : Nat) :
    Instr.effect (.store 1 2 (.global 0 0)) (regs i) next = .memory .vm (store i) :=
  congrArg (fun writes => Effect.memory .vm (.store .global writes)) (written i)

def plan : Plan Unit 2 where
  globalStart _ := 0
  globalEnd _ := 0
  ldsAt _ _ _ := 0
  globalOwner _ := none
  ldsOwner _ _ _ := none

def cells : Cells Unit 2 where
  cell byte := if byte < 4 then some (0, 4) else none
  writers address wave value := address = 0 ∧ value = BitVec.ofNat 32 wave.2

def path : Path Unit 2 where
  point _ i
    | 0 => { regs := regs i, pc := 0 }
    | 1 => plan.push () { regs := regs i, pc := 0 } .vm (store i) 1
    | _ => { plan.push () { regs := regs i, pc := 0 } .vm (store i) 1 with
        vm := [], lgkm := [], finished := true }
  length _ _ := 2
  barriers _ := 0

theorem valid : plan.ValidWith cells program access start path where
  waves_start _ _ := rfl
  points_start _ _ := rfl
  global_start := rfl
  lds_start _ := rfl
  next _ i n less := by
    match n with
    | 0 =>
      refine .share (op := store i) (queue := .vm) (size := 1) (instr := .store 1 2 (.global 0 0))
        rfl rfl (by simp [path]) (issues i _) ⟨by simp [store, Pending.reads], ?_, ?_⟩ rfl ?_
      · intro entry member
        obtain rfl := List.mem_singleton.mp member
        exact ⟨rfl, fun k small => by simpa [access, Pending.size, store] using small⟩
      · intro entry member; simp [store, Pending.written, Pending.stores] at member
      · intro space entry member
        cases space with
        | lds => simp [store, Pending.stores, Pending.placed] at member
        | global =>
          obtain rfl := List.mem_singleton.mp member
          exact .inr <| .inl ⟨rfl, fun k small => by
            have small : k < 4 := small
            simp [cells, small, store, Pending.size], rfl, rfl⟩
    | 1 => exact .plan (.exit (instr := .endpgm) (size := 1) rfl rfl (by simp [path, push, store,
        Pending.hazard, Pending.vregs, Pending.sregs]) rfl)
  finished _ _ := rfl
  barriers _ _ := Nat.le_refl _
  stale_start _ _ _ _ h := h
  reads_apart _ i op member byte reads := by
    obtain rfl : op = store i := by simpa [path, push] using member
    simp [Pending.ReadsAt, store, Pending.reads] at reads
  stores_apart _ _ _ _ _ _ := rfl
  cells_apart _ _ := ⟨rfl, rfl⟩
  cells_covered byte shared := by
    have small : byte < 4 := by by_contra large; exact shared (by simp [cells, large])
    exact ⟨(), 0, store 0, by simp [path, push], (0, 0), by simp [store, Pending.stores, Pending.placed],
      Nat.zero_le _, by simpa [store, Pending.size] using small⟩
  sums _ _ _ sum := by cases sum
  global_covered _ _ := .inl rfl
  lds_covered _ _ less := absurd less (Nat.not_lt_zero _)

theorem outcome {final : Memory} (h : plan.Outcome cells final) :
    final.read 0 = 0 ∨ final.read 0 = 1 := by
  obtain ⟨address, size, ⟨_, i⟩, value, cell, ⟨rfl, rfl⟩, holds⟩ := h.2 0 (by simp [cells])
  have : size = 4 := by simpa [cells, eq_comm] using cell
  subst this
  have read : final.read 0 = BitVec.ofNat 32 i := by
    have bytes := fun k small => (holds k small).2
    simp only [Nat.zero_add] at bytes
    simp only [Memory.read, Nat.zero_add, bytes 0 (by omega), bytes 1 (by omega), bytes 2
        (by omega),
      bytes 3 (by omega)]
    match i with
    | 0 => rfl
    | 1 => rfl
  rw [read]
  match i with
  | 0 => exact .inl rfl
  | 1 => exact .inr rfl

def ready (i : Fin 2) : Wave := { regs := regs i, pc := 0 }
def issued (i : Fin 2) : Wave := { regs := regs i, pc := 1, vm := [store i] }
def landed (i : Fin 2) : Wave := { regs := regs i, pc := 1 }

theorem steps_issue {m : Machine Unit 2} {i : Fin 2} (here : m.wave () i = ready i) :
    m.Step program (m.setWave () i (issued i)) :=
  .issue () i (here ▸ .memory (w := ready i) (instr := .store 1 2 (.global 0 0)) (size := 1) rfl rfl
    (issues i _))

/-- Memory after the store of a wave. -/
def write (memory : Memory) (i : Fin 2) : Memory := memory.writes [(0, BitVec.ofNat 32 i)]

theorem steps_land {m : Machine Unit 2} {i : Fin 2} (here : m.wave () i = issued i) :
    ∃ m', m.Step program m' ∧ m'.wave () i = landed i ∧ m'.global = write m.global i ∧
      ∀ j ≠ i, m'.wave () j = m.wave () j := by
  refine ⟨_, .completeVm () i (op := store i) (rest := []) (by rw [here]; rfl)
    (m.allows_coherent () (store i)), ?_, rfl, fun j other => ?_⟩
  · rw [Machine.complete_self, here]; rfl
  · exact Machine.complete_other _ _ _ _ fun same => other (by cases same; rfl)

theorem steps_end {m : Machine Unit 2} {i : Fin 2} (here : m.wave () i = landed i) :
    m.Step program (m.setWave () i { landed i with status := .done }) :=
  .issue () i (w := { landed i with status := .done })
    (by rw [here]; exact .exit (instr := .endpgm) (size := 1) rfl rfl rfl rfl)

/-- Both stores are outstanding at the same time. -/
theorem both : ∃ m, Machine.Reachable program start m ∧ m.global = start.global ∧
    ∀ i, m.wave () i = issued i := by
  refine ⟨(start.setWave () 0 (issued 0)).setWave () 1 (issued 1),
    .step (.step .start (steps_issue rfl)) (steps_issue ?_), rfl, fun i => ?_⟩
  · rw [Machine.setWave_other _ _ (by simp)]; rfl
  · match i with
    | 0 => rw [Machine.setWave_other _ _ (by simp), Machine.setWave_self]
    | 1 => rw [Machine.setWave_self]

/-- The stores land in either order. -/
theorem lands (first second : Fin 2) (different : first ≠ second) :
    ∃ m, Machine.Reachable program start m ∧ m.Finished ∧
      m.global = write (write start.global first) second := by
  obtain ⟨m, reached, global, waves⟩ := both
  obtain ⟨m₁, step₁, wave₁, global₁, same₁⟩ := steps_land (waves first)
  obtain ⟨m₂, step₂, wave₂, global₂, same₂⟩ :=
    steps_land ((same₁ second different.symm).trans (waves second))
  have left := (same₂ first different).trans wave₁
  refine ⟨_, .step (.step (.step (.step reached step₁) step₂) (steps_end left))
      (steps_end (i := second) ?_),
    fun ⟨⟩ i => ?_, ?_⟩
  · rw [Machine.setWave_other _ _ (by simpa using different.symm)]; exact wave₂
  · by_cases last : i = second
    · subst last; rw [Machine.setWave_self]
    · have here : i = first := by omega
      subst here
      rw [Machine.setWave_other _ _ (by simpa using last), Machine.setWave_self]
  · show m₂.global = _
    rw [global₂, global₁, global]

end TwoWriters

open TwoWriters in
theorem either_writer_expected : EitherWriterExpected := by
  refine ⟨program, access, start, ⟨total path (fun _ _ => 0) start, ?_⟩, ?_, ?_⟩
  · have correct := valid.correct
    exact { correct with
      races := fun m r g i h j different a ha b hb space byte shared conflict => by
        obtain ⟨global, cell, same⟩ :=
          (correct.races m r g i h j different a ha b hb space byte shared conflict).resolve_right fun ⟨_, _, never, _⟩ => never
        refine .inl ⟨global, ?_, same⟩
        by_contra large
        exact cell (by simp [cells, large])
      result := fun m r finished => outcome (correct.result m r finished)
      leaves := fun m r finished memory left => outcome (correct.leaves m r finished memory left) }
  · obtain ⟨m, reached, -, waves⟩ := both
    refine ⟨m, reached, (), 0, (), 1, by simp, store 0,
        by rw [waves]; exact List.mem_singleton.mpr rfl,
      store 1, by rw [waves]; exact List.mem_singleton.mpr rfl, .global, 0, fun _ => rfl,
      ⟨(0, 0), ?_, ?_, ?_⟩, .inr ⟨(0, 1), ?_, ?_, ?_⟩, ?_⟩ <;>
      simp [store, Pending.written, Pending.stores, Pending.size, Pending.isAtomic]
  · intro value member
    rcases List.mem_cons.mp member with rfl | member
    · obtain ⟨m, reached, finished, global⟩ := lands 1 0 (by decide)
      exact ⟨m, reached, finished, by rw [global]; decide⟩
    · obtain rfl := List.mem_singleton.mp member
      obtain ⟨m, reached, finished, global⟩ := lands 0 1 (by decide)
      exact ⟨m, reached, finished, by rw [global]; decide⟩

end AMDGPU.Plan
