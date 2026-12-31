import AMDGPU.Reconstruct.Carry
import AMDGPU.Reconstruct.FillSpec
import AMDGPU.Semantics.MachineTransfer

/-! Two programs that load from global memory into LDS. They are test inputs of the verifier and
correspond to no kernel. -/

namespace AMDGPU.Plan.Fill

/-- Lane 0 is active. Register 1 holds the global address of the wave's word, register 5 the LDS address
of the other wave's, and register 6 the address of the result. `M0` holds the LDS address of the
wave's word, and registers 4 to 7 a buffer resource. -/
def regs (i : Fin 2) : Regs where
  sgpr index := if index = execReg then 1 else if index = m0Reg then BitVec.ofNat 32 (4 * i.val)
    else if index = 6 then 16 else if index = 7 then 0x27000 else 0
  vgpr index := if index = 1 then Vector.replicate 64 (BitVec.ofNat 32 (4 * i.val))
    else if index = 5 then Vector.replicate 64 (BitVec.ofNat 32 (4 - 4 * i.val))
    else if index = 6 then Vector.replicate 64 (BitVec.ofNat 32 (8 + 4 * i.val))
    else Vector.replicate 64 0
  scc := false

def code (target : Target) : List Instr :=
  [.ldsLoad target 1 1 4, .barrier, .waitcnt (some 0) false, .barrier, .load 1 3 (.lds 5 0),
    .waitcnt none true, .store 1 3 (.global 6 0), .endpgm]

def program (target : Target) : Program := fun pc => (code target)[pc]?.map (·, 1)

def access : Access := ⟨(· < 8), fun byte => 8 ≤ byte ∧ byte < 16, 8⟩

def zero : Memory := fun _ => 0

def input : Memory := zero.put 4 [(0, 1), (4, 2)]

def output : Memory := input.put 4 [(8, 2), (12, 1)]

def start : Machine Unit 2 where
  global := input
  lds _ := zero
  wave _ i := { regs := regs i, pc := 0 }

/-- Lanes hold consecutive LDS words, and all have the same global address. -/
def transfer (i : Fin 2) : Transfer where
  mask := (regs i).exec
  words := [(Vector.replicate 64 (some (4 * i.val)),
    Vector.ofFn fun lane : Fin 64 => 4 * i.val + 4 * lane.val)]

def fill (i : Fin 2) : Pending := .fill (transfer i)

/-- The load of the other wave's word. -/
def fetch (i : Fin 2) : Pending :=
  .vload .lds 3 (regs i).exec [Vector.replicate 64 (some (4 - 4 * i.val))]

def value (i : Fin 2) : Word := BitVec.ofNat 32 (2 - i.val)

def result (i : Fin 2) : Pending := .store .global [(8 + 4 * i.val, value i)]

def owner (byte : Nat) : Option (Fin 2) :=
  if byte < 4 then some 0 else if byte < 8 then some 1 else none

def plan : Plan Unit 2 where
  globalStart := input
  globalEnd := output
  ldsAt _ interval := if interval = 0 then zero else input
  globalOwner byte := if byte < 8 then none else (owner (byte - 8)).map ((), ·)
  ldsOwner _ interval byte := if interval < 2 then owner byte else none

def cells : Cells Unit 2 where
  filled _ _ _ := True

def loaded (i : Fin 2) : Regs := (regs i).setAll ((fetch i).regWrites (plan.view () 2))

def point (i : Fin 2) : Nat → Point
  | 0 => { regs := regs i, pc := 0 }
  | 1 => { regs := regs i, pc := 1, vm := [fill i], issued := [fill i], recent := [fill i] }
  | 2 => { regs := regs i, pc := 2, interval := 1, vm := [fill i], issued := [fill i]
           recent := [fill i] }
  | 3 => { regs := regs i, pc := 3, interval := 1, issued := [fill i], recent := [fill i] }
  | 4 => { regs := regs i, pc := 4, interval := 2, issued := [fill i] }
  | 5 => { regs := loaded i, pc := 5, interval := 2, lgkm := [fetch i], issued := [fetch i, fill i]
           recent := [fetch i] }
  | 6 => { regs := loaded i, pc := 6, interval := 2, issued := [fetch i, fill i]
           recent := [fetch i] }
  | 7 => { regs := loaded i, pc := 7, interval := 2, vm := [result i]
           issued := [result i, fetch i, fill i], recent := [result i, fetch i] }
  | _ => { regs := loaded i, pc := 7, interval := 2, issued := [result i, fetch i, fill i]
           recent := [result i, fetch i], finished := true }

def path : Path Unit 2 where
  point _ := point
  length _ _ := 8
  barriers _ := 2

theorem fills (target : Target) (i : Fin 2) (next : Nat) :
    Instr.effect (.ldsLoad target 1 1 4) (regs i) next = .memory .vm (fill i) := by
  have found : (Instr.ldsLoad target 1 1 4).transfer? (regs i) = some (transfer i) := by
    have words : ((Instr.ldsLoad target 1 1 4).transfer? (regs i)).map (·.words) =
        some (transfer i).words := by
      simp only [Instr.transfer?, Machine.locate_unshifted]
      revert i
      cases target <;> decide +kernel
    obtain ⟨result, found, same⟩ := Option.map_eq_some_iff.mp words
    have mask := Instr.transfer?_mask found
    obtain ⟨_, _⟩ := result
    dsimp only at mask same
    rw [found, mask, same]
    rfl
  simp only [Instr.effect, found, fill]

theorem fetches (i : Fin 2) (next : Nat) :
    Instr.effect (.load 1 3 (.lds 5 0)) (regs i) next = .memory .lgkm (fetch i) := by
  refine congrArg (fun words => Effect.memory .lgkm (.vload .lds 3 (regs i).exec words)) ?_
  revert i
  decide +kernel

theorem results (i : Fin 2) (next : Nat) :
    Instr.effect (.store 1 3 (.global 6 0)) (loaded i) next = .memory .vm (result i) := by
  refine congrArg (fun writes => Effect.memory .vm (.store .global writes)) ?_
  revert i
  decide +kernel

theorem quiet : ∀ i : Fin 2, (fill i).hazard (.waitcnt (some 0) false) = false ∧
    (fetch i).hazard (.waitcnt none true) = false ∧ (result i).hazard .endpgm = false := by
  decide +kernel

theorem fill_reads : ∀ i : Fin 2, ∀ entry ∈ (fill i).reads, entry = (.global, 4 * i.val) := by
  decide +kernel

theorem fill_writes : ∀ i : Fin 2, ∀ entry ∈ (fill i).written .lds, entry.1 = 4 * i.val := by
  decide +kernel

/-- What the load puts into LDS. -/
theorem fill_puts : ∀ i : Fin 2, ∀ entry ∈ (fill i).puts output .lds,
    entry = (4 * i.val, BitVec.ofNat 32 (i.val + 1)) := by decide +kernel

theorem input_own : ∀ i : Fin 2, ∀ k < 4,
    input (4 * i.val + k) = wordByte (BitVec.ofNat 32 (i.val + 1)) k := by decide +kernel

theorem fetch_reads : ∀ i : Fin 2, ∀ entry ∈ (fetch i).reads, entry = (.lds, 4 - 4 * i.val) := by
  decide +kernel

theorem fetch_silent (i : Fin 2) (space : Space) : (fetch i).written space = [] := by
  cases space <;> rfl

theorem owner_own : ∀ i : Fin 2, ∀ k < 4, owner (4 * i.val + k) = some i := by decide +kernel

theorem output_own : ∀ i : Fin 2, ∀ k < 4,
    plan.globalOwner (8 + 4 * i.val + k) = some ((), i) ∧
      output (8 + 4 * i.val + k) = wordByte (value i) k := by decide +kernel

theorem output_low {byte : Nat} (low : byte < 8) : output byte = input byte := by
  simp [output, Memory.put, show ¬8 ≤ byte by omega, show ¬12 ≤ byte by omega]

theorem output_high {byte : Nat} (high : ¬byte < 16) : output byte = input byte := by
  simp [output, Memory.put, show ¬byte < 12 by omega, high]

theorem input_high {byte : Nat} (high : ¬byte < 8) : input byte = zero byte := by
  simp [input, Memory.put, show ¬byte < 4 by omega, high]

theorem next (target : Target) (i : Fin 2) (n : Nat) (less : n < 8) :
    plan.NextWith cells (program target) access () i (point i n) (point i (n + 1)) := by
  match n with
  | 0 =>
    refine .fill (instr := .ldsLoad target 1 1 4) (size := 1) rfl rfl (by simp [point])
      (fills target i _) ⟨fun entry member => ?_, fun entry member => (by cases member),
        fun entry member => ?_⟩ (fun entry member k small => ?_) fun entry member k small => ?_
    · rw [fill_reads i entry member]
      refine ⟨show 4 * i.val % 4 = 0 by omega, fun k small => show 4 * i.val + k < 8 from ?_⟩
      have : k < 4 := small
      omega
    · rw [fill_writes i entry member]
      exact ⟨show 4 * i.val % 4 = 0 by omega, show 4 * i.val + 4 ≤ 8 by omega⟩
    · rw [fill_reads i entry member]
      have low : 4 * i.val + k < 8 := by omega
      exact .inl ⟨ite_eq_left low, output_low low⟩
    · rw [fill_puts i entry member]
      exact ⟨owner_own i k small, trivial, input_own i k small⟩
  | 1 =>
    -- The load crosses, and its bytes stay with the wave.
    refine .carry (instr := .barrier) (size := 1) rfl rfl rfl fun op member => ?_
    obtain rfl : op = fill i := by simpa [point] using (Point.mem_carried.mp member).1
    refine ⟨fun entry member k small => ?_, fun entry member lds => ?_,
      fun _ _ _ => trivial⟩
    · rw [fill_puts i entry member]
      exact ⟨owner_own i k small, input_own i k small⟩
    · rw [fill_reads i entry member] at lds
      cases lds
  | 2 =>
    exact .plan (.wait (instr := .waitcnt (some 0) false) (size := 1) rfl rfl
      (fun op member => by
        obtain rfl : op = fill i := by simpa [point] using member
        exact (quiet i).1) rfl)
  | 3 =>
    exact .plan (.barrier (instr := .barrier) (size := 1) rfl rfl rfl rfl (by simp [point]))
  | 4 =>
    refine .plan (.lgkm (instr := .load 1 3 (.lds 5 0)) (size := 1) (op := fetch i) rfl rfl
      (by simp [point]) (fetches i _) ⟨⟨fun entry member => ?_, ?_, ?_⟩, ?_, ?_, rfl⟩)
    · rw [fetch_reads i entry member]
      exact ⟨show (4 - 4 * i.val) % 4 = 0 by omega, show 4 - 4 * i.val + 4 ≤ 8 by omega⟩
    · simp [fetch_silent]
    · simp [fetch_silent]
    · intro entry member k _
      rw [fetch_reads i entry member]
      exact ⟨rfl, rfl⟩
    · intro space entry member
      cases space <;> cases member
  | 5 =>
    exact .plan (.wait (instr := .waitcnt none true) (size := 1) rfl rfl
      (fun op member => by
        obtain rfl : op = fetch i := by simpa [point] using member
        exact (quiet i).2.1) rfl)
  | 6 =>
    refine .plan (.vm (instr := .store 1 3 (.global 6 0)) (size := 1) (op := result i) rfl rfl
      (by simp [point]) (results i _) ⟨⟨by simp [result, Pending.reads], fun entry member => ?_,
        fun entry member => (by cases member)⟩, by simp [result, Pending.reads],
        fun space entry member k small => ?_, rfl⟩)
    · obtain rfl : entry = (8 + 4 * i.val, value i) := List.mem_singleton.mp member
      refine ⟨show (8 + 4 * i.val) % 4 = 0 by omega, fun k small => ?_⟩
      have : k < 4 := small
      exact ⟨show 8 ≤ 8 + 4 * i.val + k by omega, show 8 + 4 * i.val + k < 16 by omega⟩
    · cases space with
      | lds => cases member
      | global =>
        obtain rfl : entry = (8 + 4 * i.val, value i) := List.mem_singleton.mp member
        exact output_own i k small
  | 7 =>
    exact .plan (.exit (instr := .endpgm) (size := 1) rfl rfl (fun op member => by
      obtain rfl : op = result i := by simpa [point] using member
      exact (quiet i).2.2) rfl)

theorem owner_some {byte : Nat} (small : byte < 8) :
    ∃ i : Fin 2, 4 * i.val ≤ byte ∧ byte < 4 * i.val + 4 := by
  by_cases low : byte < 4
  · exact ⟨0, by simp, by simpa using low⟩
  · exact ⟨1, by simp; omega, by simp; omega⟩

theorem fill_first : ∀ i : Fin 2, (4 * i.val, 0) ∈ (fill i).placed .lds := by decide +kernel

theorem valid (target : Target) :
    plan.ValidWith cells (program target) access start path where
  waves_start _ _ := rfl
  points_start _ _ := rfl
  global_start := rfl
  lds_start _ := rfl
  next _ i n less := next target i n less
  finished _ _ := rfl
  barriers _ _ := Nat.le_refl _
  stale_start _ _ _ _ h := h
  reads_apart _ _ _ _ _ _ := .inl ⟨rfl, rfl, rfl⟩
  stores_apart _ _ _ _ _ _ := rfl
  cells_apart _ shared := absurd rfl shared
  cells_covered _ shared := absurd rfl shared
  sums _ _ _ sum := by cases sum
  global_covered byte _ := by
    by_cases inside : 8 ≤ byte ∧ byte < 16
    · obtain ⟨i, low, high⟩ := owner_some (show byte - 8 < 8 by omega)
      exact .inr ⟨(), i, result i, by simp [path, point], (8 + 4 * i.val, value i),
        List.mem_singleton.mpr rfl, by simp only; omega,
        show byte < 8 + 4 * i.val + 4 by omega⟩
    · rcases Nat.lt_or_ge byte 8 with low | high
      · exact .inl (output_low low)
      · exact .inl (output_high (by omega))
  lds_covered _ interval less byte := by
    have less : interval < 2 := less
    match interval with
    | 0 =>
      by_cases small : byte < 8
      · obtain ⟨i, low, high⟩ := owner_some small
        exact .inr ⟨i, 1, by simp [path], rfl, fun _ => rfl, fill i, by simp [path, point],
          _, fill_first i, low, high⟩
      · exact .inl (input_high small)
    | 1 => exact .inl rfl
  filled_once _ i n less op issued byte _ stores old member := by
    have less : n < 8 := less
    match n with
    | 0 | 1 | 2 | 4 => simp [path, point] at member issued
    | 3 => simp [path, point] at issued
    | 5 | 7 => simp [path, point] at issued
    | 6 =>
      obtain rfl : op = result i := by simpa [path, point, eq_comm] using issued
      obtain ⟨_, never, _⟩ := stores
      cases never

/-- Both waves pass the first barrier with the load outstanding, and wave 1 loads the word of wave 0. -/
def unwaited (target : Target) : Program := fun pc =>
  [Instr.ldsLoad target 1 1 4, .barrier, .load 1 3 (.lds 5 0), .endpgm][pc]?.map (·, 1)

def schedule : List (Machine.Agent Unit 2) := Carry.first ++ [.barrier (), .issue () 1]

/-- Wave 0 has a load into the first LDS word outstanding, and wave 1 a load of it. -/
def races (m : Machine Unit 2) : Bool :=
  (m.wave () 0).vm.any storesFirst && (m.wave () 1).lgkm.any loadsFirst

theorem race_of_races {m : Machine Unit 2} (races : races m = true) : m.Race := by
  simp only [Fill.races, Bool.and_eq_true, List.any_eq_true] at races
  obtain ⟨⟨store, inside, stores⟩, load, inside', loads⟩ := races
  have stores := storesFirst_stores stores
  obtain ⟨entry, member, covers⟩ := stores
  refine ⟨(), 0, (), 1, by simp, store, by simp [Wave.outstanding, inside], load,
    by simp [Wave.outstanding, inside'], .lds, 0, fun _ => rfl, ⟨entry, ?_, covers⟩,
    .inl (loadsFirst_reads loads), fun both => ?_⟩
  · cases store <;> first | exact member | cases member
  · rw [Pending.StoresAt.not_atomic ⟨entry, member, covers⟩] at both
    cases both.1

end Fill

open Fill in
theorem fill_expected : FillExpected := by
  intro target
  obtain ⟨bound, correct⟩ := single_result_expected Unit Unit 2 _ _ _ _ _ _ 8 output
    (fun _ _ _ => Nat.le_refl _) (one_choice_expected _ _ _ _ _ _ _ _ (fun _ _ _ => id)
      (fun _ _ _ => rfl) (valid target)) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl)
  have run : (start.run? (program target) Carry.first).any (fun m =>
      decide (∀ i, (m.wave () i).status = .barrier) &&
        (m.wave () 0).vm.any fun op => storesFirst op && decide (op.space = .global)) = true := by
    cases target <;> decide +kernel
  cases found : start.run? (program target) Carry.first with
  | none => rw [found] at run; cases run
  | some m =>
    rw [found] at run
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at run
    obtain ⟨waiting, op, member, stores, global⟩ := run
    have reached := (Machine.schedule_expected _ _ _ _ _ _ found).reachable
    have held : op ∈ (m.wave () 0).outstanding := by simp [Wave.outstanding, member]
    refine ⟨program target, access, start, output, rfl, by decide +kernel, by decide +kernel,
      ⟨bound, correct⟩, by decide +kernel, by decide +kernel, op, ⟨m, .step reached
        (.release () ⟨0, waiting 0⟩ fun j running => ?_), waiting, 0, held⟩, global,
      storesFirst_stores stores⟩
    rw [waiting j] at running
    cases running

open Fill in
theorem fill_unwaited_expected : FillUnwaitedExpected := by
  intro target
  have run : (start.run? (unwaited target) schedule).any Fill.races = true := by
    cases target <;> decide +kernel
  cases found : start.run? (unwaited target) schedule with
  | none => rw [found] at run; cases run
  | some m =>
    rw [found] at run
    have race := Fill.race_of_races run
    have reached := (Machine.schedule_expected _ _ _ _ _ _ found).reachable
    exact ⟨unwaited target, access, start, rfl, ⟨m, reached, race⟩,
      fun ⟨_, _, correct⟩ => correct.no_race m reached race⟩

theorem byte_load_next_expected : ByteLoadNextExpected := by
  classical
  intro Group waves P program access g i x target dst addr offset size instr address active fetch clear
    full inside readable
  let load : ByteLoad := ⟨dst, Vector.ofFn address, (device target).transpose8⟩
  have effect : instr.effect x.regs (x.pc + size) = .memory .lgkm (.bload load) := by
    have cases : instr.effect x.regs (x.pc + size) =
        if x.regs.full ∧ ∀ lane : Fin 64, address lane % 8 = 0 then .memory .lgkm (.bload load)
        else .fault := by
      simp only [instr, load, Instr.effect, Instr.byteLoad?, address, Fin.getElem_fin,
        Vector.getElem_ofFn, Fin.eta]
      split <;> rename_i h <;> split at h <;> simp_all
    exact cases.trans (ite_eq_left ⟨full, fun lane => (inside lane).1⟩)
  have reads : ∀ entry ∈ (Pending.bload load).reads, ∃ lane, ∃ upper < 2,
      entry = (.lds, address lane + 4 * upper) := by
    intro entry member
    obtain ⟨lane, -, member⟩ := List.mem_flatMap.mp member
    simp only [load, Fin.getElem_fin, Vector.getElem_ofFn, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl
    · exact ⟨lane, 0, by omega, rfl⟩
    · exact ⟨lane, 1, by omega, rfl⟩
  refine ⟨_, .readback (op := .bload load) active fetch clear effect ⟨fun entry member => ?_, nofun,
    nofun⟩ (fun space => by cases space <;> rfl) fun entry member k small => ?_, rfl, fun lane k => ?_⟩
  · obtain ⟨lane, upper, small, rfl⟩ := reads entry member
    have := inside lane
    exact ⟨show (address lane + 4 * upper) % 4 = 0 by omega,
      show address lane + 4 * upper + 4 ≤ access.ldsBytes by omega⟩
  · obtain ⟨lane, upper, less, rfl⟩ := reads entry member
    have small : k < 4 := small
    have := readable lane (4 * upper + k) (by omega)
    rwa [← Nat.add_assoc] at this
  · -- A machine without waves whose LDS holds what the plan has for the next interval.
    let m : Machine Group 0 :=
      { global := P.globalEnd, lds := fun g => P.ldsAt g (x.interval + 1), wave := fun _ i => i.elim0 }
    have done := (Machine.byte_load_expected Group 0 m g x.regs x.regs target dst addr offset
      (x.pc + size)).2 _ effect _ (m.allows_coherent g _) (fun lane k _ value visible => by
        rcases visible with same | ⟨never, -⟩ | ⟨_, j, _⟩
        · exact same
        · cases never
        · exact j.elim0) lane k
    rw [Pending.loaded_congr _ _ (P.target g x.interval)
      (Pending.together rfl) fun entry member k _ _ _ => by
      obtain ⟨lane, upper, small, rfl⟩ := reads entry member
      rfl] at done
    exact done

end AMDGPU.Plan
