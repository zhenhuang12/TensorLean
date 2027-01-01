import AMDGPU.Reconstruct.Choices
import AMDGPU.Reconstruct.JointSpec
import AMDGPU.Reconstruct.Refute

/-! Test programs in which two waves store to one LDS cell. They correspond to no kernel. -/

namespace AMDGPU.Plan

/-- Two outstanding operations of a reachable state that conflict and do not store one number. -/
theorem rejected {waves : Nat} {program : Program} {access : Access} {start : Machine Unit waves}
    {i j : Fin waves} {first second : Pending → Prop} {byte : Nat} (different : i ≠ j)
    (reached : ∃ m, Machine.Reachable program start m ∧ ∃ a ∈ (m.wave () i).outstanding,
      ∃ b ∈ (m.wave () j).outstanding, first a ∧ second b ∧ a.Conflicts b .lds byte ∧
        ∀ number, ¬a.SameWord b byte number) :
    Rejected program access start i j first second byte := by
  refine ⟨reached, fun shared outcome bound joined correct => ?_⟩
  obtain ⟨m, reachable, a, ha, b, hb, -, -, conflict, other⟩ := reached
  rcases correct.races m reachable () i () j (by simpa using different) a ha b hb .lds byte (fun _ => rfl)
    conflict with ⟨global, -⟩ | ⟨-, number, -, same⟩
  · cases global
  · exact other number same

namespace Joint

/-- What a wave starts with. Lane 0 is active. -/
structure Setup where
  address : Word := 0
  value : Word := 0
  other : Bool := false

def Setup.regs (setup : Setup) : Regs where
  sgpr index := if index = execReg then 1 else 0
  vgpr index := Vector.replicate 64 (if index = 1 then setup.address else if index = 2 then setup.value else 0)
  scc := setup.other

def launch {waves : Nat} (setup : Fin waves → Setup) : Machine Unit waves where
  global _ := 0
  lds _ _ := 0
  wave _ i := { regs := (setup i).regs, pc := 0 }

def access : Access := ⟨fun _ => False, (· < 8), 8⟩

def code (list : List Instr) : Program := fun pc => list[pc]?.map (·, 1)

/-- Every wave stores a word. -/
def words : Program := code [.store 1 2 (.lds 1 0), .waitcnt none true, .endpgm]

/-- Waves with `other` jump over the store of a word to a last instruction. -/
def fork (last : Instr) : Program :=
  code [.cbranch .scc1 1, .store 1 2 (.lds 1 0), last, .waitcnt none true, .endpgm]

/-- The operation is a store of the words. -/
def isWords (writes : List (Nat × Word)) : Pending → Bool
  | .store .lds list 1 => decide (list = writes)
  | _ => false

/-- The operation is a store of accesses of 8 bytes. -/
def isPairs (writes : List (Nat × Word)) : Pending → Bool
  | .store .lds list 2 => decide (list = writes)
  | _ => false

/-- The operation is a store of accesses of 16 bytes. -/
def isQuads (writes : List (Nat × Word)) : Pending → Bool
  | .store .lds list 4 => decide (list = writes)
  | _ => false

def isNarrow (short : Bool) (writes : List (Nat × Word)) : Pending → Bool
  | .nstore .lds narrow list => decide (narrow = short) && decide (list = writes)
  | _ => false

def isLoad : Pending → Bool
  | .vload .lds 3 mask [addresses] => mask[(0 : Fin 64)] && decide (addresses[(0 : Fin 64)] = some 0)
  | _ => false

theorem of_isWords {writes op} (h : isWords writes op = true) : op = .store .lds writes := by
  unfold isWords at h
  split at h
  · rw [of_decide_eq_true h]
  · cases h

theorem of_isPairs {writes op} (h : isPairs writes op = true) : op = .store .lds writes 2 := by
  unfold isPairs at h
  split at h
  · rw [of_decide_eq_true h]
  · cases h

theorem of_isQuads {writes op} (h : isQuads writes op = true) : op = .store .lds writes 4 := by
  unfold isQuads at h
  split at h
  · rw [of_decide_eq_true h]
  · cases h

theorem of_isNarrow {short writes op} (h : isNarrow short writes op = true) : op = .nstore .lds short writes := by
  unfold isNarrow at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, h.2]
  · cases h

theorem of_isLoad {op} (h : isLoad op = true) : op.ReadsAt .lds 0 := by
  unfold isLoad at h
  split at h
  · rename_i mask addresses
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨(.lds, 0), ?_, rfl, Nat.le_refl _, by simp [Pending.size]⟩
    simp only [Pending.reads, List.mem_flatMap, List.mem_filterMap]
    refine ⟨addresses, List.mem_singleton.mpr rfl, 0, List.mem_finRange _, ?_⟩
    simpa [h.1] using h.2
  · cases h

/-- Two operations that a computed schedule leaves outstanding. -/
theorem reach {waves : Nat} {program : Program} {start : Machine Unit waves}
    {schedule : List (Machine.Agent Unit waves)} {i j : Fin waves} {first second : Pending → Bool}
    (run : (start.run? program schedule).any (fun m =>
      (m.wave () i).lgkm.any first && (m.wave () j).lgkm.any second) = true) :
    ∃ m, Machine.Reachable program start m ∧ ∃ a ∈ (m.wave () i).outstanding,
      ∃ b ∈ (m.wave () j).outstanding, first a = true ∧ second b = true := by
  cases found : start.run? program schedule with
  | none => rw [found] at run; cases run
  | some m =>
    rw [found] at run
    simp only [Option.any_some, Bool.and_eq_true, List.any_eq_true] at run
    obtain ⟨⟨a, ha, first⟩, b, hb, second⟩ := run
    exact ⟨m, (Machine.schedule_expected _ _ _ _ _ _ found).reachable, a,
      by simp [Wave.outstanding, ha], b, by simp [Wave.outstanding, hb], first, second⟩

theorem writes_word {address byte : Nat} {value : Word} (low : address ≤ byte) (high : byte < address + 4) :
    (Pending.store .lds [(address, value)]).WritesAt .lds byte :=
  ⟨(address, value), by simp [Pending.written, Pending.stores], low, high⟩

end Joint

open Joint in
theorem other_number_expected : OtherNumberExpected := by
  intro pair member
  refine ⟨words, access, launch fun i => { value := if i = 0 then pair.1 else pair.2 }, rejected (by decide) ?_⟩
  have run : ((launch fun i : Fin 2 => { value := if i = 0 then pair.1 else pair.2 }).run? words
      [.issue () 0, .issue () 1]).any (fun m => (m.wave () 0).lgkm.any (isWords [(0, pair.1)]) &&
        (m.wave () 1).lgkm.any (isWords [(0, pair.2)])) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide +kernel
  obtain ⟨m, reachable, a, ha, b, hb, first, second⟩ := reach run
  obtain rfl := of_isWords first
  obtain rfl := of_isWords second
  refine ⟨m, reachable, _, ha, _, hb, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨writes_word (by omega) (by omega), .inr (writes_word (by omega) (by omega)), by simp [Pending.isAtomic]⟩,
    fun number same => ?_⟩
  obtain ⟨address, v, w, first, second, values⟩ := same.same 0 0 (0, pair.1) (0, pair.2) rfl rfl
    (by simp) (by simp [Pending.size]) (by simp) (by simp [Pending.size])
  cases first
  cases second
  have width : (Pending.store .lds [(0, pair.1)]).width = 4 := rfl
  rw [width] at values
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> cases number <;> revert values <;> decide +kernel

open Joint in
theorem other_address_expected : OtherAddressExpected := by
  refine ⟨words, access, launch fun i => { address := if i = 0 then 0 else 2 }, rejected (by decide) ?_⟩
  obtain ⟨m, reachable, a, ha, b, hb, first, second⟩ := reach (i := 0) (j := 1)
    (first := isWords [(0, 0)]) (second := isWords [(2, 0)]) (program := words)
    (start := launch fun i : Fin 2 => { address := if i = 0 then 0 else 2 })
    (schedule := [.issue () 0, .issue () 1]) (by decide +kernel)
  obtain rfl := of_isWords first
  obtain rfl := of_isWords second
  refine ⟨m, reachable, _, ha, _, hb, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨writes_word (by omega) (by omega), .inr (writes_word (by omega) (by omega)), by simp [Pending.isAtomic]⟩,
    fun number same => ?_⟩
  obtain ⟨address, v, w, first, second, -⟩ := same.same 0 0 (0, 0) (2, 0) rfl rfl
    (by simp) (by simp [Pending.size]) (by simp) (by simp [Pending.size])
  cases first
  cases second

open Joint in
theorem other_half_expected : OtherHalfExpected := by
  refine ⟨code [.narrowStore true false 2 (.lds 1 0), .waitcnt none true, .endpgm], access,
    launch fun i => { value := if i = 0 then 1 else 2 }, rejected (by decide) ?_⟩
  obtain ⟨m, reachable, a, ha, b, hb, first, second⟩ := reach (i := 0) (j := 1)
    (first := isNarrow true [(0, 1)]) (second := isNarrow true [(0, 2)])
    (program := code [.narrowStore true false 2 (.lds 1 0), .waitcnt none true, .endpgm])
    (start := launch fun i : Fin 2 => { value := if i = 0 then 1 else 2 })
    (schedule := [.issue () 0, .issue () 1]) (by decide +kernel)
  obtain rfl := of_isNarrow first
  obtain rfl := of_isNarrow second
  refine ⟨m, reachable, _, ha, _, hb, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨⟨(0, 1), by simp [Pending.written, Pending.stores], by simp, by simp [Pending.size]⟩,
      .inr ⟨(0, 2), by simp [Pending.written, Pending.stores], by simp, by simp [Pending.size]⟩,
      by simp [Pending.isAtomic]⟩, fun number same => ?_⟩
  obtain ⟨address, v, w, first, second, values⟩ := same.same 0 0 (0, 1) (0, 2) rfl rfl
    (by simp) (by simp [Pending.size]) (by simp) (by simp [Pending.size])
  cases first
  cases second
  have width : (Pending.nstore .lds true [(0, 1)]).width = 2 := rfl
  rw [width] at values
  cases number <;> revert values <;> decide +kernel

open Joint in
theorem shifted_pair_expected : ShiftedPairExpected := by
  refine ⟨code [.dsWrite64 1 2 0, .waitcnt none true, .endpgm], { access with ldsBytes := 16 },
    launch fun i => { address := if i = 0 then 0 else 4 }, rejected (by decide) ?_⟩
  obtain ⟨m, reachable, a, ha, b, hb, first, second⟩ := reach (i := 0) (j := 1)
    (first := isPairs [(0, 0), (4, 0)]) (second := isPairs [(4, 0), (8, 0)])
    (program := code [.dsWrite64 1 2 0, .waitcnt none true, .endpgm])
    (start := launch fun i : Fin 2 => { address := if i = 0 then 0 else 4 })
    (schedule := [.issue () 0, .issue () 1]) (by decide +kernel)
  obtain rfl := of_isPairs first
  obtain rfl := of_isPairs second
  refine ⟨m, reachable, _, ha, _, hb, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨⟨(4, 0), by simp [Pending.written, Pending.stores], by simp, by simp [Pending.size]⟩,
      .inr ⟨(4, 0), by simp [Pending.written, Pending.stores], by simp, by simp [Pending.size]⟩,
      by simp [Pending.isAtomic]⟩, fun number same => ?_⟩
  obtain ⟨address, v, w, first, second, -⟩ := same.same 1 0 (4, 0) (4, 0) rfl rfl
    (by simp) (by simp [Pending.size]) (by simp) (by simp [Pending.size])
  cases first
  cases second

open Joint in
theorem other_pair_width_expected : OtherPairWidthExpected := by
  refine ⟨fork (.dsWrite64 1 2 0), access, launch fun i => { other := i = 1 }, rejected (by decide) ?_⟩
  obtain ⟨m, reachable, a, ha, b, hb, first, second⟩ := reach (i := 0) (j := 1)
    (first := isWords [(0, 0)]) (second := isPairs [(0, 0), (4, 0)])
    (program := fork (.dsWrite64 1 2 0)) (start := launch fun i : Fin 2 => { other := i = 1 })
    (schedule := [.issue () 0, .issue () 0, .issue () 1, .issue () 1]) (by decide +kernel)
  obtain rfl := of_isWords first
  obtain rfl := of_isPairs second
  refine ⟨m, reachable, _, ha, _, hb, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨writes_word (by omega) (by omega), .inr ⟨(0, 0), by simp [Pending.written, Pending.stores],
      by simp, by simp [Pending.size]⟩, by simp [Pending.isAtomic]⟩, fun number same => ?_⟩
  exact absurd same.width (by simp [Pending.width])

theorem format_expected : FormatExpected := by unfold FormatExpected; decide +kernel

open Joint in
theorem other_width_expected : OtherWidthExpected := by
  refine ⟨fork (.narrowStore false false 2 (.lds 1 0)), access, launch fun i => { other := i = 1 },
    rejected (by decide) ?_⟩
  obtain ⟨m, reachable, a, ha, b, hb, first, second⟩ := reach (i := 0) (j := 1)
    (first := isWords [(0, 0)]) (second := isNarrow false [(0, 0)])
    (program := fork (.narrowStore false false 2 (.lds 1 0)))
    (start := launch fun i : Fin 2 => { other := i = 1 })
    (schedule := [.issue () 0, .issue () 0, .issue () 1, .issue () 1]) (by decide +kernel)
  obtain rfl := of_isWords first
  obtain rfl := of_isNarrow second
  refine ⟨m, reachable, _, ha, _, hb, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨writes_word (by omega) (by omega), .inr ⟨(0, 0), by simp [Pending.written, Pending.stores],
      by simp, by simp [Pending.size]⟩, by simp [Pending.isAtomic]⟩, fun number same => ?_⟩
  exact absurd same.width (by simp [Pending.width, Pending.size])

open Joint in
theorem third_reader_expected : ThirdReaderExpected := by
  have reached : ∀ (j : Fin 3) (second : Pending → Bool), ((launch fun i : Fin 3 => { other := i = 2 }).run?
      (fork (.load 1 3 (.lds 1 0))) [.issue () 0, .issue () 0, .issue () 1, .issue () 1, .issue () 2,
        .issue () 2]).any (fun m => (m.wave () 0).lgkm.any (isWords [(0, 0)]) &&
          (m.wave () j).lgkm.any second) = true → _ := fun j second run => reach run
  obtain ⟨m, reachable, a, ha, b, hb, first, second⟩ := reached 2 isLoad (by decide +kernel)
  obtain ⟨m', reachable', a', ha', b', hb', first', second'⟩ := reached 1 (isWords [(0, 0)]) (by decide +kernel)
  obtain rfl := of_isWords first
  obtain rfl := of_isWords first'
  obtain rfl := of_isWords second'
  refine ⟨fork (.load 1 3 (.lds 1 0)), access, launch fun i => { other := i = 2 }, rejected (by decide) ?_,
    m', reachable', _, ha', _, hb', ?_, ?_⟩
  · exact ⟨m, reachable, _, ha, _, hb, ⟨rfl, rfl⟩, of_isLoad second,
      ⟨writes_word (by omega) (by omega), .inl (of_isLoad second), by simp [Pending.isAtomic]⟩,
      fun number same => same.silent.2 (of_isLoad second)⟩
  · exact ⟨writes_word (by omega) (by omega), .inr (writes_word (by omega) (by omega)),
      by simp [Pending.isAtomic]⟩
  · refine ⟨⟨rfl, rfl⟩, ⟨?_, ?_⟩, rfl, fun i j x y hx hy _ _ _ _ => ?_⟩
    · simp [Pending.ReadsAt, Pending.reads]
    · simp [Pending.ReadsAt, Pending.reads]
    · match i, j with
      | 0, 0 => exact ⟨0, 0, 0, rfl, rfl, Number.Same.refl (by decide) 0⟩
      | i + 1, _ => simp [Pending.stores] at hx
      | 0, j + 1 => simp [Pending.stores] at hy

namespace JointWord

/-- Wave `i` stores a NaN to the LDS word, loads it after a barrier, and stores it to its global word. -/
def number (i : Fin 2) : Word := if i = 0 then 0x7fc00000 else 0x7fc00001

/-- Lane 0 is active. Register 2 holds the NaN and register 4 the global address of the wave. -/
def regs (i : Fin 2) : Regs where
  sgpr index := if index = execReg then 1 else 0
  vgpr index := Vector.replicate 64
    (if index = 2 then number i else if index = 4 then BitVec.ofNat 32 (4 * i.val) else 0)
  scc := false

def program : Program := Joint.code
  [.store 1 2 (.lds 1 0), .waitcnt none true, .barrier, .load 1 3 (.lds 1 0),
    .waitcnt none true, .store 1 3 (.global 4 0), .endpgm]

def start : Machine Unit 2 where
  global _ := 0
  lds _ _ := 0
  wave _ i := { regs := regs i, pc := 0 }

def share (i : Fin 2) : Pending := .store .lds [(0, number i)]

def fetch : Pending := .vload .lds 3 (regs 0).exec [Vector.replicate 64 (some 0)]

def result (c i : Fin 2) : Pending := .store .global [(4 * i.val, number c)]

def zero : Memory := fun _ => 0

/-- The plan in which the word of wave `c` remains. -/
def plan (c : Fin 2) : Plan Unit 2 where
  globalStart := zero
  globalEnd := zero.put 4 [(0, number c), (4, number c)]
  ldsAt _ interval := if interval = 0 then zero else zero.put 4 [(0, number c)]
  globalOwner byte := if byte < 4 then some ((), 0) else if byte < 8 then some ((), 1) else none
  ldsOwner _ _ _ := none

/-- Both waves store to the word in the first interval. -/
def cells : Cells Unit 2 where
  joint _ interval byte := if interval = 0 ∧ byte < 4 then some { address := 0 } else none
  joined _ interval address value := interval = 0 ∧ address = 0 ∧ ∃ i, value = number i

/-- The registers after the load. -/
def loaded (c i : Fin 2) : Regs := (regs i).setAll (fetch.regWrites ((plan c).target () 1))

def point (c i : Fin 2) : Nat → Point
  | 0 => { regs := regs i, pc := 0 }
  | 1 => { regs := regs i, pc := 1, lgkm := [share i], issued := [share i], recent := [share i] }
  | 2 => { regs := regs i, pc := 2, issued := [share i], recent := [share i] }
  | 3 => { regs := regs i, pc := 3, interval := 1, issued := [share i] }
  | 4 => { regs := loaded c i, pc := 4, interval := 1, lgkm := [fetch], issued := [fetch, share i]
           recent := [fetch] }
  | 5 => { regs := loaded c i, pc := 5, interval := 1, issued := [fetch, share i], recent := [fetch] }
  | 6 => { regs := loaded c i, pc := 6, interval := 1, vm := [result c i]
           issued := [result c i, fetch, share i], recent := [result c i, fetch] }
  | _ => { regs := loaded c i, pc := 6, interval := 1, issued := [result c i, fetch, share i]
           recent := [result c i, fetch], finished := true }

def path (c : Fin 2) : Path Unit 2 where
  point _ i := point c i
  length _ _ := 7
  barriers _ := 1

theorem shares (i : Fin 2) (next : Nat) :
    Instr.effect (.store 1 2 (.lds 1 0)) (regs i) next = .memory .lgkm (share i) := by
  refine congrArg (fun writes => Effect.memory .lgkm (.store .lds writes)) ?_
  revert i; decide +kernel

theorem fetches (i : Fin 2) (next : Nat) :
    Instr.effect (.load 1 3 (.lds 1 0)) (regs i) next = .memory .lgkm fetch := by
  refine congrArg (fun words => Effect.memory .lgkm (.vload .lds 3 (regs 0).exec words)) ?_
  revert i; decide +kernel

theorem results (c i : Fin 2) (next : Nat) :
    Instr.effect (.store 1 3 (.global 4 0)) (loaded c i) next = .memory .vm (result c i) := by
  refine congrArg (fun writes => Effect.memory .vm (.store .global writes)) ?_
  revert c i; decide +kernel

theorem quiet_share (i : Fin 2) : ∀ op ∈ ([] : List Pending) ++ [share i],
    op.hazard (.waitcnt none true) = false := by revert i; decide +kernel

theorem quiet_fetch : ∀ op ∈ ([] : List Pending) ++ [fetch],
    op.hazard (.waitcnt none true) = false := by decide +kernel

theorem quiet_result (c i : Fin 2) : ∀ op ∈ [result c i] ++ ([] : List Pending),
    op.hazard .endpgm = false := by revert c i; decide +kernel

theorem fetch_reads : ∀ entry ∈ fetch.reads, entry = (.lds, 0) := by decide +kernel

theorem fetch_inside : 0 % fetch.size = 0 ∧ 0 + fetch.size ≤ Joint.access.ldsBytes := by
  simp [fetch, Pending.size, Joint.access]

theorem owner (c i : Fin 2) (k : Nat) (small : k < 4) :
    (plan c).globalOwner (4 * i.val + k) = some ((), i) := by
  match i with
  | 0 => simp [plan, small]
  | 1 => simp [plan]; omega

theorem ends (c i : Fin 2) (k : Nat) (small : k < 4) :
    (plan c).globalEnd (4 * i.val + k) = wordByte (number c) k := by
  match i with
  | 0 => simp [plan, Memory.put, small]
  | 1 => simp [plan, Memory.put, small]; intro h; omega

attribute [local irreducible] loaded in
theorem stores_next (c i : Fin 2) :
    (plan c).NextWith cells program Joint.access () i (point c i 5) (point c i 6) := by
  refine .plan (.vm (instr := .store 1 3 (.global 4 0)) (size := 1) (op := result c i) rfl rfl
    (by simp [point]) (results c i _) { allowed := ⟨?_, ?_, ?_⟩, reads := ?_, stores := ?_ })
  · intro entry member; simp [result, Pending.reads] at member
  · intro entry member
    obtain rfl : entry = (4 * i.val, number c) := by
      simpa [result, Pending.written, Pending.stores] using member
    refine ⟨by simp [result, Pending.size], fun k small => ?_⟩
    have small : k < 4 := small
    show 4 * i.val + k < 8
    omega
  · intro entry member; simp [result, Pending.written, Pending.stores] at member
  · intro entry member; simp [result, Pending.reads] at member
  · intro space entry member k small
    cases space with
    | lds => simp [result, Pending.stores] at member
    | global =>
      obtain rfl : entry = (4 * i.val, number c) := by simpa [result, Pending.stores] using member
      exact ⟨owner c i k small, ends c i k small⟩

theorem next (c i : Fin 2) (n : Nat) (less : n < 7) :
    (plan c).NextWith cells program Joint.access () i (point c i n) (point c i (n + 1)) := by
  match n with
  | 0 =>
    refine .share (op := share i) (queue := .lgkm) (size := 1) (instr := .store 1 2 (.lds 1 0))
      rfl rfl (by simp [point]) (shares i _) ⟨by simp [share, Pending.reads], ?_, ?_⟩ rfl ?_
    · intro entry member; simp [share, Pending.written, Pending.stores] at member
    · intro entry member
      obtain rfl : entry = (0, number i) := by simpa [share, Pending.written, Pending.stores] using member
      simp [share, Pending.size, Joint.access]
    · intro space entry member
      cases space with
      | global => simp [share, Pending.stores] at member
      | lds =>
        obtain rfl : entry = (0, number i) := by simpa [share, Pending.stores] using member
        refine .inr (.inr (.inr ⟨rfl, { address := 0 }, rfl, by simp [Joint.word], fun k small => ?_, ⟨rfl, rfl, i, rfl⟩, fun index found => ?_⟩))
        · have small : k < 4 := small
          simp [cells, point, small]
        · match index with
          | 0 => exact ⟨_, rfl⟩
          | index + 1 => simp [share, Pending.stores] at found
  | 1 => exact .plan (.wait (instr := .waitcnt none true) (size := 1) rfl rfl (quiet_share i) rfl)
  | 2 => exact .plan (.barrier (instr := .barrier) (size := 1) rfl rfl rfl rfl (by simp [point]))
  | 3 =>
    refine .plan (.lgkm (instr := .load 1 3 (.lds 1 0)) (size := 1) (op := fetch) rfl rfl
      (by simp [point]) (fetches i _) { allowed := ⟨?_, ?_, ?_⟩, reads := ?_, stores := ?_ })
    · intro entry member; obtain rfl := fetch_reads entry member; exact fetch_inside
    · intro entry member; simp [fetch, Pending.written, Pending.stores] at member
    · intro entry member; simp [fetch, Pending.written, Pending.stores] at member
    · intro entry member k _
      obtain rfl := fetch_reads entry member
      exact ⟨rfl, rfl⟩
    · intro space entry member; simp [fetch, Pending.stores] at member
  | 4 => exact .plan (.wait (instr := .waitcnt none true) (size := 1) rfl rfl quiet_fetch rfl)
  | 5 => exact stores_next c i
  | 6 => exact .plan (.exit (instr := .endpgm) (size := 1) rfl rfl (quiet_result c i) rfl)

theorem same_number (i j : Fin 2) : F32.SameNumber (number i) (number j) := by
  unfold F32.SameNumber; revert i j; decide +kernel

theorem valid (c : Fin 2) : (plan c).ValidWith cells program Joint.access start (path c) where
  waves_start _ _ := rfl
  points_start _ _ := rfl
  global_start := rfl
  lds_start _ := rfl
  next _ i n less := next c i n less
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
    · refine .inr ⟨(), ⟨byte / 4, by omega⟩, result c _, List.mem_cons_self,
        (4 * (byte / 4), number c), by simp [result, Pending.stores], ?_, ?_⟩
      · show 4 * (byte / 4) ≤ byte; omega
      · show byte < 4 * (byte / 4) + 4; omega
    · exact .inl (by simp [plan, Memory.put, small, show ¬byte < 4 by omega])
  lds_covered _ interval less byte := by
    obtain rfl : interval = 0 := by simpa [path] using less
    by_cases small : byte < 4
    · exact .inr ⟨0, 2, by simp [path], rfl, fun _ => rfl, share 0, by simp [path, point], (0, number 0),
        by simp [share, Pending.stores], Nat.zero_le _, by simpa [share, Pending.size] using small⟩
    · exact .inl (by simp [plan, Memory.put, small])
  joint_apart _ _ _ _ := rfl
  joint_within _ interval byte address joint := by
    simp only [cells] at joint
    split at joint
    · rename_i inside
      cases joint
      obtain ⟨rfl, small⟩ := inside
      exact ⟨.inl (Nat.le_refl 4), Nat.zero_le _, by omega, fun k small => by
        have small : k < 4 := small
        simp [cells, small]⟩
    · cases joint
  joint_same := by
    intro _ _ _ cell a b joint first second
    simp only [cells] at joint
    split at joint
    swap
    · cases joint
    cases joint
    obtain ⟨-, -, i, first⟩ := first 0 (by decide)
    obtain ⟨-, -, j, second⟩ := second 0 (by decide)
    have number := same_number i j
    rw [← first, ← second] at number
    exact Number.same_low.mpr number
  joint_unread _ i n le op member byte reads := by
    have le : n ≤ 7 := le
    match n with
    | 0 | 3 => simp [path, point] at member
    | 1 | 2 =>
      obtain rfl : op = share i := by simpa [path, point] using member
      simp [Pending.ReadsAt, share, Pending.reads] at reads
    | 4 | 5 | 6 | 7 => simp [cells, path, point]
  joint_lands _ i n less opens op member := by
    have less : n < 7 := less
    match n with
    | 2 => simp [path, point, Point.carried] at member
    | 0 | 1 | 3 | 4 | 5 | 6 => exact absurd rfl opens
  joint_covered _ interval less byte joint := by
    obtain rfl : interval = 0 := by simpa [path] using less
    have small : byte < 4 := by by_contra large; exact joint (by simp [cells, large])
    exact ⟨0, 2, by simp [path], rfl, fun _ => rfl, share 0, by simp [path, point], (0, number 0),
      by simp [share, Pending.stores], Nat.zero_le _, by simpa [share, Pending.size] using small⟩

/-- The store that lands last decides which word remains. -/
theorem family : Choices plan (fun _ => cells) path program Joint.access start where
  valid := valid
  adapts := fun _ _ _ _ _ _ _ _ ⟨_, mixed, _⟩ => mixed.elim
  joins c g interval value less _ values := by
    obtain rfl : interval = 0 := by simpa [path] using less
    obtain ⟨-, -, i, remains⟩ := values 0 { address := 0 } (by simp [cells])
    refine ⟨i, fun h s before => ?_, fun byte other => ?_, fun byte cell joint => ?_⟩
    · obtain rfl : s = 0 := Nat.le_zero.mp (before.resolve_left fun other => other rfl)
      rfl
    · have large : ¬byte < 4 := fun small => by simp [cells, small] at other
      simp [plan, Memory.put, large]
    · simp only [cells] at joint
      split at joint
      · rename_i inside
        cases joint
        have word : Joint.word { address := 0 } byte = 0 := by simp [Joint.word]; omega
        rw [word]
        change value 0 = number i at remains
        rw [remains]
        simp [plan, Memory.put, inside.2]
      · cases joint

/-- Both stores land, wave `last` second, and the rest runs on coherent memory. -/
def order (last : Fin 2) : List (Machine.Agent Unit 2) :=
  let first := 1 - last
  let each (i : Fin 2) : List (Machine.Agent Unit 2) :=
    [.issue () i, .lgkm () i 0, .issue () i, .issue () i, .vm () i, .issue () i]
  [.issue () 0, .issue () 1, .lgkm () first 0, .lgkm () last 0, .issue () 0, .issue () 1, .issue () 0,
    .issue () 1, .barrier ()] ++ each 0 ++ each 1

/-- A finished machine whose first two global words are `value`. -/
def leaves (value : Word) (m : Machine Unit 2) : Bool :=
  decide (∀ i, (m.wave () i).status = .done) && decide (m.global.read 0 = value) &&
    decide (m.global.read 4 = value)

theorem reaches (last : Fin 2) :
    ∃ m, Machine.Reachable program start m ∧ m.Finished ∧ m.global.read 0 = number last ∧
      m.global.read 4 = number last := by
  have run : (start.run? program (order last)).any (leaves (number last)) = true := by
    revert last; decide +kernel
  cases found : start.run? program (order last) with
  | none => rw [found] at run; cases run
  | some m =>
    rw [found] at run
    simp only [Option.any_some, leaves, Bool.and_eq_true, decide_eq_true_eq] at run
    exact ⟨m, (Machine.schedule_expected _ _ _ _ _ _ found).reachable, fun _ i => run.1.1 i, run.1.2, run.2⟩

end JointWord

open JointWord in
theorem joint_word_expected : JointWordExpected := by
  obtain ⟨bound, correct⟩ := choices_expected _ _ _ _ _ _ _ _ _ 7 (fun _ _ _ => Nat.le_refl _) family
  have holds (memory : Memory) (ends : ∃ c, (plan c).Outcome cells memory) :
      (fun memory => memory.read 0 = memory.read 4 ∧ F32.decode (memory.read 0) = .nan) memory := by
    obtain ⟨c, outcome⟩ := ends
    have final : memory = (plan c).globalEnd := funext fun byte => outcome.1 byte rfl
    rw [final]
    clear outcome final
    revert c
    decide +kernel
  refine ⟨program, Joint.access, start, ⟨bound, { correct with
    races := fun m r g i h j different a ha b hb space byte shared conflict => ?_
    result := fun m r finished => holds _ (correct.result m r finished)
    leaves := fun m r finished memory left => holds _ (correct.leaves m r finished memory left) }⟩, ?_, ?_⟩
  · rcases correct.races m r g i h j different a ha b hb space byte shared conflict with
      ⟨-, ⟨_, cell⟩, -⟩ | ⟨lds, _, ⟨_, _, _, joint, rfl⟩, same⟩
    · exact absurd rfl cell
    · simp only [cells] at joint
      split at joint
      · rename_i inside
        cases joint
        exact .inr ⟨lds, _, ⟨inside.2, rfl⟩, same⟩
      · cases joint
  · obtain ⟨m, reachable, a, ha, b, hb, first, second⟩ := Joint.reach (i := 0) (j := 1)
      (first := Joint.isWords [(0, number 0)]) (second := Joint.isWords [(0, number 1)])
      (program := program) (start := start) (schedule := [.issue () 0, .issue () 1]) (by decide +kernel)
    obtain rfl := Joint.of_isWords first
    obtain rfl := Joint.of_isWords second
    exact ⟨m, reachable, (), 0, (), 1, by simp, _, ha, _, hb, .lds, 0, fun _ => rfl,
      Joint.writes_word (by omega) (by omega), .inr (Joint.writes_word (by omega) (by omega)),
      by simp [Pending.isAtomic]⟩
  · intro value member
    rcases List.mem_cons.mp member with rfl | member
    · exact reaches 0
    · obtain rfl := List.mem_singleton.mp member
      exact reaches 1

end AMDGPU.Plan
