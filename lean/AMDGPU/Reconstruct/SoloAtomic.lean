import AMDGPU.Reconstruct.ChoicesCases
import AMDGPU.Reconstruct.Refute
import AMDGPU.Reconstruct.SoloAtomicSpec
import AMDGPU.Reconstruct.WideAtomic

/-! 64-bit atomic operations in a plan, and two programs that issue them. The programs are test inputs of
the verifier and correspond to no kernel. -/

namespace AMDGPU.Plan

theorem byte_of_read64 {a b : Memory} {address : Nat} (same : a.read64 address = b.read64 address) :
    ∀ k < 8, a (address + k) = b (address + k) := by
  have low : a.read address = b.read address := by
    have := congrArg (BitVec.extractLsb' 0 32) same
    simpa only [Memory.read64, BitVec.extractLsb'_append_eq_right] using this
  have high : a.read (address + 4) = b.read (address + 4) := by
    have := congrArg (BitVec.extractLsb' 32 32) same
    simpa only [Memory.read64, BitVec.extractLsb'_append_eq_left] using this
  intro k small
  by_cases lower : k < 4
  · rw [← Memory.wordByte_read a address k lower, low, Memory.wordByte_read b address k lower]
  · have bytes := congrArg (wordByte · (k - 4)) high
    simp only [Memory.wordByte_read _ _ _ (show k - 4 < 4 by omega)] at bytes
    rwa [show address + 4 + (k - 4) = address + k by omega] at bytes

theorem atomic_next_expected : AtomicNextExpected := by
  intro Group waves P C program access g i x op first data compare address location queue size instr Cell
    active fetch clear located space queued counted turns inside apart solo
  let atomic := wideAtomicOf x.regs location op (some first) data compare
  have effect := wideAtomic_effect located queued op (some first) data compare (x.pc + size)
  have cell : ∀ {lane place}, atomic.address? lane = some place → Cell lane place := fun found =>
    Option.ite_none_right_eq_some.mp found
  have found_of : ∀ {lane place}, Cell lane place → atomic.address? lane = some place := fun found =>
    (ite_eq_left found.1).trans found.2
  have written : ∀ target, ∀ entry ∈ (Pending.lanewise atomic).written target,
      target = .global ∧ ∃ lane, Cell lane entry.1 := by
    intro target entry member
    simp only [Pending.written] at member
    split at member
    · rename_i same
      obtain ⟨lane, _, member⟩ := List.mem_filterMap.mp member
      obtain ⟨place, found, rfl⟩ := Option.map_eq_some_iff.mp member
      exact ⟨same.symm.trans space, lane, cell found⟩
    · cases member
  refine ⟨_, .atomic (op := atomic) active fetch clear effect ⟨fun entry member => ?_,
    fun entry member => ?_, fun entry member => ?_⟩ ⟨turns, space, ?_, ?_⟩ counted, by cases queue <;> rfl, ?_⟩
  · obtain ⟨lane, _, member⟩ := List.mem_filterMap.mp member
    obtain ⟨place, found, rfl⟩ := Option.map_eq_some_iff.mp member
    have := inside lane place (cell found)
    refine ⟨this.1, ?_⟩
    rw [show atomic.space = .global from space]
    exact fun k small => (this.2 k small).1
  · obtain ⟨-, lane, found⟩ := written _ entry member
    have := inside lane _ found
    exact ⟨this.1, fun k small => (this.2 k small).2⟩
  · cases (written _ entry member).1
  · intro a b p q different one two
    have := (inside a p (cell one)).1
    have := (inside b q (cell two)).1
    have : p ≠ q := fun same => different (apart a b q (same ▸ cell one) (cell two))
    change p + 8 ≤ q ∨ q + 8 ≤ p
    omega
  · intro lane place found k small
    have here := cell found
    have turn := Machine.wide_turn (op := op) (dst := some first) (data := data) (compare := compare)
      (location := location) lane here.1 P.globalStart
    unfold Machine.WideTurn at turn
    rw [here.2] at turn
    have small : k < 8 := small
    obtain ⟨own, value⟩ := solo lane place here
    have same : (atomic.step P.globalStart lane).1.read64 place = _ := turn.1
    have bytes := byte_of_read64 (value.trans same.symm) k small
    exact ⟨own k small, bytes⟩
  · intro lane place here
    have found := found_of here
    have low : (atomic.step P.globalStart lane).2 = P.globalStart.read place := by
      simp only [Atomic.step, found]
      split <;> rfl
    have high : atomic.upper P.globalStart lane = P.globalStart.read (place + 4) := by
      simp only [Atomic.upper, found]
      rfl
    have on : x.regs.exec[lane.val] = true := here.1
    change ((x.regs.set (.v first x.regs.exec (Vector.ofFn fun lane =>
      (atomic.step P.globalStart lane).2))).set (.v (first + 1) x.regs.exec (Vector.ofFn fun lane =>
        atomic.upper P.globalStart lane))).pairAt first lane = _
    simp [Regs.pairAt, Regs.set, mergeLanes, on, low, high, Memory.read64]

namespace SoloAtomic

/-- Lanes 0 and 1 are active. Registers 1 and 2 hold the address of the cell, 4 and 5 the data, 8 and 9
the value to replace, and 12 and 13 the address of the result. -/
def regs (i : Fin 2) : Regs where
  sgpr index := if index = execReg then 3 else 0
  vgpr index := if index = 1 then Vector.ofFn fun lane => BitVec.ofNat 32 (16 * i.val + 8 * lane.val)
    else if index = 4 then Vector.replicate 64 1
    else if index = 8 then Vector.replicate 64 0xffffffff
    else if index = 12 then Vector.ofFn fun lane => BitVec.ofNat 32 (32 + 16 * i.val + 8 * lane.val)
    else Vector.replicate 64 0
  scc := false

def code (op : WideAtomicOp) : List Instr :=
  [.wideAtomic op (some 10) (.global 1 0) 4 8, .waitcnt (some 0) false, .store 2 10 (.global 12 0),
    .endpgm]

def program (op : WideAtomicOp) : Program := fun pc => (code op)[pc]?.map (·, 1)

def access : Access := ⟨(· < 32), (· < 64), 0⟩

def zero : Memory := fun _ => 0

/-- The two words of each cell. -/
def cellWords (base : Nat) (value : Nat → Word × Word) : List (Nat × Word) :=
  (List.range 4).flatMap fun c => [(base + 8 * c, (value c).1), (base + 8 * c + 4, (value c).2)]

def old (c : Nat) : Word × Word := (0xffffffff, BitVec.ofNat 32 c)

def new (op : WideAtomicOp) (c : Nat) : Word × Word :=
  match op with
  | .add | .addF64 _ => (0, BitVec.ofNat 32 (c + 1))
  | .cmpswap => if c = 0 then (1, 0) else old c
  | .sub | .xor => (0xfffffffe, BitVec.ofNat 32 c)
  | .smax | .umax | .or => old c
  | .swap | .smin | .umin | .and | .dec => (1, 0)
  | .inc => (0, 0)

def input : Memory := zero.put 4 (cellWords 0 old)

def output (op : WideAtomicOp) : Memory := (input.put 4 (cellWords 0 (new op))).put 4 (cellWords 32 old)

def start : Machine Unit 2 where
  global := input
  lds _ := zero
  wave _ i := { regs := regs i, pc := 0 }

/-- Where the lanes find their cells. -/
def location (i : Fin 2) : Location :=
  { space := .global, queue := some .vm
    offsets := Vector.ofFn fun lane =>
      (((regs i).vgpr 2)[lane] ++ ((regs i).vgpr 1)[lane] + BitVec.ofInt 64 0).toNat }

def atomic (op : WideAtomicOp) (i : Fin 2) : Atomic :=
  wideAtomicOf (regs i) (location i) op (some 10) 4 8

def update (op : WideAtomicOp) (i : Fin 2) : Pending := .lanewise (atomic op i)

def loaded (op : WideAtomicOp) (i : Fin 2) : Regs :=
  (regs i).setAll ((atomic op i).results fun _ => input)

def wrote (i : Fin 2) : List (Nat × Word) :=
  [(32 + 16 * i.val, 0xffffffff), (32 + 16 * i.val + 4, BitVec.ofNat 32 (2 * i.val)),
    (32 + 16 * i.val + 8, 0xffffffff),
    (32 + 16 * i.val + 12, BitVec.ofNat 32 (2 * i.val + 1))]

def result (i : Fin 2) : Pending := .store .global (wrote i) 2

def owner (byte : Nat) : Option (Unit × Fin 2) :=
  if byte < 16 then some ((), 0) else if byte < 32 then some ((), 1) else none

def plan (op : WideAtomicOp) : Plan Unit 2 where
  globalStart := input
  globalEnd := output op
  ldsAt _ _ := zero
  globalOwner byte := if byte < 32 then none else owner (byte - 32)
  ldsOwner _ _ _ := none

theorem plan_start (op : WideAtomicOp) : (plan op).globalStart = input := rfl

theorem plan_end (op : WideAtomicOp) : (plan op).globalEnd = output op := rfl

def cells : Cells Unit 2 where
  solo := owner
  turns := True

def point (op : WideAtomicOp) (i : Fin 2) : Nat → Point
  | 0 => { regs := regs i, pc := 0 }
  | 1 => { regs := loaded op i, pc := 1, vm := [update op i], issued := [update op i]
           recent := [update op i] }
  | 2 => { regs := loaded op i, pc := 2, issued := [update op i], recent := [update op i] }
  | 3 => { regs := loaded op i, pc := 3, vm := [result i], issued := [result i, update op i]
           recent := [result i, update op i] }
  | _ => { regs := loaded op i, pc := 3, issued := [result i, update op i]
           recent := [result i, update op i], finished := true }

def path (op : WideAtomicOp) : Path Unit 2 where
  point _ := point op
  length _ _ := 4
  barriers _ := 0

theorem updates (op : WideAtomicOp) (i : Fin 2) (next : Nat) :
    Instr.effect (.wideAtomic op (some 10) (.global 1 0) 4 8) (regs i) next =
      .memory .vm (update op i) :=
  wideAtomic_effect (location := location i) rfl rfl op (some 10) 4 8 next

theorem results (op : WideAtomicOp) (i : Fin 2) (next : Nat) :
    Instr.effect (.store 2 10 (.global 12 0)) (loaded op i) next = .memory .vm (result i) := by
  refine congrArg (fun writes => Effect.memory .vm (.store .global writes 2)) ?_
  revert i
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _) <;> decide +kernel

theorem quiet : ∀ (i : Fin 2), (∀ op, (update op i).hazard (.waitcnt (some 0) false) = false) ∧
    (result i).hazard .endpgm = false := by
  refine fun i => ⟨fun op => ?_, ?_⟩
  · rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _) <;> revert i <;> decide +kernel
  · revert i; decide +kernel

/-- The cells of a wave. -/
theorem places (op : WideAtomicOp) : ∀ (i : Fin 2) (lane : Fin 64), (atomic op i).address? lane =
    if lane.val < 2 then some (16 * i.val + 8 * lane.val) else none := by
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _) <;> decide +kernel

theorem place_of {op : WideAtomicOp} {i : Fin 2} {lane : Fin 64} {place : Nat}
    (found : (atomic op i).address? lane = some place) :
    lane.val < 2 ∧ place = 16 * i.val + 8 * lane.val := by
  rw [places, Option.ite_none_right_eq_some] at found
  exact ⟨found.1, (Option.some.inj found.2).symm⟩

theorem update_reads {op : WideAtomicOp} {i : Fin 2} {entry : Space × Nat}
    (member : entry ∈ (update op i).reads) :
    ∃ lane < 2, entry = (.global, 16 * i.val + 8 * lane) := by
  obtain ⟨lane, _, member⟩ := List.mem_filterMap.mp member
  obtain ⟨place, found, rfl⟩ := Option.map_eq_some_iff.mp member
  obtain ⟨small, rfl⟩ := place_of found
  exact ⟨lane, small, rfl⟩

theorem update_writes {op : WideAtomicOp} {i : Fin 2} {entry : Nat × Word}
    (member : entry ∈ (update op i).written .global) :
    ∃ lane < 2, entry.1 = 16 * i.val + 8 * lane := by
  obtain ⟨lane, _, member⟩ := List.mem_filterMap.mp member
  obtain ⟨place, found, rfl⟩ := Option.map_eq_some_iff.mp member
  obtain ⟨small, rfl⟩ := place_of found
  exact ⟨lane, small, rfl⟩

theorem owner_cell {i : Fin 2} {byte : Nat} (low : 16 * i.val ≤ byte) (high : byte < 16 * i.val + 16) :
    owner byte = some ((), i) := by
  unfold owner
  rcases i with ⟨_ | _ | _, small⟩
  · exact ite_eq_left (by simpa using high)
  · exact (ite_eq_right (by simp at low; omega)).trans (ite_eq_left (by simp at high; omega))
  · omega

theorem end_cells (op : WideAtomicOp) : ∀ (i : Fin 2) (lane : Fin 64), lane.val < 2 → ∀ k < 8,
    output op (16 * i.val + 8 * lane.val + k) =
      ((atomic op i).step input lane).1 (16 * i.val + 8 * lane.val + k) := by
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _) <;> decide +kernel

theorem stored_own (op : WideAtomicOp) : ∀ (i : Fin 2), ∀ entry ∈ wrote i,
    32 + 16 * i.val ≤ entry.1 ∧ entry.1 + 4 ≤ 48 + 16 * i.val ∧ entry.1 % 4 = 0 ∧
      ∀ k < 4, output op (entry.1 + k) = wordByte entry.2 k := by
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _) <;> decide +kernel

theorem next (op : WideAtomicOp) (i : Fin 2) (n : Nat) (less : n < 4) :
    (plan op).NextWith cells (program op) access () i (point op i n) (point op i (n + 1)) := by
  match n with
  | 0 =>
    refine .atomic (instr := .wideAtomic op (some 10) (.global 1 0) 4 8) (size := 1) (queue := .vm)
      (x := point op i 0) (op := atomic op i) rfl rfl (by simp [point]) (updates op i 1)
      ⟨fun entry member => ?_, fun entry member => ?_, fun entry member => (by cases member)⟩
      ⟨trivial, rfl, ?_, ?_⟩
    · obtain ⟨lane, small, rfl⟩ := update_reads member
      refine ⟨show (16 * i.val + 8 * lane) % 8 = 0 by omega,
        fun k small => show 16 * i.val + 8 * lane + k < 32 from ?_⟩
      have : k < 8 := small
      omega
    · obtain ⟨lane, small, same⟩ := update_writes member
      rw [same]
      refine ⟨show (16 * i.val + 8 * lane) % 8 = 0 by omega,
        fun k small => show 16 * i.val + 8 * lane + k < 64 from ?_⟩
      have : k < 8 := small
      omega
    · intro a b p q different one two
      obtain ⟨_, rfl⟩ := place_of one
      obtain ⟨_, rfl⟩ := place_of two
      have : a.val ≠ b.val := fun same => different (Fin.ext same)
      change _ + 8 ≤ _ ∨ _ + 8 ≤ _
      omega
    · intro lane place found k small
      obtain ⟨inside, rfl⟩ := place_of found
      have small : k < 8 := small
      have value := end_cells op i lane inside k small
      refine ⟨owner_cell (by omega) (by omega), ?_⟩
      rw [plan_start, plan_end]
      exact value
  | 1 =>
    exact .plan (.wait (instr := .waitcnt (some 0) false) (size := 1) rfl rfl
      (fun old member => by
        obtain rfl : old = update op i := by simpa [point] using member
        exact (quiet i).1 op) rfl)
  | 2 =>
    refine .plan (.vm (instr := .store 2 10 (.global 12 0)) (size := 1) (op := result i) rfl rfl
      (by simp [point]) (results op i _) ⟨⟨by simp [result, Pending.reads], fun entry member => ?_,
        fun entry member => (by cases member)⟩, by simp [result, Pending.reads],
        fun space entry member k small => ?_, rfl⟩)
    · obtain ⟨low, high, aligned, -⟩ := stored_own op i entry member
      refine ⟨aligned, fun k small => show entry.1 + k < 64 from ?_⟩
      have : k < 4 := small
      omega
    · cases space with
      | lds => cases member
      | global =>
        obtain ⟨low, high, -, bytes⟩ := stored_own op i entry member
        have small : k < 4 := small
        exact ⟨(ite_eq_right (by omega)).trans (owner_cell (by omega) (by omega)), bytes k small⟩
  | 3 =>
    exact .plan (.exit (instr := .endpgm) (size := 1) rfl rfl (fun old member => by
      obtain rfl : old = result i := by simpa [point] using member
      exact (quiet i).2) rfl)

theorem owner_some {byte : Nat} (small : byte < 32) :
    ∃ i : Fin 2, 16 * i.val ≤ byte ∧ byte < 16 * i.val + 16 := by
  by_cases low : byte < 16
  · exact ⟨0, by simp, by simpa using low⟩
  · exact ⟨1, by simp; omega, by simp; omega⟩

theorem solo_small {byte : Nat} (solo : owner byte ≠ none) : byte < 32 := by
  by_contra large
  exact solo ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))

theorem covered_words : ∀ (i : Fin 2) (k : Fin 16), ∃ entry ∈ wrote i,
    entry.1 ≤ 32 + 16 * i.val + k.val ∧ 32 + 16 * i.val + k.val < entry.1 + 4 := by decide +kernel

theorem above (op : WideAtomicOp) {byte : Nat} (high : 64 ≤ byte) : output op byte = input byte := by
  unfold output
  rw [Memory.put_apart, Memory.put_apart]
  all_goals
    intro entry member
    simp only [cellWords, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at member
    obtain ⟨c, small, rfl | rfl⟩ := member <;> dsimp only <;> omega

theorem valid (op : WideAtomicOp) :
    (plan op).ValidWith cells (program op) access start (path op) where
  waves_start _ _ := rfl
  points_start _ _ := rfl
  global_start := rfl
  lds_start _ := rfl
  next _ i n less := next op i n less
  finished _ _ := rfl
  barriers _ _ := Nat.le_refl _
  stale_start _ _ _ _ h := h
  reads_apart _ i old issued byte reads := by
    rcases (show old = result i ∨ old = update op i by simpa [path, point] using issued)
      with rfl | rfl
    · obtain ⟨_, never, _⟩ := reads
      cases never
    · exact .inr rfl
  stores_apart _ _ _ _ _ _ := rfl
  cells_apart _ shared := absurd rfl shared
  solo_apart byte solo := ⟨ite_eq_left (solo_small solo), rfl, rfl⟩
  solo_once _ _ i n less old issued byte solo writes earlier member := by
    have less : n < 4 := less
    match n with
    | 0 => simp [path, point] at member
    | 1 | 3 => simp [path, point] at issued
    | 2 =>
      obtain rfl : old = result i := by simpa [path, point, eq_comm] using issued
      obtain ⟨entry, member, low, _⟩ := writes
      have := (stored_own op i entry member).1
      have := solo_small solo
      omega
  solo_covered byte solo := by
    obtain ⟨i, low, high⟩ := owner_some (solo_small solo)
    let lane : Fin 64 := ⟨(byte - 16 * i.val) / 8, by omega⟩
    have small : lane.val < 2 := by change (byte - 16 * i.val) / 8 < 2; omega
    refine .inr ⟨(), i, update op i, by simp [path, point], (16 * i.val + 8 * lane.val,
      BitVec.ofNat 32 lane), List.mem_filterMap.mpr ⟨lane, List.mem_finRange _, ?_⟩, ?_, ?_⟩
    · rw [show (atomic op i).address? lane = some _ from (places op i lane).trans (ite_eq_left small)]
      rfl
    · change 16 * i.val + 8 * ((byte - 16 * i.val) / 8) ≤ byte
      omega
    · change byte < 16 * i.val + 8 * ((byte - 16 * i.val) / 8) + 8
      omega
  cells_covered _ shared := absurd rfl shared
  sums _ _ _ sum := by cases sum
  global_covered byte single := by
    have away : ¬byte < 32 := fun small => by
      obtain ⟨i, low, high⟩ := owner_some small
      have none : owner byte = none := single.2.2
      rw [owner_cell low high] at none
      cases none
    rcases Nat.lt_or_ge byte 64 with small | high
    · obtain ⟨i, low, high⟩ := owner_some (show byte - 32 < 32 by omega)
      obtain ⟨entry, member, below, over⟩ := covered_words i ⟨byte - 32 - 16 * i.val, by omega⟩
      dsimp only at below over
      exact .inr ⟨(), i, result i, by simp [path, point], entry, member, by omega,
        show byte < entry.1 + 4 by omega⟩
    · exact .inl (above op high)
  lds_covered _ interval less := absurd less (Nat.not_lt_zero _)

/-! ### Two lanes on one cell -/

/-- Lane `l` replaces 0 by `l + 1`, both in the cell at address 0. -/
def sharedRegs : Regs where
  sgpr index := if index = execReg then 3 else 0
  vgpr index := if index = 4 then Vector.ofFn fun lane => BitVec.ofNat 32 (lane.val + 1)
    else Vector.replicate 64 0
  scc := false

def shared : Program := fun pc =>
  [Instr.wideAtomic .cmpswap none (.global 1 0) 4 8, .waitcnt (some 0) false, .endpgm][pc]?.map (·, 1)

def sharedStart : Machine Unit 1 where
  global := zero
  lds _ := zero
  wave _ _ := { regs := sharedRegs, pc := 0 }

def sharedLocation : Location :=
  { space := .global, queue := some .vm
    offsets := Vector.ofFn fun lane =>
      ((sharedRegs.vgpr 2)[lane] ++ (sharedRegs.vgpr 1)[lane] + BitVec.ofInt 64 0).toNat }

def sharedAtomic : Atomic := wideAtomicOf sharedRegs sharedLocation .cmpswap none 4 8

/-- The operation is outstanding. -/
def sharedIssued : Machine Unit 1 :=
  sharedStart.setWave () 0 { regs := sharedRegs, pc := 1, vm := [.lanewise sharedAtomic] }

def turnOrder (swapped : Bool) : List (Fin 64) := if swapped then [1, 0] else [0, 1]

/-- Both lanes take their turn. -/
def sharedResult (swapped : Bool) : Completion where
  views _ lane := sharedAtomic.run zero ((turnOrder swapped).takeWhile (· ≠ lane))
  order space := match space with
    | .global => (turnOrder swapped).map fun lane => (0, BitVec.ofNat 32 lane)
    | .lds => []
  base := zero

def sharedMiddle (swapped : Bool) : Machine Unit 1 :=
  sharedIssued.complete () 0 (.lanewise sharedAtomic) { regs := sharedRegs, pc := 1 }
    (sharedResult swapped)

theorem shared_middle (swapped : Bool) :
    Machine.Reachable shared sharedStart (sharedMiddle swapped) := by
  have issue : Machine.Issue shared (sharedStart.wave () 0)
      { regs := sharedRegs, pc := 1, vm := [.lanewise sharedAtomic] } :=
    .memory (w := sharedStart.wave () 0) (instr := .wideAtomic .cmpswap none (.global 1 0) 4 8)
      (size := 1) (queue := .vm) (op := .lanewise sharedAtomic) rfl rfl
      (wideAtomic_effect (location := sharedLocation) rfl rfl .cmpswap none 4 8 1)
  refine .step (.step .start (.issue () 0 issue)) (.completeVm () 0 (rest := []) rfl
    { views := fun plain => absurd rfl (plain sharedAtomic), turns := ?_, base := fun _ => .inl rfl, order := fun space => ?_ })
  · rintro atomic same _ lane
    cases same
    change sharedAtomic.run zero _ = sharedAtomic.run zero _
    rw [show lanesOf ((sharedResult swapped).order (Pending.lanewise sharedAtomic).space) = turnOrder swapped by
      cases swapped <;> decide +kernel]
  · cases space with
    | lds => exact .refl _
    | global =>
      have written : (Pending.lanewise sharedAtomic).written .global =
        [(0, 0), (0, 1)] := by decide +kernel
      change List.Perm _ ((Pending.lanewise sharedAtomic).written .global)
      rw [written]
      cases swapped <;> decide +kernel

/-- Lane 0 leaves 1 if it goes first, and lane 1 leaves 2. -/
theorem shared_final (swapped : Bool) : ∃ m, Machine.Reachable shared sharedStart m ∧ m.Finished ∧
    m.global.read64 0 = if swapped then 2 else 1 := by
  have run : ((sharedMiddle swapped).run? shared [.issue () 0, .issue () 0]).any (fun m =>
      decide (∀ i, (m.wave () i).status = .done) &&
        decide (m.global.read64 0 = if swapped then 2 else 1)) = true := by
    cases swapped <;> decide +kernel
  cases found : (sharedMiddle swapped).run? shared [.issue () 0, .issue () 0] with
  | none => rw [found] at run; cases run
  | some m =>
    rw [found] at run
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at run
    exact ⟨m, (shared_middle swapped).trans (Machine.schedule_expected _ _ _ _ _ _ found).reachable,
      fun _ => run.1, run.2⟩

end SoloAtomic

open SoloAtomic in
theorem solo_atomic_expected : SoloAtomicExpected := by
  intro op
  obtain ⟨bound, correct⟩ := single_result_expected Unit Unit 2 _ _ _ _ _ _ 4 (output op)
    (fun _ _ _ => Nat.le_refl _) (one_choice_expected _ _ _ _ _ _ _ _ (fun _ _ _ => id)
      (fun _ _ _ => rfl) (valid op)) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl)
  exact ⟨program op, access, start, output op, rfl, ⟨bound, correct⟩, by
    rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _) <;> decide +kernel⟩

open SoloAtomic in
theorem shared_atomic_expected : SharedAtomicExpected := by
  refine ⟨shared, ⟨(· < 8), (· < 8), 0⟩, sharedStart, rfl, ?_, fun ⟨final, _, correct⟩ => ?_⟩
  · rintro value (rfl | rfl)
    · exact shared_final false
    · exact shared_final true
  · obtain ⟨one, reached, finished, first⟩ := shared_final false
    obtain ⟨two, reached', finished', second⟩ := shared_final true
    rw [correct.result one reached finished] at first
    rw [correct.result two reached' finished', first] at second
    exact absurd second (by decide)

end AMDGPU.Plan
