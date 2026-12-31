import AMDGPU.AITER.BwdPreprocessRows
import AMDGPU.Lowering.Contract.Launch

/-!
From the launch state to the start of `main`, for either firmware. Both targets compile the same
prologue, which loads the arguments when the firmware has not preloaded them.
-/

namespace AMDGPU.AITER.BwdPreprocess.Common

open StraightLine Lowering Lowering.Contract Source

/-- Loads the arguments when the firmware did not, then branches to `main`. -/
def prologue : List Step :=
  [ (.sload 2 2 0 0, 2),
    (.sload 8 4 0 8, 2),
    (.sload 4 12 0 40, 2),
    (.waitcnt none true, 1),
    (.branch 56, 1) ]

/-- What a wave executes before `main`. -/
def before : Firmware → List Step
  | .plain => prologue
  | .preloading => []

/-- The arguments as the 15 dwords that the kernel loads. -/
def argumentWords (a : Args) : List Word :=
  [a.out.extractLsb' 0 32, a.out.extractLsb' 32 32, a.dOut.extractLsb' 0 32,
    a.dOut.extractLsb' 32 32, a.delta.extractLsb' 0 32, a.delta.extractLsb' 32 32, a.strideOutB,
    a.strideOutH, a.strideOutM, a.strideDOutB, a.strideDOutH, a.strideDOutM, a.strideDeltaB,
    a.strideDeltaH, a.maxSeqlen]

theorem read_word {memory : Memory} {address : Nat} {w : Word}
    (bytes : ∀ k < 4, (memory (address + k)).toNat = w.toNat / 2 ^ (8 * k) % 2 ^ 8) :
    memory.read address = w :=
  read_of_bytes fun k lt => BitVec.eq_of_toNat_eq (by
    rw [bytes k lt, wordByte, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow])

theorem read_pointer {memory : Memory} {address : Nat} {p : BitVec 64}
    (bytes : ∀ k < 8, (memory (address + k)).toNat = p.toNat / 2 ^ (8 * k) % 2 ^ 8) :
    memory.read address = p.extractLsb' 0 32 ∧ memory.read (address + 4) = p.extractLsb' 32 32 := by
  constructor <;> refine read_word fun k lt => ?_
  · rw [bytes k (by omega), BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    interval_cases k <;> omega
  · rw [Nat.add_assoc, bytes (4 + k) (by omega), BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    interval_cases k <;> omega

theorem argument_words {a : Args} {kernarg : BitVec 64} {memory : Memory}
    (passed : a.Passed capturedKernargs kernarg memory) (k : Nat) (lt : k < 15) :
    memory.read (kernarg.toNat + 4 * k) = (argumentWords a)[k]'lt := by
  simp only [Args.Passed, Args.fields, capturedKernargs, List.zip_cons_cons, List.zip_nil_left,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at passed
  obtain ⟨out, dOut, delta, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := passed
  have out := read_pointer out
  have dOut := read_pointer dOut
  have delta := read_pointer delta
  interval_cases k
  · exact out.1
  · exact out.2
  · exact dOut.1
  · exact dOut.2
  · exact delta.1
  · exact delta.2
  · exact read_word h6
  · exact read_word h7
  · exact read_word h8
  · exact read_word h9
  · exact read_word h10
  · exact read_word h11
  · exact read_word h12
  · exact read_word h13
  · exact read_word h14

variable {grid : Grid} {a : Args} {kernarg : BitVec 64} {memory : Memory} {g : grid.Group}
  {i : Fin 8} {x : Point} {rowOf : Nat → Nat}

/-- `main` may start once the first 14 argument dwords are in `s2` to `s15`. -/
theorem ready_of_words (pre : CapturedPre a grid kernarg memory) (full : x.regs.Full)
    (interval : x.interval = 0) (pointer : x.regs.pair 0 = kernarg)
    (words : ∀ k < 14, x.regs.sgpr (2 + k) = memory.read (kernarg.toNat + 4 * k))
    (group_x : x.regs.sgpr 16 = BitVec.ofNat 32 g.1)
    (group_y : x.regs.sgpr 17 = BitVec.ofNat 32 g.2.1)
    (group_z : x.regs.sgpr 18 = BitVec.ofNat 32 g.2.2)
    (workitem : ∀ lane : Fin 64, (x.regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * i + lane)) :
    Ready a kernarg memory g i x := by
  have word (k : Nat) (lt : k < 14) := (words k lt).trans (argument_words pre.arguments k (by omega))
  exact {
    full, interval, pointer, group_x, group_y, group_z, workitem
    out := pair_of_halves (word 0 (by decide)) (word 1 (by decide))
    dOut := pair_of_halves (word 2 (by decide)) (word 3 (by decide))
    delta := pair_of_halves (word 4 (by decide)) (word 5 (by decide))
    strideOutB := word 6 (by decide)
    strideOutH := word 7 (by decide)
    strideOutM := word 8 (by decide)
    strideDOutB := word 9 (by decide)
    strideDOutH := word 10 (by decide)
    strideDOutM := word 11 (by decide)
    strideDeltaB := word 12 (by decide)
    strideDeltaH := word 13 (by decide)
    maxSeqlen := argument_words pre.arguments 14 (by decide) }

section

variable {start : Machine grid.Group 8} {firmware : Firmware}

/-- What the launch state of this dispatch says of wave `i` of workgroup `g`. -/
structure Launched (firmware : Firmware) (kernarg : BitVec 64) (memory : Memory) (g : grid.Group)
    (i : Fin 8) (w : Wave) : Prop where
  pc : w.pc = capturedAbi.firstPc 0 firmware
  running : w.status = .running
  idle : w.vm = [] ∧ w.lgkm = []
  exec : w.regs.Full
  kernarg_pointer : w.regs.pair 0 = kernarg
  preloaded : firmware = .preloading → ∀ k < 14,
    w.regs.sgpr (2 + k) = memory.read (kernarg.toNat + 4 * k)
  group_x : w.regs.sgpr 16 = BitVec.ofNat 32 g.1
  group_y : w.regs.sgpr 17 = BitVec.ofNat 32 g.2.1
  group_z : w.regs.sgpr 18 = BitVec.ofNat 32 g.2.2
  workitem : ∀ lane : Fin 64, (w.regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * i + lane)

theorem launched (starts : Starts capturedAbi firmware kernarg start) (g : grid.Group) (i : Fin 8) :
    Launched firmware kernarg start.global g i (start.wave g i) := by
  have launch := starts.wave g i
  have active (lane : Fin 64) : Dispatch.workItem i lane <
      (dispatch 8 grid kernarg start.global).groupSize.size := by
    show 64 * i.val + lane.val < 512 * 1 * 1
    omega
  exact {
    pc := launch.fresh.1
    running := launch.fresh.2.1
    idle := launch.fresh.2.2
    exec := by
      apply BitVec.eq_of_getLsbD_eq
      intro bit bound
      have on := launch.exec ⟨bit, bound⟩
      rw [decide_eq_true (active ⟨bit, bound⟩)] at on
      simp only [Regs.exec, Fin.getElem_fin, Vector.getElem_ofFn] at on
      rw [on, BitVec.getLsbD_allOnes, decide_eq_true bound]
    kernarg_pointer := by
      have low := launch.user 0 ((BitVec.ofNat 64 kernarg.toNat).extractLsb' 0 32)
        (by cases firmware <;> rfl)
      have high := launch.user 1 ((BitVec.ofNat 64 kernarg.toNat).extractLsb' 32 32)
        (by cases firmware <;> rfl)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at low high
      exact pair_of_halves low high
    preloaded := by
      rintro rfl k lt
      refine launch.user (2 + k) _ ?_
      interval_cases k <;> rfl
    group_x := launch.group 0 _ rfl
    group_y := launch.group 1 _ rfl
    group_z := launch.group 2 _ rfl
    workitem := fun lane => by
      rw [launch.item lane (active lane)]
      have bound : 64 * i.val + lane.val < 512 := by omega
      show BitVec.ofNat 32 ((64 * i.val + lane.val) % 512 + 0 + 0) = _
      rw [Nat.mod_eq_of_lt bound]
      rfl }

/-- The first point of a wave. -/
def launchPoint (firmware : Firmware) (start : Machine grid.Group 8) (g : grid.Group)
    (i : Fin 8) : Point where
  regs := (start.wave g i).regs
  pc := capturedAbi.firstPc 0 firmware

def prologueTrace (P : Plan grid.Group 8) (g : grid.Group) (x : Point) (full : x.regs.Full) :
    Trace grid.Group 8 where
  plan := P
  group := g
  first := x
  steps := prologue
  full := full
  keepsExec := by decide +kernel

theorem prologue_memory (pre : CapturedPre a grid kernarg start.global) (full : x.regs.Full)
    (pointer : x.regs.pair 0 = kernarg) {n : Nat} {step : Step} (found : prologue[n]? = some step) :
    MemoryValid (plan rowOf a start) (access 256 a grid kernarg) g i
      ((prologueTrace (plan rowOf a start) g x full).point n) step := by
  by_cases kind : step.1.isMemory = true
  case neg => exact fun h => absurd h kind
  have places : ∀ n < prologue.length, (prologue[n]?.any fun step => step.1.isMemory) = true →
      n ∈ [0, 1, 2] := by decide +kernel
  have place := places n (List.getElem?_eq_some_iff.mp found).1 (by simp [found, kind])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  have base (n : Nat) (h : n ∈ [0, 1, 2]) :
      (prologueTrace (plan rowOf a start) g x full).q n 0 = kernarg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> try straight_line_frame
    all_goals exact pointer
  rcases place with rfl | rfl | rfl <;> cases Option.some.inj found
  all_goals
    refine (prologueTrace (plan rowOf a start) g x full).sload_valid fun k lt => ?_
    rw [base _ (by decide)]
  · exact readable_kernarg pre g _ (k := k) (by omega)
  · exact (show kernarg.toNat + 8 + 4 * k = kernarg.toNat + 4 * (2 + k) by omega) ▸
      readable_kernarg pre g _ (by omega)
  · exact (show kernarg.toNat + 40 + 4 * k = kernarg.toNat + 4 * (10 + k) by omega) ▸
      readable_kernarg pre g _ (by omega)

/-- The prologue leaves the words that the firmware would have preloaded. -/
theorem prologue_words {P : Plan grid.Group 8} (full : x.regs.Full)
    (pointer : x.regs.pair 0 = kernarg) (k : Nat) (lt : k < 14) :
    (prologueTrace P g x full).s 5 (2 + k) = P.globalStart.read (kernarg.toNat + 4 * k) := by
  have pointer : (prologueTrace P g x full).q 0 0 = kernarg := pointer
  interval_cases k <;> (straight_line [pointer]; rfl)

/-- Where `main` starts. -/
noncomputable def mainStart (rowOf : Nat → Nat) (a : Args) (firmware : Firmware)
    (start : Machine grid.Group 8) (g : grid.Group) (i : Fin 8) : Point :=
  pointAt (plan rowOf a start) g (before firmware) (launchPoint firmware start g i)
    (before firmware).length

theorem main_ready (starts : Starts capturedAbi firmware kernarg start)
    (pre : CapturedPre a grid kernarg start.global) (g : grid.Group) (i : Fin 8) :
    Ready a kernarg (plan rowOf a start).globalStart g i (mainStart rowOf a firmware start g i) := by
  have launch := launched starts g i
  have full : (launchPoint firmware start g i).regs.Full := launch.exec
  cases firmware with
  | preloading =>
    refine ready_of_words pre full rfl launch.kernarg_pointer (fun k lt => ?_) launch.group_x
      launch.group_y launch.group_z launch.workitem
    exact launch.preloaded rfl k lt
  | plain =>
    have ready := prologue_words (kernarg := kernarg) (P := plan rowOf a start) (g := g) full
      launch.kernarg_pointer
    let T := prologueTrace (plan rowOf a start) g (launchPoint .plain start g i) full
    have same_s (reg : SReg) (h : quiet (·.definedS.contains reg) prologue 0 5 = true) :
        T.s 5 reg = (start.wave g i).regs.sgpr reg := T.s_frame reg h
    refine ready_of_words pre (T.full_at 5) ?_ ?_ ready ?_ ?_ ?_ ?_
    · exact T.interval_frame (k := 0) (n := 5) rfl
    · exact (T.q_frame 0 (k := 0) (n := 5) rfl).trans launch.kernarg_pointer
    · exact (same_s 16 rfl).trans launch.group_x
    · exact (same_s 17 rfl).trans launch.group_y
    · exact (same_s 18 rfl).trans launch.group_z
    · intro lane
      exact (T.v_frame 0 lane (k := 0) (n := 5) rfl).trans (launch.workitem lane)

end

end AMDGPU.AITER.BwdPreprocess.Common
