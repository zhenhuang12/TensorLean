import AMDGPU.AITER.BwdPreprocessArgs
import AMDGPU.AITER.BwdPreprocessPhases
import AMDGPU.AITER.BwdPreprocessSource
import AMDGPU.Lowering.Contract.Launch
import AMDGPU.Reconstruct.Refute

/-!
When 16 does not divide every stride, Triton reduces a row in two stages with LDS between them, and
every wave that holds a lane of the row stores the partial sums of the second stage. Two waves of one
workgroup then store the same LDS words between the same two barriers. `Machine.Race` counts that as a
race whatever the values are, and `Correct` excludes races, so no launch statement built on
them holds for these code objects. The PTX race statement accepts such a pair if both stores have the
same value (`BenignSharedOverlap`, `Reconstruct/DlfDrf/Summary.lean`).
-/

namespace AMDGPU.AITER.BwdPreprocess

open AMDGPU.Lowering (Firmware)

/-- On either firmware some launch that meets the preconditions, with an active row, reaches a state
in which two waves of one workgroup have stores to one LDS byte outstanding. -/
def WavesShareStore (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (num_warps shared : Nat) : Prop :=
  ∃ entries abi, Decode.codeInMode target abi.mode words = .ok entries ∧ launchAbi descriptor shared = .ok abi ∧
    ∀ firmware : Firmware,
      ∃ (grid : Grid) (a : Args) (kernarg : BitVec 64) (start : Machine grid.Group num_warps),
        (dispatch num_warps grid kernarg start.global).Legal abi ∧
        Starts abi firmware kernarg start ∧ Pre kernargs a grid kernarg start.global ∧
        (∃ t : Row grid, a.Active t) ∧
        ∃ m, Machine.Reachable (Decode.program entries) start m ∧
          ∃ g i j, i ≠ j ∧ ∃ x ∈ (m.wave g i).outstanding, ∃ y ∈ (m.wave g j).outstanding,
            ∃ byte, x.StoresAt .lds byte ∧ y.StoresAt .lds byte

/-- Such a code object does not satisfy `Correct`. -/
def SharedStoreRefutes : Prop :=
  ∀ (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (num_warps shared : Nat), WavesShareStore target words descriptor kernargs num_warps shared →
    ¬Correct target words descriptor kernargs num_warps shared

namespace SharedStore

open Lowering Lowering.Contract

theorem written_of_stores {op : Pending} {space : Space} {byte : Nat}
    (stores : op.StoresAt space byte) : op.WritesAt space byte ∧ op.isAtomic = false := by
  obtain ⟨entry, member, inside⟩ := stores
  cases op <;> first | exact ⟨⟨entry, member, inside⟩, rfl⟩ | cases member

theorem _root_.AMDGPU.AITER.BwdPreprocess.shared_store_refutes : SharedStoreRefutes := by
  rintro target words descriptor kernargs num_warps shared ⟨entries, abi, decoded, launch, shares⟩
    ⟨entries', abi', decoded', launch', _, correct⟩
  cases launch.symm.trans launch'
  cases decoded.symm.trans decoded'
  obtain ⟨grid, a, kernarg, start, _, starts, pre, _, m, reachable, g, i, j, different, x, hx, y, hy,
    byte, storesX, storesY⟩ := shares .plain
  obtain ⟨_, right⟩ := (correct .plain).2.2 grid a kernarg start starts pre
  refine (right.correct.races m reachable g i g j (fun same => different (Prod.mk.inj same).2) x hx y hy .lds byte
    (fun _ => rfl) ⟨(written_of_stores storesX).1, .inr (written_of_stores storesY).1,
      fun both => absurd both.1 (by simp [(written_of_stores storesX).2])⟩).elim (·.2.1)
        fun ⟨_, _, listed, _⟩ => listed

/-! ### One launch of one workgroup with 16 rows -/

def grid : Grid := { x := 1, y := 1, z := 1 }

/-- Strides that 16 does not divide. -/
def args : Args where
  out := 0x10000
  dOut := 0x20000
  delta := 0x30000
  strideOutB := 136
  strideOutH := 136
  strideOutM := 136
  strideDOutB := 136
  strideDOutH := 136
  strideDOutM := 136
  strideDeltaB := 16
  strideDeltaH := 16
  maxSeqlen := 16

def kernarg : BitVec 64 := 0x1000

/-- The arguments, and zero everywhere else. -/
def memory : Memory := fun byte =>
  if 0x1000 ≤ byte then
    wordByte ((Common.argumentWords args).getD ((byte - 0x1000) / 4) 0) (byte % 4) else 0

def abi (shared : Nat) : Abi := { capturedAbi with ldsBytes := shared }

def start (shared : Nat) (firmware : Firmware) : Machine grid.Group 4 :=
  Contract.launchState (abi shared) firmware (dispatch 4 grid kernarg memory) 0 memory fun _ => 0

theorem pre : Pre Source.capturedKernargs args grid kernarg memory := by
  have index (t : Row grid) : args.outIndex t = t.query * 136 ∧ args.dOutIndex t = t.query * 136 ∧
      args.deltaIndex t = t.query := by
    have batch : t.batch.val = 0 := Nat.lt_one_iff.mp t.batch.isLt
    have head : t.head.val = 0 := Nat.lt_one_iff.mp t.head.isLt
    simp [Args.outIndex, Args.dOutIndex, Args.deltaIndex, batch, head, args]
  have small {t : Row grid} (active : args.Active t) : t.query.val < 16 := by
    have : (t.query : Int) < 16 := active
    omega
  refine {
    arguments := by unfold Args.Passed; decide +kernel
    kernarg_aligned := by decide
    queries := by decide
    pointers := by decide
    pointers_aligned := by decide
    out_index := fun t active => by have := small active; rw [(index t).1]; omega
    dOut_index := fun t active => by have := small active; rw [(index t).2.1]; omega
    delta_index := fun t active => by have := small active; rw [(index t).2.2]; omega
    injective := fun t u _ _ same => ?_
    separate := ?_ }
  · rw [(index t).2.2, (index u).2.2] at same
    have batch : t.batch = u.batch := Subsingleton.elim (α := Fin 1) _ _
    have head : t.head = u.head := Subsingleton.elim (α := Fin 1) _ _
    exact Row.ext batch head (Fin.ext (by omega))
  · rintro byte ⟨t, active, low, _⟩ (inside | ⟨u, active', inside | inside⟩)
    all_goals change 0x30000 + _ ≤ byte at low
    · have : byte < 0x1000 + 60 := inside.2
      omega
    · have high : byte < 0x10000 + 2 * (args.outIndex u).toNat + 256 := inside.2
      have := small active'
      rw [(index u).1] at high
      omega
    · have high : byte < 0x20000 + 2 * (args.dOutIndex u).toNat + 256 := inside.2
      have := small active'
      rw [(index u).2.1] at high
      omega

def group : grid.Group := (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)

/-- What one wave does, as counts of instructions issued before each memory operation completes, and the
count issued after the last one. The operation completes at once, so waits pass. `true` stands for the vector
memory queue. -/
def turn (steps : List (Nat × Bool)) (rest : Nat) : List Machine.Act :=
  (steps.flatMap fun step => List.replicate step.1 .issue ++ [if step.2 then .vm else .lgkm 0]) ++
    List.replicate rest .issue

/-- The wave has a store to this LDS address outstanding. -/
def storesTo (address : Nat) (w : Wave) : Bool :=
  w.outstanding.any fun op => (op.placed .lds).any fun entry => entry.1.beq address

/-- Wave `i` passes its barriers whatever LDS holds, and waves 0 and 1 then have a store to `address`
outstanding. Each wave is evaluated on its own, which bounds the memory of a build. -/
def Arrives (program : Program) (shared : Nat) (firmware : Firmware) (address : Nat)
    (acts : Fin 4 → List (List Machine.Act)) (i : Fin 4) : Prop :=
  (fun found => Machine.phases program (start shared firmware).global
    (fun w => (2).ble i.val || storesTo address w) (acts i) found ((start shared firmware).wave group i)) =
      fun _ => true

theorem stores_meet {program : Program} {shared : Nat} {firmware : Firmware} {address count : Nat}
    {acts : Fin 4 → List (List Machine.Act)} (length : ∀ i, (acts i).length = count + 1)
    (arrives : ∀ i, Arrives program shared firmware address acts i) :
    ∃ m, Machine.Reachable program (start shared firmware) m ∧ ∃ x ∈ (m.wave group 0).outstanding,
      ∃ y ∈ (m.wave group 1).outstanding, ∃ byte, x.StoresAt .lds byte ∧ y.StoresAt .lds byte := by
  obtain ⟨schedule, m, ran, good⟩ := Machine.phases_run (g := group) (by decide) count acts _ length
    fun i found => congrFun (arrives i) found
  have positive (op : Pending) : 0 < op.size := by
    cases op <;> simp only [Pending.size, NarrowLoad.size, Atomic.size] <;> (try split) <;> omega
  have stored {i : Fin 4} (holds : storesTo address (m.wave group i) = true) :
      ∃ x ∈ (m.wave group i).outstanding, x.StoresAt .lds address := by
    simp only [storesTo, List.any_eq_true] at holds
    obtain ⟨x, hx, a, ha, same⟩ := holds
    exact ⟨x, hx, a, ha, (Nat.eq_of_beq_eq_true same).le,
      by rw [Nat.eq_of_beq_eq_true same]; exact Nat.lt_add_of_pos_right (positive x)⟩
  obtain ⟨x, hx, storesX⟩ := stored (i := 0) (good 0)
  obtain ⟨y, hy, storesY⟩ := stored (i := 1) (good 1)
  exact ⟨m, (Machine.schedule_expected _ _ _ _ _ _ ran).reachable, x, hx, y, hy, address, storesX, storesY⟩

theorem waves_share_store {target : Target} {words descriptor : List Nat} {shared : Nat}
    {entries : List (Option (Instr × Nat))} (decoded : Decode.codeInMode target .standard words = .ok entries)
    (launch : launchAbi descriptor shared = .ok (abi shared))
    (legal : (dispatch 4 grid kernarg memory).Legal (abi shared))
    (reaches : ∀ firmware, ∃ address count acts, (∀ i, (acts i).length = count + 1) ∧
      ∀ i, Arrives (Decode.program entries) shared firmware address acts i) :
    WavesShareStore target words descriptor Source.capturedKernargs 4 shared := by
  refine ⟨entries, abi shared, decoded, launch, fun firmware => ?_⟩
  obtain ⟨address, count, acts, length, arrives⟩ := reaches firmware
  obtain ⟨m, reachable, x, hx, y, hy, byte, both⟩ := stores_meet length arrives
  let row : Row grid :=
    { batch := ⟨0, by decide⟩, head := ⟨0, by decide⟩, query := ⟨0, by decide⟩ }
  exact ⟨grid, args, kernarg, start shared firmware, legal,
    Contract.starts_launchState 0 memory _ legal, pre, ⟨row, show (0 : Int) < 16 by decide⟩,
    m, reachable, group, 0, 1, by decide, x, hx, y, hy, byte, both⟩

end SharedStore

end AMDGPU.AITER.BwdPreprocess
