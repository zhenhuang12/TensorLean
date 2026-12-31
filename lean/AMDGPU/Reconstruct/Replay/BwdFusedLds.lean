import AMDGPU.Reconstruct.Replay.BwdFusedLds.First
import AMDGPU.Reconstruct.Replay.BwdFusedLds.FirstTwins
import AMDGPU.Reconstruct.Replay.BwdFusedLds.Passes
import AMDGPU.Reconstruct.Replay.BwdFusedLds.Second
import AMDGPU.Reconstruct.Replay.BwdFusedLds.Straight

/-! LDS accesses of the captured `bwd_kernel_fused_noncausal` kernel of gfx950, for any number of passes through its two
loops. A workgroup has 256 work items, that is four waves. The kernel fills and reads LDS buffers in 14 barrier
intervals of each pass of the first loop and in 8 of the second.

Waves 0 and 2 hold the same tiles, and so do waves 1 and 3. In some intervals both store the same half words. All other
accesses of two waves in one interval are free of conflicts. -/

namespace AMDGPU.Timeline.BwdFused950

open Symbolic Footprint Symbolic.Replay Symbolic.Replay.Loops950

theorem each {P : Fin 4 → Prop} (zero : P 0) (one : P 1) (two : P 2) (three : P 3) : ∀ wave, P wave
  | 0 => zero
  | 1 => one
  | 2 => two
  | 3 => three

theorem again₁Views : ∀ wave, view again₁' wave = some (again₁Uses wave) :=
  each again₁View_0 again₁View_1 again₁View_2 again₁View_3

theorem again₂Views : ∀ wave, view again₂' wave = some (again₂Uses wave) :=
  each again₂View_0 again₂View_1 again₂View_2 again₂View_3

theorem enterFits : Stretch.Fits ldsSize 512 twin enter' (some again₁') enterUses where
  wf := (run_formed enter_ran).1
  within := (run_formed enter_ran).2.1
  bounded := (run_formed enter_ran).2.2
  view := each enterView_0 enterView_1 enterView_2 enterView_3
  again := nofun
  left := nofun
  onward := fun _ after member => by cases member; exact each enterLeads_0 enterLeads_1 enterLeads_2 enterLeads_3

theorem again₁Fits : Stretch.Fits ldsSize 512 twin again₁' (some exit₁') again₁Uses where
  wf := (run_formed again₁_ran).1
  within := (run_formed again₁_ran).2.1
  bounded := (run_formed again₁_ran).2.2
  view := each again₁View_0 again₁View_1 again₁View_2 again₁View_3
  again := fun _ => each again₁Leads_0 again₁Leads_1 again₁Leads_2 again₁Leads_3
  left := fun _ after member => by cases member; exact ⟨rfl, rfl⟩
  onward := nofun

theorem exit₁Fits : Stretch.Fits ldsSize 512 twin exit₁' (some between') again₁Uses where
  wf := (run_formed exit₁_ran).1
  within := (run_formed exit₁_ran).2.1
  bounded := (run_formed exit₁_ran).2.2
  view wave :=
    (view_same (stretch := exit₁') (stretch' := again₁') (by kernel_rfl) rfl rfl (by kernel_rfl) ldsSize
      twin wave).trans (again₁Views wave)
  again := nofun
  left := nofun
  onward := fun _ after member => by cases member; exact each exit₁Leads_0 exit₁Leads_1 exit₁Leads_2 exit₁Leads_3

theorem betweenFits : Stretch.Fits ldsSize 512 twin between' (some again₂') betweenUses where
  wf := (run_formed between_ran).1
  within := (run_formed between_ran).2.1
  bounded := (run_formed between_ran).2.2
  view := each betweenView_0 betweenView_1 betweenView_2 betweenView_3
  again := nofun
  left := nofun
  onward := fun _ after member => by cases member; exact each betweenLeads_0 betweenLeads_1 betweenLeads_2 betweenLeads_3

theorem again₂Fits : Stretch.Fits ldsSize 512 twin again₂' (some exit₂') again₂Uses where
  wf := (run_formed again₂_ran).1
  within := (run_formed again₂_ran).2.1
  bounded := (run_formed again₂_ran).2.2
  view := each again₂View_0 again₂View_1 again₂View_2 again₂View_3
  again := fun _ => each again₂Leads_0 again₂Leads_1 again₂Leads_2 again₂Leads_3
  left := fun _ after member => by cases member; exact ⟨rfl, rfl⟩
  onward := nofun

theorem exit₂Fits : Stretch.Fits ldsSize 512 twin exit₂' (some leave') again₂Uses where
  wf := (run_formed exit₂_ran).1
  within := (run_formed exit₂_ran).2.1
  bounded := (run_formed exit₂_ran).2.2
  view wave :=
    (view_same (stretch := exit₂') (stretch' := again₂') (by kernel_rfl) rfl rfl (by kernel_rfl) ldsSize
      twin wave).trans (again₂Views wave)
  again := nofun
  left := nofun
  onward := fun _ after member => by cases member; exact each exit₂Leads_0 exit₂Leads_1 exit₂Leads_2 exit₂Leads_3

theorem leaveFits : Stretch.Fits ldsSize 512 twin leave' none (fun _ => []) where
  wf := (run_formed leave_ran).1
  within := (run_formed leave_ran).2.1
  bounded := (run_formed leave_ran).2.2
  view := each leaveView_0 leaveView_1 leaveView_2 leaveView_3
  again := nofun
  left := nofun
  onward := nofun

theorem fit : Fit ldsSize 512 twin program :=
  ⟨enterFits, again₁Fits, exit₁Fits, betweenFits, again₂Fits, exit₂Fits, leaveFits, trivial⟩

/-! ### Numbers of passes -/

/-- Four waves of one workgroup where the kernel starts. They have full `EXEC`, their work-item index in `v0`, and
the kernel arguments and the position of the workgroup in `s0` to `s18`. The other registers may differ. -/
structure Start (env : Fin 4 → Env) : Prop where
  start : ∀ wave, (env wave).start = 0
  exec_low : ∀ wave, (env wave).regs.sgpr 126 = 0xffffffff
  exec_high : ∀ wave, (env wave).regs.sgpr 127 = 0xffffffff
  item : ∀ wave, ∀ lane : Fin 64, ((env wave).regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * wave.val + lane.val)
  scalar : ∀ wave, ∀ register < 19, (env wave).regs.sgpr register = (env 0).regs.sgpr register
  param : ∀ wave, (env wave).param = (env 0).param
  laneParam : ∀ wave, (env wave).laneParam = (env 0).laneParam
  global : ∀ wave, (env wave).global = (env 0).global
  final : ∀ wave, (env wave).final = (env 0).final
  lds : ∀ wave, (env wave).lds = (env 0).lds

variable {env : Fin 4 → Env}

theorem Start.common (h : Start env) (i j : Fin 4) : common₀.Holds (env i) (env j) where
  param := (h.param i).trans (h.param j).symm
  laneParam := (h.laneParam i).trans (h.laneParam j).symm
  global := (h.global i).trans (h.global j).symm
  final := (h.final i).trans (h.final j).symm
  lds := (h.lds i).trans (h.lds j).symm
  start := (h.start i).trans (h.start j).symm
  scalar register bit := by
    have small : register < 128 := mask_bit (by decide +kernel) bit
    have which : ∀ register < 128, common₀.scalars.testBit register = true →
        register < 19 ∨ register = 126 ∨ register = 127 := by decide +kernel
    rcases which register small bit with low | rfl | rfl
    · exact (h.scalar i register low).trans (h.scalar j register low).symm
    · exact (h.exec_low i).trans (h.exec_low j).symm
    · exact (h.exec_high i).trans (h.exec_high j).symm
  vector register bit := by rw [show common₀.vectors = 0 from rfl, Nat.zero_testBit] at bit; cases bit

theorem items (wave : Fin 4) : Lanes.ofWords (fun lane => BitVec.ofNat 32 (64 * wave.val + lane.val)) =
    pick indices_0 indices_1 indices_2 indices_3 wave := by
  revert wave; decide +kernel

theorem Start.facts (h : Start env) (wave : Fin 4) : (facts₀ wave).Holds (env wave) := by
  refine ⟨?_, nofun⟩
  intro entry member
  simp only [facts₀, launched, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (congrArg Lanes.ofWords (funext fun _ => h.exec_low wave)).trans (by decide +kernel)
  · exact (congrArg Lanes.ofWords (funext fun _ => h.exec_high wave)).trans (by decide +kernel)
  · exact (congrArg Lanes.ofWords (funext fun lane => h.item wave lane)).trans (items wave)

/-- A loop keeps the registers that a wave has in common with wave 0. -/
theorem _root_.AMDGPU.Timeline.Stretch.Fits.through {stretch : Stretch 4} {nexts : Option (Stretch 4)}
    {accesses : Fin 4 → List (Use 4)} (fits : stretch.Fits ldsSize 512 twin nexts accesses) {a b : Env} {common : Common}
    {wave : Fin 4} (holds : common.Holds a b) (isA : (stretch.facts wave).Holds a) (isB : (stretch.facts 0).Holds b)
    (kept : keeps' stretch common common wave = true) (reach : ∀ wave, leads' stretch stretch wave = true) (pass : Nat) :
    common.Holds (stretch.last.iterate a pass) (stretch.last.iterate b pass) ∧
      (stretch.facts wave).Holds (stretch.last.iterate a pass) ∧ (stretch.facts 0).Holds (stretch.last.iterate b pass) :=
  common_iterate fits.wf fits.within holds isA isB (Bool.and_eq_true_iff.mp (reach wave)).1
    (Bool.and_eq_true_iff.mp (reach 0)).1 kept pass

/-- All waves take the same number of passes through each loop. -/
theorem Start.trips (h : Start env) (wave : Fin 4) :
    trips (head₁ (env wave)) 91 9 = trips (head₁ (env 0)) 91 9 ∧
      trips (head₂ (env wave)) 28 13 = trips (head₂ (env 0)) 28 13 := by
  -- one run after the other, for a wave and wave 0
  have step {stretch next : Stretch 4} {nexts : Option (Stretch 4)} {accesses : Fin 4 → List (Use 4)}
      (fits : stretch.Fits ldsSize 512 twin nexts accesses) {a b : Env} {common after : Common}
      (holds : common.Holds a b) (isA : (stretch.facts wave).Holds a) (isB : (stretch.facts 0).Holds b)
      (kept : keeps' stretch common after wave = true) (reach : ∀ wave, leads' stretch next wave = true) :
      after.Holds (stretch.last.after a) (stretch.last.after b) ∧ (next.facts wave).Holds (stretch.last.after a) ∧
        (next.facts 0).Holds (stretch.last.after b) :=
    ⟨keeps_holds fits.wf fits.within (facts_correct fits.wf isA) (facts_correct fits.wf isB) holds kept,
      leads_holds fits.wf fits.within isA (facts_correct fits.wf isA) (Bool.and_eq_true_iff.mp (reach wave)).1,
      leads_holds fits.wf fits.within isB (facts_correct fits.wf isB) (Bool.and_eq_true_iff.mp (reach 0)).1⟩
  have same {a b : Env} {common : Common} (holds : common.Holds a b) (counter bound : SReg)
      (first : common.scalars.testBit counter = true) (second : common.scalars.testBit bound = true) :
      Symbolic.trips a counter bound = Symbolic.trips b counter bound := by
    unfold Symbolic.trips; rw [holds.scalar _ first, holds.scalar _ second]
  obtain ⟨c₁, a₁, b₁⟩ := step (next := again₁') enterFits (after := all₁) (h.common wave 0) (h.facts wave) (h.facts 0)
    (each (P := fun wave => keeps' enter' common₀ all₁ wave = true) enterKeeps_0 enterKeeps_1
      enterKeeps_2 enterKeeps_3 wave)
    (each enterLeads_0 enterLeads_1 enterLeads_2 enterLeads_3)
  have one : Symbolic.trips (head₁ (env wave)) 91 9 = Symbolic.trips (head₁ (env 0)) 91 9 :=
    same c₁ 91 9 (by decide +kernel) (by decide +kernel)
  refine ⟨one, ?_⟩
  obtain ⟨c₂, a₂, b₂⟩ := again₁Fits.through c₁ a₁ b₁
    (each (P := fun wave => keeps' again₁' all₁ all₁ wave = true) again₁Keeps_0 again₁Keeps_1
      again₁Keeps_2 again₁Keeps_3 wave)
    (each again₁Leads_0 again₁Leads_1 again₁Leads_2 again₁Leads_3) (Symbolic.trips (head₁ (env wave)) 91 9)
  obtain ⟨c₃, a₃, b₃⟩ := step (next := between') exit₁Fits (after := all₂) c₂ a₂ b₂
    (each (P := fun wave => keeps' exit₁' all₁ all₂ wave = true) exit₁Keeps_0 exit₁Keeps_1
      exit₁Keeps_2 exit₁Keeps_3 wave)
    (each exit₁Leads_0 exit₁Leads_1 exit₁Leads_2 exit₁Leads_3)
  obtain ⟨c₄, -, -⟩ := step (next := again₂') betweenFits (after := all₃) c₃ a₃ b₃
    (each (P := fun wave => keeps' between' all₂ all₃ wave = true) betweenKeeps_0 betweenKeeps_1
      betweenKeeps_2 betweenKeeps_3 wave)
    (each betweenLeads_0 betweenLeads_1 betweenLeads_2 betweenLeads_3)
  have two := same c₄ 28 13 (by decide +kernel) (by decide +kernel)
  have end₀ : last₁ (env 0) = again₁.1.iterate (head₁ (env 0)) (Symbolic.trips (head₁ (env wave)) 91 9) := by
    rw [one]; rfl
  show Symbolic.trips (between.1.after (exit₁.1.after (again₁.1.iterate (enter.1.after (env wave)) _))) 28 13 =
    Symbolic.trips (between.1.after (exit₁.1.after (last₁ (env 0)))) 28 13
  rw [end₀]
  exact two

theorem issued_through (env : Env) : Loops950.issued env = issuedThrough (program.map Prod.fst)
    [1, trips (head₁ env) 91 9, 1, 1, trips (head₂ env) 28 13, 1, 1] env := by
  simp only [Loops950.issued, program, List.map_cons, List.map_nil, issuedThrough, List.range_one, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc, SymPoint.iterate, enter', again₁', exit₁', between', again₂',
    exit₂', leave', head₁, last₁, middle, head₂, last₂, final]

theorem few_passes (counts : List Nat) (runs : Runs (pieces program) counts) (few : ∀ count ∈ counts, count < 3) :
    check (barriers (pieces program) counts + 1) (laid 0 (pieces program) counts) = true := by
  simp only [program, pieces, List.map_cons, List.map_nil, Runs, List.forall₂_cons_left_iff,
    List.forall₂_nil_left_iff] at runs
  obtain ⟨_, _, one, ⟨m, _, -, ⟨_, _, three, ⟨_, _, four, ⟨n, _, -, ⟨_, _, six, ⟨_, _, seven, rfl, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩ := runs
  obtain rfl := one rfl
  obtain rfl := three rfl
  obtain rfl := four rfl
  obtain rfl := six rfl
  obtain rfl := seven rfl
  have smallM := few m (by simp)
  have smallN := few n (by simp)
  show passes m n = true
  have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases ‹m = 0 ∨ m = 1 ∨ m = 2› with rfl | rfl | rfl <;> rcases ‹n = 0 ∨ n = 1 ∨ n = 2› with rfl | rfl | rfl
  · exact passes_0_0
  · exact passes_0_1
  · exact passes_0_2
  · exact passes_1_0
  · exact passes_1_1
  · exact passes_1_2
  · exact passes_2_0
  · exact passes_2_1
  · exact passes_2_2

/-- The LDS accesses of a workgroup, for any arguments and thus any number of passes through both loops. In one
interval two waves touch a common byte that one of them writes only if both issue the same store, with the same
addresses and data, and the waves are 0 and 2 or 1 and 3. No two operations of one wave in one interval do so. All
addresses are aligned and inside LDS. -/
theorem lds (h : Start env) :
    (∀ i j, i ≠ j → ∀ a ∈ Loops950.issued (env i), ∀ b ∈ Loops950.issued (env j), a.1 = b.1 → Meet a.2 b.2 →
      a.2 = b.2 ∧ i.val % 2 = j.val % 2 ∧ a.2.reads = []) ∧
    (∀ i, (Loops950.issued (env i)).Pairwise fun a b => a.1 = b.1 → ¬Meet a.2 b.2) ∧
    ∀ i, ∀ entry ∈ Loops950.issued (env i),
      (∀ read ∈ entry.2.reads, read.1 = .lds → read.2 % entry.2.size = 0 ∧ read.2 + entry.2.size ≤ ldsSize) ∧
      ∀ store ∈ entry.2.stores .lds, store.1 % entry.2.size = 0 ∧ store.1 + entry.2.size ≤ ldsSize := by
  have all := looped_expected 4 ldsSize 512 1 twin program env
    [1, trips (head₁ (env 0)) 91 9, 1, 1, trips (head₂ (env 0)) 28 13, 1, 1] (by decide) fit (by decide) (by
      have checked := List.all_eq_true.mp brief_checked
      intro piece member
      have := checked piece member
      rw [Bool.and_eq_true, List.all_eq_true] at this
      refine ⟨fun again => ?_, fun use inside => Nat.blt_eq.mp (this.2 use inside)⟩
      have loops := this.1
      rw [again] at loops
      exact Nat.ble_eq.mp loops) few_passes h.start
    (fun head member => by cases member; exact fun wave => ⟨h.facts wave, h.common wave (twin wave)⟩)
    (by simp [program, pieces, Runs, enter', again₁', exit₁', between', again₂', exit₂', leave'])
  have same (wave : Fin 4) : issuedThrough (program.map Prod.fst)
      [1, trips (head₁ (env 0)) 91 9, 1, 1, trips (head₂ (env 0)) 28 13, 1, 1] (env wave) = Loops950.issued (env wave) := by
    rw [issued_through, (h.trips wave).1, (h.trips wave).2]
  simp only [same] at all
  refine ⟨fun i j other a inA b inB interval meets => ?_, all.2⟩
  obtain ⟨equal, twins, silent⟩ := all.1 i j other a inA b inB interval meets
  exact ⟨equal, (show ∀ i j : Fin 4, twin i = twin j → i.val % 2 = j.val % 2 by decide) i j twins, silent⟩

/-- The waves of a full workgroup start this way. -/
theorem start_of_launch {Group : Type} {P : Plan Group 4} {machine : Machine Group 4}
    (launch : Launched P machine 64 [(126, 0xffffffff), (127, 0xffffffff)]) {g : Group}
    (full : ∀ wave, Machine.Runs machine g wave)
    (item : ∀ wave, ∀ lane : Fin 64, ((machine.wave g wave).regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * wave.val + lane.val))
    (scalar : ∀ wave, ∀ register < 19, (machine.wave g wave).regs.sgpr register = (machine.wave g 0).regs.sgpr register) :
    Start (launchEnv P machine g) := by
  have known (wave : Fin 4) : ∀ entry ∈ [((126 : SReg), (0xffffffff : Word)), (127, 0xffffffff)],
      (machine.wave g wave).regs.sgpr entry.1 = entry.2 := by
    rcases launch.wave g wave with absent | ⟨-, known⟩
    · have := full wave
      rw [Machine.Runs, absent] at this; cases this
    · exact known
  exact { start := fun _ => rfl, exec_low := fun wave => known wave (126, 0xffffffff) (by simp),
          exec_high := fun wave => known wave (127, 0xffffffff) (by simp), item, scalar, param := fun _ => rfl
          laneParam := fun _ => rfl, global := fun _ => rfl, final := fun _ => rfl, lds := fun _ => rfl }

end AMDGPU.Timeline.BwdFused950
