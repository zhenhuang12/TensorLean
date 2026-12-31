import AMDGPU.Reconstruct.Replay.BwdFusedLds
import AMDGPU.Reconstruct.Replay.BwdFusedLds.Ways

/-! What `BwdFused950.lds` says of a workgroup with a block of keys and a block of queries holds on the other ways
through the kernel too, for any number of passes. -/

namespace AMDGPU.Timeline.BwdFused950

open Symbolic Footprint Symbolic.Replay Symbolic.Replay.Loops950

/-- In one interval two waves touch a common byte that one of them writes only if both issue the same store and are
waves 0 and 2 or 1 and 3. No two operations of one wave do so. All addresses are aligned and inside LDS. -/
def LdsFree (issued : Fin 4 → List (Nat × Pending)) : Prop :=
  (∀ i j, i ≠ j → ∀ a ∈ issued i, ∀ b ∈ issued j, a.1 = b.1 → Meet a.2 b.2 →
    a.2 = b.2 ∧ i.val % 2 = j.val % 2 ∧ a.2.reads = []) ∧
  (∀ i, (issued i).Pairwise fun a b => a.1 = b.1 → ¬Meet a.2 b.2) ∧
  ∀ i, ∀ entry ∈ issued i,
    (∀ read ∈ entry.2.reads, read.1 = .lds → read.2 % entry.2.size = 0 ∧ read.2 + entry.2.size ≤ ldsSize) ∧
    ∀ store ∈ entry.2.stores .lds, store.1 % entry.2.size = 0 ∧ store.1 + entry.2.size ≤ ldsSize

variable {env : Fin 4 → Env}

/-- A way whose accesses fit is free of conflicts when up to two passes are. -/
theorem way_free (h : Start env) {way : Way} (fit : Fit ldsSize 512 twin way) (brief : briefWay way = true)
    {counts : List Nat} (few : ∀ counts, Runs (pieces way) counts → (∀ count ∈ counts, count < 3) →
      checkWay way counts = true)
    (first : ∀ head ∈ way.head?, head.1.facts = facts₀ ∧ head.1.common = common₀)
    (runs : Runs (pieces way) counts) : LdsFree fun wave => issuedThrough (way.map Prod.fst) counts (env wave) := by
  have all := looped_expected 4 ldsSize 512 1 twin way env counts (by decide) fit (by decide) (by
      intro piece member
      have := List.all_eq_true.mp brief piece member
      rw [Bool.and_eq_true, List.all_eq_true] at this
      refine ⟨fun again => ?_, fun use inside => Nat.blt_eq.mp (this.2 use inside)⟩
      have loops := this.1
      rw [again] at loops
      exact Nat.ble_eq.mp loops) few h.start
    (fun head member wave => by
      obtain ⟨known, shared⟩ := first head member
      rw [known, shared]
      exact ⟨h.facts wave, h.common wave (twin wave)⟩) runs
  refine ⟨fun i j other a inA b inB interval meets => ?_, all.2⟩
  obtain ⟨equal, twins, silent⟩ := all.1 i j other a inA b inB interval meets
  exact ⟨equal, (show ∀ i j : Fin 4, twin i = twin j → i.val % 2 = j.val % 2 by decide) i j twins, silent⟩

/-- A run from the first instruction to the program end. -/
theorem alone_fits {result : SymPoint × List Event} {uses : Fin 4 → List (Use 4)}
    (formed : result.1.regs.graph.Wf ∧ (∀ index id, result.1.regs.sgpr.get index = some id ∨
      result.1.regs.vgpr.get index = some id → id < result.1.regs.graph.size) ∧ Bounded result.1.regs.graph result.2)
    (views : ∀ wave, view ⟨result.1, result.2, false, facts₀, common₀⟩ wave = some (uses wave)) :
    Fit ldsSize 512 twin [(⟨result.1, result.2, false, facts₀, common₀⟩, uses)] :=
  ⟨{ wf := formed.1, within := formed.2.1, bounded := formed.2.2, view := views, again := nofun, left := nofun
     onward := nofun }, trivial⟩

theorem alone_free (h : Start env) {result : SymPoint × List Event} {uses : Fin 4 → List (Use 4)}
    (fit : Fit ldsSize 512 twin [(⟨result.1, result.2, false, facts₀, common₀⟩, uses)])
    (brief : briefWay [(⟨result.1, result.2, false, facts₀, common₀⟩, uses)] = true)
    (checked : checkWay [(⟨result.1, result.2, false, facts₀, common₀⟩, uses)] [1] = true) :
    LdsFree fun wave => operations (env wave) result.1.regs.graph result.2 := by
  have free := way_free h fit brief (counts := [1]) (fun counts runs _ => by
      simp only [pieces, List.map_cons, List.map_nil, Runs, List.forall₂_cons_left_iff,
        List.forall₂_nil_left_iff] at runs
      obtain ⟨_, _, one, rfl, rfl⟩ := runs
      obtain rfl := one (by trivial)
      exact checked) (fun head member => by cases member; exact ⟨rfl, rfl⟩) (by simp [pieces, Runs])
  simpa [issuedThrough, SymPoint.iterate] using free

theorem idle_free (h : Start env) : LdsFree fun wave => operations (env wave) idle.1.regs.graph idle.2 :=
  alone_free h (alone_fits (run_formed idle_ran) (each idleView_0 idleView_1 idleView_2 idleView_3))
    (ways_brief _ (by simp [idle'])) (straight_checked _ (by simp [idle']))

theorem noQueries_free (h : Start env) :
    LdsFree fun wave => operations (env wave) noQueries.1.regs.graph noQueries.2 :=
  alone_free h (alone_fits (run_formed noQueries_ran)
    (each noQueriesView_0 noQueriesView_1 noQueriesView_2 noQueriesView_3))
    (ways_brief _ (by simp [noQueries'])) (straight_checked _ (by simp [noQueries']))

theorem noKeys_free (h : Start env) : LdsFree fun wave => operations (env wave) noKeys.1.regs.graph noKeys.2 :=
  alone_free h (alone_fits (run_formed noKeys_ran) (each noKeysView_0 noKeysView_1 noKeysView_2 noKeysView_3))
    (ways_brief _ (by simp [noKeys'])) (straight_checked _ (by simp [noKeys']))

/-! ### A block of keys only -/

theorem keysOnlyFits : Stretch.Fits ldsSize 512 twin keysOnly' none keysOnlyUses where
  wf := (run_formed keysOnly_ran).1
  within := (run_formed keysOnly_ran).2.1
  bounded := (run_formed keysOnly_ran).2.2
  view := each keysOnlyView_0 keysOnlyView_1 keysOnlyView_2 keysOnlyView_3
  again := nofun
  left := nofun
  onward := nofun

theorem keysFit : Fit ldsSize 512 twin keysWay :=
  ⟨enterFits, again₁Fits, { exit₁Fits with
    left := nofun
    onward := fun _ after member => by
      cases member; exact each exit₁KeysLeads_0 exit₁KeysLeads_1 exit₁KeysLeads_2 exit₁KeysLeads_3 },
    keysOnlyFits, trivial⟩

/-- The numbers of passes of a way with one loop. -/
theorem one_loop {way : Way} {counts : List Nat} (flags : (pieces way).map Piece.repeats = [false, true, false, false])
    (runs : Runs (pieces way) counts) : ∃ count, counts = [1, count, 1, 1] := by
  obtain ⟨a, b, c, d, same⟩ : ∃ a b c d, pieces way = [a, b, c, d] := by
    have length := congrArg List.length flags
    match found : pieces way with
    | [a, b, c, d] => exact ⟨a, b, c, d, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rw [found] at length; simp at length
  rw [same] at flags runs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at flags
  simp only [Runs, List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at runs
  obtain ⟨_, _, one, ⟨count, _, -, ⟨_, _, three, ⟨_, _, four, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := runs
  exact ⟨count, by rw [one flags.1, three flags.2.2.1, four flags.2.2.2]⟩

theorem keys_free (h : Start env) : LdsFree fun wave => keysIssued (env wave) := by
  have free := way_free h keysFit (ways_brief _ (by simp))
    (counts := [1, trips (head₁ (env 0)) 91 9, 1, 1]) (fun counts runs few => by
      obtain ⟨count, rfl⟩ := one_loop (by rfl) runs
      exact keys_checked count (few count (by simp))) (fun head member => by cases member; exact ⟨rfl, rfl⟩)
    (by simp [keysWay, pieces, Runs, enter', again₁', exit₁', keysOnly'])
  convert free using 2 with wave
  have same := (h.trips wave).1
  simp only [keysIssued, keysWay, List.map_cons, List.map_nil, issuedThrough, List.range_one, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc, SymPoint.iterate, enter', again₁', exit₁', keysOnly', head₁,
    last₁, middle] at same ⊢
  rw [same]

/-! ### A block of queries only -/

theorem queriesOnlyFits : Stretch.Fits ldsSize 512 twin queriesOnly' (some queriesAgain') queriesOnlyUses where
  wf := (run_formed queriesOnly_ran).1
  within := (run_formed queriesOnly_ran).2.1
  bounded := (run_formed queriesOnly_ran).2.2
  view := each queriesOnlyView_0 queriesOnlyView_1 queriesOnlyView_2 queriesOnlyView_3
  again := nofun
  left := nofun
  onward := fun _ after member => by
    cases member; exact each queriesOnlyLeads_0 queriesOnlyLeads_1 queriesOnlyLeads_2 queriesOnlyLeads_3

theorem queriesAgainViews : ∀ wave, view queriesAgain' wave = some (again₂Uses wave) :=
  each queriesAgainView_0 queriesAgainView_1 queriesAgainView_2 queriesAgainView_3

theorem queriesAgainFits : Stretch.Fits ldsSize 512 twin queriesAgain' (some queriesExit') again₂Uses where
  wf := (run_formed again₂_ran).1
  within := (run_formed again₂_ran).2.1
  bounded := (run_formed again₂_ran).2.2
  view := queriesAgainViews
  again := fun _ => each queriesAgainLeads_0 queriesAgainLeads_1 queriesAgainLeads_2 queriesAgainLeads_3
  left := fun _ after member => by cases member; exact ⟨rfl, rfl⟩
  onward := nofun

theorem queriesExitFits : Stretch.Fits ldsSize 512 twin queriesExit' (some leave') again₂Uses where
  wf := (run_formed exit₂_ran).1
  within := (run_formed exit₂_ran).2.1
  bounded := (run_formed exit₂_ran).2.2
  view wave :=
    (view_same (stretch := queriesExit') (stretch' := queriesAgain') (by kernel_rfl) rfl rfl (by kernel_rfl) ldsSize
      twin wave).trans (queriesAgainViews wave)
  again := nofun
  left := nofun
  onward := fun _ after member => by
    cases member; exact each queriesExitLeads_0 queriesExitLeads_1 queriesExitLeads_2 queriesExitLeads_3

theorem queriesFit : Fit ldsSize 512 twin queriesWay :=
  ⟨queriesOnlyFits, queriesAgainFits, queriesExitFits, leaveFits, trivial⟩

/-- The registers with the count and the bound of the second loop. -/
def loopRegisters : Common := ⟨2 ^ 28 + 2 ^ 13, 0⟩

theorem queriesKeeps_0 : keeps' queriesOnly' common₀ loopRegisters 0 = true := by kernel_rfl
theorem queriesKeeps_1 : keeps' queriesOnly' common₀ loopRegisters 1 = true := by kernel_rfl
theorem queriesKeeps_2 : keeps' queriesOnly' common₀ loopRegisters 2 = true := by kernel_rfl
theorem queriesKeeps_3 : keeps' queriesOnly' common₀ loopRegisters 3 = true := by kernel_rfl

/-- All waves take the same number of passes. -/
theorem Start.queriesTrips (h : Start env) (wave : Fin 4) :
    Symbolic.trips (queriesHead (env wave)) 28 13 = Symbolic.trips (queriesHead (env 0)) 28 13 := by
  have kept : loopRegisters.Holds (queriesOnly.1.after (env wave)) (queriesOnly.1.after (env 0)) :=
    keeps_holds queriesOnlyFits.wf queriesOnlyFits.within (facts_correct queriesOnlyFits.wf (h.facts wave))
      (facts_correct queriesOnlyFits.wf (h.facts 0)) (h.common wave 0)
      (each (P := fun wave => keeps' queriesOnly' common₀ loopRegisters wave = true) queriesKeeps_0 queriesKeeps_1
        queriesKeeps_2 queriesKeeps_3 wave)
  unfold Symbolic.trips queriesHead
  rw [kept.scalar 28 (by decide +kernel), kept.scalar 13 (by decide +kernel)]

/-- The way of a workgroup with a block of queries only. -/
theorem queries_free (h : Start env) : LdsFree fun wave => queriesIssued (env wave) := by
  have free := way_free h queriesFit (ways_brief _ (by simp))
    (counts := [1, trips (queriesHead (env 0)) 28 13, 1, 1]) (fun counts runs few => by
      obtain ⟨count, rfl⟩ := one_loop (by rfl) runs
      exact queries_checked count (few count (by simp))) (fun head member => by cases member; exact ⟨rfl, rfl⟩)
    (by simp [queriesWay, pieces, Runs, queriesOnly', queriesAgain', queriesExit', leave'])
  convert free using 2 with wave
  have same := h.queriesTrips wave
  simp only [queriesIssued, queriesWay, List.map_cons, List.map_nil, issuedThrough, List.range_one, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc, SymPoint.iterate, queriesOnly', queriesAgain', queriesExit',
    leave', queriesHead, queriesLast, queriesFinal] at same ⊢
  rw [same]

end AMDGPU.Timeline.BwdFused950
