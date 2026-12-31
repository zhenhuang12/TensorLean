import AMDGPU.Lowering.Instr.Sites

/-! Proofs for the `.sync` rows whose lanes wait at different instructions. -/

namespace AMDGPU.Lowering.Rows

theorem membersOf_active {active : Fin 64 → Bool} {lane other : Fin 64} (inside : other ∈ membersOf active lane) :
    active other = true ∧ other.val / 32 = lane.val / 32 := by
  unfold membersOf at inside
  simpa only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.mem_finRange, true_and] using inside

-- The check of an index into `EXEC` tries each hypothesis, and would unfold the members of a group.
attribute [local irreducible] membersOf

theorem together_active {r : Regs} {members : Fin 64 → Word} {lane other : Fin 64}
    (inside : other ∈ together r members lane) : r.exec[other] = true ∧ members other = members lane := by
  unfold together at inside
  have both := (membersOf_active inside).1
  rw [Bool.and_eq_true, decide_eq_true_eq] at both
  exact both

set_option maxHeartbeats 1600000 in
/-- A meeting from what `sites_expected` says about it. `post` follows from the values that the sites give and
the results that they get. -/
theorem meets_of {Value Out : Type} {regs : MeetingRegs} {body : List Instr} {vregs sregs : List Nat}
    {sites : List SyncSite} {post : Regs → Regs → Prop} {operands : Value → Regs → Prop} {out : Regs → Fin 64 → Out}
    {result : Value → RowResult Out} (row : RowFamily regs.s regs.c body vregs sregs operands out result)
    (last : ∀ (r gathered done final : Regs) (value : Value),
      (∀ lane : Fin 64, r.exec[lane] = true → ∃ site, WaitsAt sites r lane site) →
      (∀ lane site, WaitsAt sites r lane site → r.exec[lane] = true ∧
        (site.site regs.c regs.q).gather.Delivered r gathered lane ∧ (site.site regs.c regs.q).scatter.Delivered done final lane) →
      operands value gathered →
      (∀ members : Fin 64 → Word, (∀ lane site, WaitsAt sites r lane site → members lane = r.vsrc lane site.members) →
        ∀ lane : Fin 64, r.exec[lane] = true → (result value).holds
          (fun other => r.exec[other] && decide (members other = members lane)) (out done)) →
      post r final) : Meets regs body vregs sregs sites post := by
  intro program target start loop top bottom leave stop all low fits meeting w running here arrived some_
  obtain ⟨list, gathered, done, final, value, walk, spaced, before, ready, holds, after, exec, -, -⟩ :=
    sites_expected program target all regs.s regs.c regs.entered regs.scratch start loop top bottom leave stop body vregs
      sregs operands out result low fits row meeting w running here arrived some_
  have place : ∀ lane : Fin 64, w.regs.exec[lane] = true → ∃ site, WaitsAt sites w.regs lane site := fun lane on => by
    obtain ⟨site, inside, there⟩ := (arrived.1 lane).mp on
    obtain ⟨sync, member, rfl⟩ := List.mem_map.mp inside
    exact ⟨sync, member, there⟩
  have facts : ∀ lane site, WaitsAt sites w.regs lane site → w.regs.exec[lane] = true ∧
      (site.site regs.c regs.q).gather.Delivered w.regs gathered lane ∧
      (site.site regs.c regs.q).scatter.Delivered done final lane := by
    intro lane site waits
    have inside : site.site regs.c regs.q ∈ sites.map (·.site regs.c regs.q) := List.mem_map_of_mem waits.1
    have there : w.regs.mask (site.site regs.c regs.q).arrived lane = true := waits.2
    exact ⟨(arrived.1 lane).mpr ⟨site.site regs.c regs.q, inside, there⟩, before (site.site regs.c regs.q) inside lane there,
      after (site.site regs.c regs.q) inside lane there⟩
  refine ⟨list, final, walk, spaced, exec, last w.regs gathered done final value place facts ready fun members given lane on => ?_⟩
  have key : ∀ other : Fin 64, w.regs.exec[other] = true → (gathered.vgpr regs.c)[other] = members other := fun other live => by
    obtain ⟨site, waits⟩ := place other live
    rw [given other site waits]
    exact (facts other site waits).2.1.1 (regs.c, site.members) List.mem_cons_self
  have same : (fun other : Fin 64 => w.regs.exec[other] &&
      decide ((gathered.vgpr regs.c)[other] = (gathered.vgpr regs.c)[lane])) =
      fun other => w.regs.exec[other] && decide (members other = members lane) := funext fun other => by
    cases live : w.regs.exec[other] with
    | false => rfl
    | true => rw [key other live, key lane on]
  exact same ▸ holds lane on

theorem site_vote_expected : SiteVoteExpected := by
  intro vote t regs sites apart apartFlag low apartBit loopFlag loopBit shape
  refine meets_of (Value := Fin 64 → Bool) ⟨fun holds => vote_groups_expected vote t regs.s regs.c (regs.q + 2) regs.q holds
    apart apartFlag low apartBit (by omega) (.inr (by omega)) loopFlag loopBit, fun r => ⟨fun lane => r.mask regs.q lane, fun _ => rfl⟩⟩ ?_
  intro r gathered done final value place facts ready holds members bits given lane site waits flag same
  obtain ⟨on, -, delivered⟩ := facts lane site waits
  have result := holds members (fun lane site waits => (given lane site waits).1) lane on lane (by simp [on])
  rw [delivered.2 (flag, regs.q + 2) (by simp [SyncSite.site, same])]
  refine result.trans (congrArg _ (List.map_congr_left fun other inside => ?_))
  have live := (together_active inside).1
  obtain ⟨site', waits'⟩ := place other live
  obtain ⟨p, found⟩ := Option.isSome_iff_exists.mp (shape site' waits'.1).1
  rw [← ready other, (facts other site' waits').2.1.2 (regs.q, p) (by simp [SyncSite.site, found]),
    (given other site' waits').2 p found]

theorem site_ballot_expected : SiteBallotExpected := by
  intro t regs sites apart avoids apartBit low loopBit shape
  refine meets_of (Value := Fin 64 → Bool) ⟨fun holds => ballot_groups_expected t regs.s regs.c (regs.c + 4) regs.q holds
    apart avoids (by omega) apartBit low loopBit, fun r => ⟨fun lane => r.mask regs.q lane, fun _ => rfl⟩⟩ ?_
  intro r gathered done final value place facts ready holds members bits given lane site waits dst same
  obtain ⟨on, -, delivered⟩ := facts lane site waits
  have result := holds members (fun lane site waits => (given lane site waits).1) lane on lane (by simp [on])
  rw [delivered.1 (dst, .vgpr (regs.c + 4)) (by simp [SyncSite.site, same])]
  refine result.trans (List.foldl_ext _ _ _ fun bits' other inside => ?_)
  have live := (together_active inside).1
  obtain ⟨site', waits'⟩ := place other live
  obtain ⟨p, found⟩ := Option.isSome_iff_exists.mp (shape site' waits'.1).1
  rw [← ready other, (facts other site' waits').2.1.2 (regs.q, p) (by simp [SyncSite.site, found]),
    (given other site' waits').2 p found]

theorem site_reduce_expected : SiteReduceExpected := by
  intro op signed t regs sites apart avoids avoidsSource shape
  refine meets_of (Value := Fin 64 → Word) ⟨fun value => reduce_groups_expected op signed t regs.s regs.c (regs.c + 4)
    (.vgpr (regs.c + 1)) value apart avoids (by omega) avoidsSource (by simp) (fun _ same => by cases same),
    fun r => ⟨fun lane => r.vsrc lane (.vgpr (regs.c + 1)), fun _ => rfl⟩⟩ ?_
  intro r gathered done final value place facts ready holds members operand given lane site waits dst same
  obtain ⟨on, -, delivered⟩ := facts lane site waits
  have result := holds members (fun lane site waits => (given lane site waits).1) lane on lane (by simp [on])
  rw [delivered.1 (dst, .vgpr (regs.c + 4)) (by simp [SyncSite.site, same])]
  refine Eq.trans (congrArg _ (List.map_congr_left fun other inside => ?_)) result
  have live := (together_active inside).1
  obtain ⟨site', waits'⟩ := place other live
  obtain ⟨a, found⟩ := List.length_eq_one_iff.mp (shape site' waits'.1).1
  rw [← ready other, (given other site' waits').2 a found]
  exact congrArg _ ((facts other site' waits').2.1.1 (regs.c + 1, a) (by simp [SyncSite.site, found])).symm

theorem site_reduce_float_expected : SiteReduceFloatExpected := by
  intro target least abs t regs sites apart avoids avoidsSource avoidsTemp shape
  refine meets_of (Value := Fin 64 → Word) ⟨fun value => reduce_float_groups_expected target least abs t regs.s regs.c
    (regs.c + 4) (regs.c + 2) (.vgpr (regs.c + 1)) value apart avoids avoidsTemp (by omega) (by omega) (by omega)
    avoidsSource (by simp) (by simp) (fun _ same => by cases same),
    fun r => ⟨fun lane => r.vsrc lane (.vgpr (regs.c + 1)), fun _ => rfl⟩⟩ ?_
  intro r gathered done final value place facts ready holds members operand values given numbers lane site waits dst same
  obtain ⟨on, -, delivered⟩ := facts lane site waits
  rw [delivered.1 (dst, .vgpr (regs.c + 4)) (by simp [SyncSite.site, same])]
  refine holds members (fun lane site waits => (given lane site waits).1) lane on lane (by simp [on]) values
    fun other inside => ?_
  have live := (together_active inside).1
  obtain ⟨site', waits'⟩ := place other live
  obtain ⟨a, found⟩ := List.length_eq_one_iff.mp (shape site' waits'.1).1
  have moved : value other = operand other := by
    rw [← ready other, (given other site' waits').2 a found]
    exact (facts other site' waits').2.1.1 (regs.c + 1, a) (by simp [SyncSite.site, found])
  rw [moved]
  exact numbers other live

set_option maxHeartbeats 1600000 in
theorem site_elect_expected : SiteElectExpected := by
  intro t regs sites apart avoids apartFlag low loopFlag shape
  refine meets_of (Value := Unit) ⟨fun _ => elect_groups_expected t regs.s regs.c (regs.c + 4) (regs.q + 2) apart avoids
    (by omega) apartFlag low loopFlag, fun _ => ⟨(), trivial⟩⟩ ?_
  intro r gathered done final value place facts ready holds members given
  have elected : ∀ lane : Fin 64, r.exec[lane] = true → ∃ leader ∈ together r members lane,
      leader.val % 32 = ((done.vgpr (regs.c + 4))[lane]).toNat := fun lane on => (holds members given lane on lane (by simp [on])).1
  classical
  let leader (lane : Fin 64) : Fin 64 := if on : r.exec[lane] = true then (elected lane on).choose else lane
  have chosen : ∀ lane : Fin 64, r.exec[lane] = true → leader lane ∈ together r members lane ∧
      (leader lane).val % 32 = ((done.vgpr (regs.c + 4))[lane]).toNat := fun lane on => by
    simp only [leader, dite_eq_left on]
    exact (elected lane on).choose_spec
  have warp : ∀ lane other : Fin 64, other ∈ together r members lane → other.val / 32 = lane.val / 32 :=
    fun lane other inside => by
      unfold together at inside
      exact (membersOf_active inside).2
  refine ⟨leader, fun lane site waits => ?_⟩
  obtain ⟨on, -, delivered⟩ := facts lane site waits
  obtain ⟨-, agree, flagged⟩ := holds members given lane on lane (by simp [on])
  have own := chosen lane on
  refine ⟨own.1, fun other inside => ?_, fun dst same => ?_, fun flag same => ?_⟩
  · have theirs := chosen other (together_active inside).1
    have number : (done.vgpr (regs.c + 4))[other] = (done.vgpr (regs.c + 4))[lane] := agree other inside
    have a := warp _ _ theirs.1
    have b := warp _ _ inside
    have c := warp _ _ own.1
    have d := theirs.2
    have e := own.2
    rw [number] at d
    exact Fin.ext (by omega)
  · rw [delivered.1 (dst, .vgpr (regs.c + 4)) (by simp [SyncSite.site, same])]
    exact own.2.symm
  · rw [delivered.2 (flag, regs.q + 2) (by simp [SyncSite.site, same])]
    refine flagged.trans (decide_eq_decide.mpr ?_)
    have c := warp _ _ own.1
    have e := own.2
    constructor
    · intro equal
      have equal' : lane.val % 32 = ((done.vgpr (regs.c + 4))[lane]).toNat := equal
      exact Fin.ext (by omega)
    · intro equal
      change lane.val % 32 = ((done.vgpr (regs.c + 4))[lane]).toNat
      rw [← e, ← equal]

theorem site_shuffle_expected : SiteShuffleExpected := by
  intro mode t regs sites apart avoids apartFlag low loopFlag shape
  refine meets_of (Value := (Fin 64 → Word) × (Fin 64 → Word) × (Fin 64 → Word))
    ⟨fun value => shuffle_groups_expected mode t regs.s regs.c (regs.c + 4) (regs.q + 2) (.vgpr (regs.c + 1))
      (.vgpr (regs.c + 2)) (.vgpr (regs.c + 3)) value.1 value.2.1 value.2.2 apart (avoids 3 (by omega)) (by omega)
      apartFlag low loopFlag (fun source member => ?_),
      fun r => ⟨(fun lane => (r.vgpr (regs.c + 1))[lane], fun lane => (r.vgpr (regs.c + 2))[lane],
        fun lane => (r.vgpr (regs.c + 3))[lane]), fun _ => ⟨rfl, rfl, rfl⟩⟩⟩ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨avoids 0 (by omega), by simp, (fun _ same => by cases same), by simp, by simp⟩
    · exact ⟨avoids 1 (by omega), by simp, (fun _ same => by cases same), by simp, by simp⟩
    · exact ⟨avoids 2 (by omega), by simp, (fun _ same => by cases same), by simp, by simp⟩
  intro r gathered done final value place facts ready holds members first second third given lane site waits result
  have gathered_ : ∀ other : Fin 64, r.exec[other] = true →
      value.1 other = first other ∧ value.2.1 other = second other ∧ value.2.2 other = third other := fun other live => by
    obtain ⟨site', waits'⟩ := place other live
    obtain ⟨a, b, c, found⟩ := List.length_eq_three.mp (shape site' waits'.1).1
    have moved := (facts other site' waits').2.1.1
    have operand := (given other site' waits').2 a b c found
    have here := ready other
    rw [operand.1, operand.2.1, operand.2.2, ← here.1, ← here.2.1, ← here.2.2]
    exact ⟨moved (regs.c + 1, a) (by simp [SyncSite.site, found]), moved (regs.c + 2, b) (by simp [SyncSite.site, found]),
      moved (regs.c + 3, c) (by simp [SyncSite.site, found])⟩
  obtain ⟨on, -, delivered⟩ := facts lane site waits
  obtain ⟨flagged, taken⟩ := holds members (fun lane site waits => (given lane site waits).1) lane on lane (by simp [on])
  have own := gathered_ lane on
  rw [own.2.1, own.2.2] at flagged taken
  refine ⟨fun flag same => ?_, fun dst same other inside number => ?_⟩
  · rw [delivered.2 (flag, regs.q + 2) (by simp [SyncSite.site, same])]
    exact flagged
  · rw [delivered.1 (dst, .vgpr (regs.c + 4)) (by simp [SyncSite.site, same])]
    exact (taken other inside number).trans (gathered_ other (together_active inside).1).1

end AMDGPU.Lowering.Rows
