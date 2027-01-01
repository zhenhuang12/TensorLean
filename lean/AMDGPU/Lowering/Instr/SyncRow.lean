import AMDGPU.Lowering.Instr.Rendezvous
import AMDGPU.Lowering.Instr.SiteRows
import AMDGPU.Lowering.Instr.SyncRowSpec

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- Two increasing lists with the same members are the same. -/
theorem increasing_unique : ∀ {first second : List (Fin 64)}, first.Pairwise (· < ·) → second.Pairwise (· < ·) →
    (∀ lane, lane ∈ first ↔ lane ∈ second) → first = second
  | [], [], _, _, _ => rfl
  | [], lane :: _, _, _, same => absurd ((same lane).mpr List.mem_cons_self) List.not_mem_nil
  | lane :: _, [], _, _, same => absurd ((same lane).mp List.mem_cons_self) List.not_mem_nil
  | a :: first, b :: second, up, up', same => by
    obtain ⟨least, rest⟩ := List.pairwise_cons.mp up
    obtain ⟨least', rest'⟩ := List.pairwise_cons.mp up'
    have head : a = b := by
      rcases List.mem_cons.mp ((same a).mp List.mem_cons_self) with equal | later
      · exact equal
      · rcases List.mem_cons.mp ((same b).mpr List.mem_cons_self) with equal | later'
        · exact equal.symm
        · exact absurd (least b later') (not_lt.mpr (le_of_lt (least' a later)))
    subst head
    refine congrArg (a :: ·) (increasing_unique rest rest' fun lane => ?_)
    constructor
    · intro member
      rcases List.mem_cons.mp ((same lane).mp (List.mem_cons_of_mem _ member)) with rfl | known
      · exact absurd (least lane member) (lt_irrefl _)
      · exact known
    · intro member
      rcases List.mem_cons.mp ((same lane).mpr (List.mem_cons_of_mem _ member)) with rfl | known
      · exact absurd (least' lane member) (lt_irrefl _)
      · exact known

/-- The lanes at the sites do not depend on the moves. -/
theorem arrived_moves {sites : List SyncSite} {f f' : SyncSite → Site} (own : ∀ sync, (f sync).arrived = sync.arrived)
    (own' : ∀ sync, (f' sync).arrived = sync.arrived) {r : Regs} (arrived : Arrived (sites.map f) r) : Arrived (sites.map f') r := by
  simp only [Arrived, List.mem_map, List.pairwise_map, own, exists_exists_and_eq_and] at arrived
  simp only [Arrived, List.mem_map, List.pairwise_map, own', exists_exists_and_eq_and]
  exact arrived

theorem arrived_waits {sites : List SyncSite} {f : SyncSite → Site} (own : ∀ sync, (f sync).arrived = sync.arrived) {r : Regs}
    (arrived : Arrived (sites.map f) r) (lane : Fin 64) : r.exec[lane] = true ↔ ∃ site, WaitsAt sites r lane site := by
  rw [arrived.1 lane]
  simp only [List.mem_map, exists_exists_and_eq_and, own, WaitsAt]

/-- A lane waits at one site. -/
theorem arrived_split {sites : List SyncSite} {regs : MeetingRegs} {open_ : Nat} {r : Regs} (arrived : Arrived (gateSites sites regs open_) r) :
    sites.Pairwise fun a b => ∀ lane, r.mask a.arrived lane = true → r.mask b.arrived lane = false := by
  have split_ := arrived.2
  rw [gateSites, List.pairwise_map] at split_
  exact split_

/-- So the masks that the lanes name are a function of the lane. -/
theorem site_members {sites : List SyncSite} {r : Regs}
    (split_ : sites.Pairwise fun a b => ∀ lane, r.mask a.arrived lane = true → r.mask b.arrived lane = false) :
    ∃ members : Fin 64 → Word, ∀ lane site, WaitsAt sites r lane site → members lane = r.vsrc lane site.members := by
  have one : ∀ lane, ∃ mask, ∀ site, WaitsAt sites r lane site → mask = r.vsrc lane site.members := by
    intro lane
    induction split_ with
    | nil => exact ⟨0, fun site waits => absurd waits.1 List.not_mem_nil⟩
    | @cons first rest apart _ known =>
      by_cases on : r.mask first.arrived lane = true
      · refine ⟨r.vsrc lane first.members, fun site waits => ?_⟩
        rcases List.mem_cons.mp waits.1 with rfl | later
        · rfl
        · exact absurd waits.2 (by rw [apart site later lane on]; exact Bool.false_ne_true)
      · obtain ⟨mask, named⟩ := known
        refine ⟨mask, fun site waits => ?_⟩
        rcases List.mem_cons.mp waits.1 with rfl | later
        · exact absurd waits.2 on
        · exact named site ⟨later, waits.2⟩
  choose members named using one
  exact ⟨members, named⟩

/-- The list of PTX is that of the lanes with which the rows combine a lane. -/
theorem performed_together {Op : Type} [DecidableEq Op] {elect : Bool} {op : Op} {state : Fin 64 → LaneAt Op} {r : Regs} {lane : Fin 64}
    {members : Fin 64 → Word} {mask : Word} {found : List (Fin 32)} (waits : state lane = .waiting op mask)
    (goes : verdictAt elect state lane = .go found)
    (same : ∀ other : Fin 64, other ∈ together r members lane ↔ other.val / 32 = lane.val / 32 ∧ (⟨other.val % 32, by omega⟩ : Fin 32) ∈ found) :
    performedWith elect state lane = together r members lane := by
  obtain ⟨-, -, sorted⟩ := (verdict_at elect state lane op mask waits found).mp goes
  have up : found.Pairwise (· < ·) := by rw [sorted]; exact (List.pairwise_lt_finRange 32).filter _
  unfold performedWith
  simp only [goes]
  have sortedTogether : (together r members lane).Pairwise (· < ·) := by
    unfold together membersOf
    exact (List.pairwise_lt_finRange 64).filter _
  refine increasing_unique ?_ sortedTogether fun other => ?_
  · refine List.pairwise_map.mpr (up.imp fun {a b} less => ?_)
    have less : a.val < b.val := less
    exact Fin.mk_lt_mk.mpr (by omega)
  · rw [same other, List.mem_map]
    constructor
    · rintro ⟨low, member, rfl⟩
      have small := low.isLt
      refine ⟨by simp only; omega, ?_⟩
      convert member using 2
      simp only
      omega
    · rintro ⟨near, member⟩
      exact ⟨_, member, Fin.ext (by simp only; omega)⟩

/-- A row behind the gate. `mid` has the registers between both. -/
theorem sync_row {program : Program} {target : Target} {g : Group} {i : Fin waves} {own : Space → Nat → Prop} {start : Machine Group waves}
    {sites : List SyncSite} {regs : MeetingRegs} {body : List Instr} {vregs sregs : List Nat} {t passed open_ pc gate go hold stop : Nat} {post : Regs → Regs → Prop}
    (elect : Bool) (meets : Meets regs body vregs sregs sites post)
    (placed : SyncRowAt program target sites regs body vregs sregs t passed open_ pc gate go hold stop)
    (running : (start.wave g i).status = .running) (here : (start.wave g i).pc = pc) :
    Reaches program g i own start 1 gate (Decided program target g i own sites regs t passed open_ hold stop elect fun groups r final =>
      ∃ mid : Regs, (∀ lane site, WaitsAt sites r lane site ↔ WaitsAt sites mid lane site) ∧
        (∀ site ∈ sites, ∀ operand ∈ site.members :: site.words, ∀ lane, mid.vsrc lane operand = r.vsrc lane operand) ∧ post mid final ∧
        ∀ members : Fin 64 → Word, (∀ lane site, WaitsAt sites r lane site → members lane = r.vsrc lane site.members) →
          ∀ lane site, WaitsAt sites r lane site → groups lane = together mid members lane) := by
  refine (rendezvous_expected program target g i own start sites regs t passed open_ pc gate go hold placed.rendezvous placed.gate running here).weaken
    fun m _ rests gated => ?_
  intro arrived some_ Op _ op state shows
  let r := (m.wave g i).regs
  obtain ⟨list, mid, spaced, goes, holds, exec, arrivedMid, vgprs, sgprs, decide_⟩ := gated arrived some_
  have place := arrived_waits (f := fun sync => (sync.gate open_).site regs.c regs.q) (fun _ => rfl) arrived
  have all : (∀ lane : Fin 64, r.exec[lane] = true → mid.mask open_ lane = true) ↔
      ∀ lane : Fin 64, r.exec[lane] = true → ∃ found, verdictAt elect state lane = .go found := by
    constructor
    · intro every lane on
      exact ((decide_ Op elect op state shows lane on).1.mp (every lane on)) lane rfl rfl
    · intro every lane on
      refine (decide_ Op elect op state shows lane on).1.mpr fun other _ same => every other ?_
      obtain ⟨site, waits⟩ := (place lane).mp on
      obtain ⟨site', waits', _⟩ := (shows.waits other _).mp (same.trans ((shows.waits lane _).mpr ⟨site, waits, rfl⟩))
      exact (place other).mpr ⟨site', waits'⟩
  refine ⟨fun every => ?_, fun some' => ⟨list, mid, spaced, holds fun every => some' (all.mp every), exec, vgprs, sgprs⟩⟩
  have placeMid := arrived_waits (f := fun sync => (sync.gate open_).site regs.c regs.q) (fun _ => rfl) arrivedMid
  have first := goes (all.mpr every)
  obtain ⟨row, loop, top, bottom, leave, gap, meeting⟩ := placed.meeting
  have liveMid : ∃ lane : Fin 64, mid.exec[lane] = true := by rw [exec]; exact some_
  -- The pair of a site is no register of the gate.
  have arrivedSame : ∀ site ∈ sites, ∀ lane, mid.mask site.arrived lane = r.mask site.arrived lane := fun site member lane => by
    have inside : (site.gate open_).site regs.c regs.q ∈ gateSites sites regs open_ := List.mem_map_of_mem member
    have row := placed.rendezvous.fit.row site.arrived (List.mem_cons_of_mem _ (List.mem_map_of_mem inside))
    have keep := (placed.rendezvous.fit.gather _ inside).kept site.arrived (List.mem_cons_of_mem _ (List.mem_map_of_mem inside))
    have entered := placed.rendezvous.fit.lanes
    have apartEntered : site.arrived ≠ regs.entered := fun same => entered.2.2.2 (same ▸ List.mem_map_of_mem inside)
    have apartOpen := placed.rendezvous.kept site member
    have scratch := placed.rendezvous.fit.pair
    have openEven := ((placed.rendezvous.fit.scatter _ inside).even (open_, regs.q + 2) (by simp [SyncSite.gate, SyncSite.site])).1
    have big : @Eq Nat execReg 126 := rfl
    dsimp only at openEven
    refine mask_eq _ _ _ _ (sgprs _ ?_) (sgprs _ ?_) <;> rw [List.mem_append, not_or]
    · exact ⟨row.1, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega⟩
    · exact ⟨row.2, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega⟩
  have waitsSame : ∀ lane site, WaitsAt sites r lane site ↔ WaitsAt sites mid lane site := fun lane site =>
    and_congr_right fun member => by rw [arrivedSame site member]
  have operandSame : ∀ site ∈ sites, ∀ operand ∈ site.members :: site.words, ∀ lane, mid.vsrc lane operand = r.vsrc lane operand := by
    intro site member operand inside lane
    obtain ⟨other, free⟩ := placed.operands site member operand inside
    cases operand with
    | vgpr index => simp only [Regs.vsrc]; rw [vgprs index fun same => other (by rw [← same])]
    | scalar source =>
      cases source with
      | reg index => exact sgprs index (free index rfl)
      | _ => rfl
  -- The registers at the end are the same for every machine that comes to the row.
  have arrivedRow : Arrived (sites.map (·.site regs.c regs.q)) mid := arrived_moves (fun _ => rfl) (fun _ => rfl) arrivedMid
  let w : Wave := { (m.wave g i) with regs := mid, pc := go }
  obtain ⟨rest, final, walk, spacedRest, execFinal, after⟩ := meets program target row loop top bottom leave stop placed.rendezvous.low.1 placed.fits meeting
    { w with pc := row } rests.running rfl arrivedRow liveMid
  have walk := ((run_idle Instr.maxStates mid).walk gap w rests.running rfl rfl).append walk
  refine ⟨list ++ (idle Instr.maxStates ++ rest), final, ?_, ?_, execFinal.trans exec, mid, waitsSame, operandSame, after, fun members given lane site waits => ?_⟩
  · rw [← List.append_assoc]; exact joined_expected target list rest spaced spacedRest
  · rw [List.length_append]
    refine first.append fun there _ restsThere same => ?_
    have whole : there.wave g i = w := same_idle_wave same restsThere.pc (restsThere.running.trans rests.running.symm) restsThere.idle rests.idle
    have walkThere : Walk program (there.wave g i) (idle Instr.maxStates ++ rest) { w with regs := final, pc := stop } := by rw [whole]; exact walk
    exact walk_reaches_expected program g i own there _ _ (by rw [restsThere.pc]; exact restsThere) walkThere rests.running rests.idle
  · have on := (place lane).mpr ⟨site, waits⟩
    obtain ⟨found, goes⟩ := every lane on
    have waiting := (shows.waits lane _).mpr ⟨site, waits, rfl⟩
    have open_ := all.mpr every lane on
    rw [performed_together (r := r) (members := members) waiting goes ((decide_ Op elect op state shows lane on).2 open_ found goes members given)]
    unfold together
    rw [exec]

theorem redux_expected : ReduxExpected Group waves := by
  intro program target g i own start op signed temp regs sites t passed open_ pc gate go hold stop apart avoids avoidsSource shape placed running here
  refine (sync_row false (site_reduce_expected op signed temp regs sites apart avoids avoidsSource shape) placed running here).weaken
    fun m _ _ decided arrived some_ Op _ op' state shows => ?_
  obtain ⟨goes, stays⟩ := decided arrived some_ Op op' state shows
  refine ⟨fun every => ?_, stays⟩
  obtain ⟨list, final, spaced, reaches, exec, mid, waits, operands, result, groups⟩ := goes every
  refine ⟨list, final, spaced, reaches, exec, fun value given lane site at_ dst same => ?_⟩
  obtain ⟨members, named⟩ := site_members (arrived_split arrived)
  rw [groups members named lane site at_]
  refine result members value (fun other site' there => ?_) lane site ((waits lane site).mp at_) dst same
  have there := (waits other site').mpr there
  refine ⟨(named other site' there).trans (operands site' there.1 _ List.mem_cons_self other).symm, fun a word => ?_⟩
  rw [given other site' there a word]
  exact (operands site' there.1 a (by simp [word]) other).symm

theorem redux_float_expected : ReduxFloatExpected Group waves := by
  intro program target g i own start least abs temp regs sites t passed open_ pc gate go hold stop apart avoids avoidsSource avoidsTemp shape placed running here
  refine (sync_row false (site_reduce_float_expected target least abs temp regs sites apart avoids avoidsSource avoidsTemp shape) placed running here).weaken
    fun m _ _ decided arrived some_ Op _ op' state shows => ?_
  obtain ⟨goes, stays⟩ := decided arrived some_ Op op' state shows
  refine ⟨fun every => ?_, stays⟩
  obtain ⟨list, final, spaced, reaches, exec, mid, waits, operands, result, groups⟩ := goes every
  refine ⟨list, final, spaced, reaches, exec, fun value values given lane site at_ dst same numbers => ?_⟩
  obtain ⟨members, named⟩ := site_members (arrived_split arrived)
  rw [groups members named lane site at_] at numbers ⊢
  refine result members value values (fun other site' there => ?_) lane site ((waits lane site).mp at_) dst same numbers
  have there := (waits other site').mpr there
  refine ⟨(named other site' there).trans (operands site' there.1 _ List.mem_cons_self other).symm, fun a word => ?_⟩
  rw [given other site' there a word]
  exact (operands site' there.1 a (by simp [word]) other).symm

end AMDGPU.Lowering.Rows
