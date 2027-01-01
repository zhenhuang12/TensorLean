import AMDGPU.Symbolic.Meaning.MixedGroups
import AMDGPU.Symbolic.MetaTheory.MixedRuns

/-!
A grid in which every workgroup follows a symbolic run of its own is correct, whatever word remains where lanes
of one wave store different words to one LDS address. Every history of LDS has a plan, and the plans are a
family of `Plan.Choices`.
-/

namespace AMDGPU.Symbolic

variable {Group : Type} {waves : Nat} {launch : Launch Group waves} {program : Program} {access : Access}
  {bounds : List Nat}

/-- Every workgroup has a history. -/
theorem group_history_nonempty {G : Group → Graph} {events : Group → List Event} (wf : ∀ g, (G g).Wf)
    (time : ∀ g, ∃ bounds, timely (G g) bounds (events g) = true)
    (words : ∀ g lds interval, Words (historyStores launch (G g) (events g) g lds interval)) :
    Nonempty (GroupHistory launch G events) := by
  have each (g : Group) := Lands.extend (n := 0) (wf g) (time g).choose_spec (words g)
    (lds := fun _ => launch.lds g) rfl fun _ less => absurd less (Nat.not_lt_zero _)
  exact ⟨fun g => (each g).choose, fun g => (each g).choose_spec.2⟩

theorem groupEnv_same {G : Group → Graph} {events : Group → List Event} (lds : Group → Nat → Memory) (g : Group)
    (i : Fin waves) (interval : Nat) :
    (planEnv (groupHistoryPlan launch G events lds) launch g i).SameUntil interval
      (historyEnv launch g i (lds g)) := ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun _ _ => rfl⟩

variable {G : Group → Graph} {events : Group → List Event}

/-- Every event holds in the plan of a history. -/
theorem MixedGroupFacts.holds (facts : MixedGroupFacts launch access G events) (c : GroupHistory launch G events) (g : Group)
    (wf : (G g).Wf) (time : timely (G g) bounds (events g) = true) (i : Fin waves) :
    ∀ event ∈ events g, event.HoldsWith (groupHistoryPlan launch G events c.1) mixedCells access g i
      (planEnv (groupHistoryPlan launch G events c.1) launch g i) (G g) := by
  intro event member
  have ok := facts.safe c g i event member
  have same := groupEnv_same (launch := launch) (G := G) (events := events) c.1 g i
  cases event with
  | check required => exact (checked_env wf time (same _) required).mpr ok
  | decided condition taken =>
    change (_ != _) = _
    rw [value_env wf time (same _)]
    exact ok
  | unwaited => exact facts.waited g _ _ _ _ member
  | update | readback => exact ok.elim
  | access interval op =>
    have plain := (timely_access time member).1
    have listed : (interval, op.denote (historyEnv launch g i (c.1 g)) (G g)) ∈
        operations (historyEnv launch g i (c.1 g)) (G g) (events g) :=
      (mem_operations time).mpr ⟨interval, op, member, by
        rw [show (historyEnv launch g i (c.1 g)).start = 0 from rfl, Nat.zero_add]⟩
    change Plan.OpValid _ access g i (0 + interval) _ ∨ Plan.ShareValid _ _ access g i (0 + interval) _
    rw [Nat.zero_add, access_env wf time (same interval) member]
    generalize eq : op.denote (historyEnv launch g i (c.1 g)) (G g) = pending at ok listed
    have late : pending.isLate = false := eq ▸ SymOp.denote_plain plain
    obtain ⟨allowed, unwritten⟩ := ok
    rw [eq] at allowed unwritten
    have toLds : ∀ entry ∈ pending.stores .lds, (⟨entry.1, pending.size, entry.2⟩ : Stored) ∈
        historyStores launch (G g) (events g) g (c.1 g) interval i := fun entry stored =>
      List.mem_flatMap.mpr ⟨_, listed, by rw [ite_eq_left rfl]; exact List.mem_map_of_mem stored⟩
    have global : ∀ entry ∈ pending.stores .global, ∀ k < pending.size,
        (groupHistoryPlan launch G events c.1).Owned g i interval .global (entry.1 + k) ∧
        (groupHistoryPlan launch G events c.1).target g interval .global (entry.1 + k) = wordByte entry.2 k := by
      intro entry stored k small
      have covers : At ⟨entry.1, pending.size, entry.2⟩ (entry.1 + k) :=
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left small _⟩
      have inside : (⟨entry.1, pending.size, entry.2⟩ : Stored) ∈ (groupStoresUnder launch G events c.1).global (g, i) :=
        List.mem_flatMap.mpr ⟨_, listed, List.mem_map_of_mem stored⟩
      refine ⟨writer_written (facts.oneGlobal c) inside covers,
        (landed_written (facts.oneGlobal c) _ inside covers).trans ?_⟩
      rw [byteOf, Nat.add_sub_cancel_left]
    by_cases none : pending.stores .lds = []
    · left
      refine ⟨allowed, ?_, ?_, late⟩
      · rintro ⟨space, address⟩ read k small
        have free := unwritten _ read
        cases space
        · have free : ∀ w, ∀ entry ∈ (groupStoresUnder launch G events c.1).global w, ¬At entry (address + k) :=
            fun w entry used => free w entry used k small
          exact ⟨writer_free free, landed_frame _ free⟩
        · have free : ∀ j, ∀ entry ∈ historyStores launch (G g) (events g) g (c.1 g) interval j,
              ¬At entry (address + k) := fun j entry used => free j entry used k small
          exact ⟨writer_free free, ((c.2 g).settles interval).free _ free⟩
      · intro space entry stored k small
        cases space
        · exact global entry stored k small
        · rw [none] at stored; cases stored
    · right
      refine ⟨allowed, eq ▸ SymOp.stores_reads plain (eq ▸ none), fun space entry stored => ?_, late⟩
      cases space
      · exact .inl (global entry stored)
      · exact .inr (.inr (.inl ⟨rfl, fun k small => ⟨writer_owner (facts.owner g (c.1 g) interval) (toLds entry stored)
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left small _⟩, trivial⟩⟩))

/-- Symbolic runs to the program end, one for each workgroup, give a family of plans, one for each history of
LDS. -/
theorem mixed_group_choices [Fintype Group] {start : Machine Group waves} {code : Code} (of : code.Of program)
    {known : List (SReg × Word)} {pc limit : Nat} {last : Group → SymPoint} {events : Group → List Event}
    (ends : ∀ g, Ends code known pc (last g) (events g))
    (facts : MixedGroupFacts launch access (fun g => (last g).regs.graph) events)
    (global : start.global = launch.global) (lds : start.lds = launch.lds)
    (stale : ∀ cache g byte value, ¬start.stale cache g byte value)
    (enter : ∀ c : GroupHistory launch (fun g => (last g).regs.graph) events,
      EnteredWith (groupHistoryPlan launch (fun g => (last g).regs.graph) events c.1) mixedCells program access start launch pc
        known limit) :
    ∃ steps, ∃ path : GroupHistory launch (fun g => (last g).regs.graph) events → Plan.Path Group waves,
      (∀ c g i, (path c).length g i ≤ steps) ∧
      Plan.Choices (fun c => groupHistoryPlan launch (fun g => (last g).regs.graph) events c.1) (fun _ => mixedCells)
        path program access start := by
  choose steps decisions ran using fun g => (ends g).ran
  choose bounds time using fun g => (ends g).time
  have wf (g) := (ends g).wf
  have finished (g) := (ends g).finished
  have all : ∀ (c : GroupHistory launch (fun g => (last g).regs.graph) events) g i, ∃ count ≤ limit + Finset.univ.sup steps, ∃ silent y,
      ∃ point : Nat → Point, (∀ entry ∈ silent, (∀ space, entry.2.placed space = []) ∧
        ∀ read ∈ entry.2.reads, read.1 ≠ .lds) ∧
      Points ((groupHistoryPlan launch (fun g => (last g).regs.graph) events c.1).NextSettled mixedCells program access g i) count
        { regs := (start.wave g i).regs, pc := (start.wave g i).pc }
        (silent ++ operations (historyEnv launch g i (c.1 g)) (last g).regs.graph (events g)) y point ∧
      y.finished = true ∧ y.interval = (last g).interval := by
    intro c g i
    obtain ⟨count, few, silent, x, none, first, here⟩ := (enter c).reaches g i
    obtain ⟨count', few', y, second, final⟩ := run_sound_with (C := mixedCells) of ⟨rfl, rfl, rfl⟩ (steps g) here rfl (ran g)
      (facts.holds c g (wf g) (time g) i)
    have same : operations (planEnv (groupHistoryPlan launch (fun g => (last g).regs.graph) events c.1) launch g i) (last g).regs.graph
        (events g) = operations (historyEnv launch g i (c.1 g)) (last g).regs.graph (events g) := by
      refine List.filterMap_congr fun event member => ?_
      have plain := timely_plain (time g) event member
      cases event with
      | access interval op =>
        exact congrArg (fun pending => some (0 + interval, pending))
          (access_env (wf g) (time g) (groupEnv_same c.1 g i interval) member)
      | update | readback => exact plain.elim
      | unwaited => exact absurd member (facts.waited g _ _ _ _)
      | check | decided => rfl
    rw [same] at second
    obtain ⟨point, points⟩ := (first.append second).points
    have := Finset.le_sup (f := steps) (Finset.mem_univ g)
    exact ⟨_, by omega, silent, y, point, none, points, final.finished.trans (finished g),
      final.interval.trans (Nat.zero_add _)⟩
  choose count few silent y point none points done interval using all
  have ended (c) (g) (i) : (point c g i (count c g i)).issued =
      ((silent c g i ++ operations (historyEnv launch g i (c.1 g)) (last g).regs.graph (events g)).map Prod.snd).reverse := by
    rw [(points c g i).last, (points c g i).issued, List.append_nil]
  have issued {c g i entry} (member : entry ∈ operations (historyEnv launch g i (c.1 g)) (last g).regs.graph (events g)) :
      entry.2 ∈ (point c g i (count c g i)).issued := by
    rw [ended, List.mem_reverse]
    exact List.mem_map_of_mem (List.mem_append_right _ member)
  refine ⟨_, fun c => ⟨point c, count c, fun g => (last g).interval⟩, few, { valid := fun c => ?_, adapts := ?_ }⟩
  · exact {
      waves_start := fun g i => by
        dsimp only; rw [(points c g i).first]
        exact ((enter c).wave g i).trans (by simp [Point.launch])
      points_start := fun g i => by dsimp only; rw [(points c g i).first]
      global_start := global.symm
      lds_start := fun g => (c.2 g).start.trans (congrFun lds.symm g)
      next := fun g i k less => ((points c g i).next k less).1
      finished := fun g i => by dsimp only; rw [(points c g i).last]; exact done c g i
      barriers := fun g i => by dsimp only; rw [(points c g i).last]; exact (interval c g i).le
      stale_start := stale
      reads_apart := fun _ _ _ _ _ _ => .inl ⟨rfl, rfl, rfl⟩
      stores_apart := fun _ _ _ _ _ _ => rfl
      cells_apart := fun _ shared => absurd rfl shared
      cells_covered := fun _ shared => absurd rfl shared
      sums := fun _ _ _ sum => nomatch sum
      global_covered := fun byte _ => by
        by_cases free : ∀ w, ∀ entry ∈ (groupStoresUnder launch (fun g => (last g).regs.graph) events c.1).global w, ¬At entry byte
        · exact .inl (landed_frame _ free)
        · simp only [not_forall, not_not] at free
          obtain ⟨⟨g, i⟩, entry, member, covers⟩ := free
          obtain ⟨op, listed, stored⟩ := List.mem_flatMap.mp member
          exact .inr ⟨g, i, op.2, issued listed, storesAt_of_entry ⟨entry, stored, covers⟩⟩
      lds_covered := fun g t _ byte => by
        by_cases free : ∀ i, ∀ entry ∈ historyStores launch (last g).regs.graph (events g) g (c.1 g) t i, ¬At entry byte
        · exact .inl (((c.2 g).settles t).free byte free)
        · simp only [not_forall, not_not] at free
          obtain ⟨i, entry, member, covers⟩ := free
          obtain ⟨op, listed, stored⟩ := List.mem_flatMap.mp member
          split at stored
          · obtain ⟨k, le, here, leaves, recent⟩ := (points c g i).passes rfl
              (List.mem_append_right _ listed) ‹_›
            exact .inr ⟨i, k, le, here, leaves, op.2, recent, storesAt_of_entry ⟨entry, stored, covers⟩⟩
          · cases stored
      mixed_lands := fun g i n less changed op carried => by
        rw [((points c g i).next n less).2 changed] at carried; cases carried
      mixed_once := fun g i n less op recent byte _ stores old member covers => by
        obtain ⟨before, after, split, earlier⟩ := (points c g i).order (fun k less => ((points c g i).next k less).2) n less op recent
        rcases earlier old member with ⟨early, _⟩ | listed
        · cases early
        have once : StoresOnce (silent c g i ++
            operations (historyEnv launch g i (c.1 g)) (last g).regs.graph (events g)) := by
          refine List.pairwise_append.mpr ⟨?_, facts.once g i (c.1 g), fun a first b _ _ byte _ store => ?_⟩
          · refine List.pairwise_of_forall_mem_list fun a first b _ _ byte _ store => ?_
            obtain ⟨entry, stored, _⟩ := store
            rw [(none c g i a first).1] at stored; cases stored
          · obtain ⟨entry, stored, _⟩ := store
            rw [(none c g i a first).1] at stored; cases stored
        rw [split] at once
        exact (List.pairwise_append.mp once).2.2 _ listed _ List.mem_cons_self rfl byte stores covers }
  · intro c g i n less op order recent mixed perm
    classical
    obtain ⟨byte, -, stores⟩ := mixed
    dsimp only at less recent ⊢
    obtain ⟨before, after, split, -⟩ := (points c g i).order (fun k less => ((points c g i).next k less).2) n less op recent
    generalize (point c g i n).interval = t at split ⊢
    have listed : (t, op) ∈ operations (historyEnv launch g i (c.1 g)) (last g).regs.graph (events g) := by
      have : (t, op) ∈ silent c g i ++ operations (historyEnv launch g i (c.1 g)) (last g).regs.graph (events g) := by
        rw [split]; exact List.mem_append_right _ List.mem_cons_self
      refine (List.mem_append.mp this).resolve_left fun silently => ?_
      obtain ⟨entry, stored, _⟩ := stores
      rw [(none c g i _ silently).1] at stored; cases stored
    have perm : order.Perm (op.stores .lds) := by
      obtain ⟨event, -, eq⟩ := List.mem_filterMap.mp listed
      cases event with
      | access | update | readback =>
        cases Option.some.inj eq
        rwa [SymOp.puts_eq] at perm
      | _ => cases eq
    let changed : Nat → Memory := Function.update (c.1 g) (t + 1) ((c.1 g (t + 1)).put op.size order)
    have old {k} (le : k ≤ t) : changed k = c.1 g k := Function.update_of_ne (by omega) ..
    obtain ⟨whole, kept, lands⟩ := Lands.extend (n := t + 1) (lds := changed) (wf g) (time g) (facts.words g)
      ((old (Nat.zero_le _)).trans (c.2 g).start) fun interval below => by
        rw [historyStores_congr (wf g) (time g) fun k le => old (by omega), old (by omega)]
        by_cases now : interval = t
        · subst now
          rw [show changed (interval + 1) = _ from Function.update_self ..]
          exact ((c.2 g).settles interval).put (facts.words g _ _) (fun entry stored =>
            List.mem_flatMap.mpr ⟨_, listed, by rw [ite_eq_left rfl]; exact stored⟩) perm
        · rw [old (by omega)]
          exact (c.2 g).settles interval
    refine ⟨⟨Function.update c.1 g whole, fun h => ?_⟩, fun h interval other => ?_, ?_⟩
    · by_cases same : h = g
      · subst same; rw [Function.update_self]; exact lands
      · rw [Function.update_of_ne same]; exact c.2 h
    · change Function.update c.1 g whole h interval = c.1 h interval
      by_cases same : h = g
      · subst same
        have le := other.resolve_left (not_not.mpr rfl)
        rw [Function.update_self, kept _ (by omega), old le]
      · rw [Function.update_of_ne same]
    · change Function.update c.1 g whole g (t + 1) = _
      rw [Function.update_self, kept _ (Nat.le_refl _)]
      exact Function.update_self ..

end AMDGPU.Symbolic
