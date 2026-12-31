import AMDGPU.Symbolic.Meaning.MixedRuns
import AMDGPU.Symbolic.MetaTheory.MixedSteps
import AMDGPU.Symbolic.MetaTheory.StoredRuns

/-!
A symbolic run whose lanes may store different words to one LDS address is correct for the grid, whatever
word remains. Every history of LDS has a plan, and the plans are a family of `Plan.Choices`.
-/

namespace AMDGPU.Symbolic

section Memory

variable {ι : Type} {stores : ι → List Stored}

open Classical in
/-- Some word stored at an address. -/
noncomputable def pickWord (stores : ι → List Stored) (address : Nat) : Word :=
  if h : ∃ entry, (∃ i, entry ∈ stores i) ∧ entry.address = address then h.choose.value else 0

open Classical in
/-- Memory with a stored word at every stored address. -/
noncomputable def land (stores : ι → List Stored) (before : Memory) : Memory := fun byte =>
  if ∃ entry, (∃ i, entry ∈ stores i) ∧ entry.address = byte / 4 * 4 then
    wordByte (pickWord stores (byte / 4 * 4)) (byte % 4) else before byte

theorem settles_land (words : Words stores) (before : Memory) : Settles stores before (land stores before) where
  free byte free := by
    refine ite_eq_right ?_
    rintro ⟨entry, ⟨i, member⟩, same⟩
    have := (words i entry member).1
    exact free i entry member ⟨by omega, by omega⟩
  taken i entry member := by
    have some : ∃ other, (∃ i, other ∈ stores i) ∧ other.address = entry.address := ⟨entry, ⟨i, member⟩, rfl⟩
    obtain ⟨⟨j, listed⟩, same⟩ := some.choose_spec
    refine ⟨j, some.choose, listed, same, fun k small => ?_⟩
    have aligned := (words i entry member).2
    unfold land
    rw [show (entry.address + k) / 4 * 4 = entry.address by omega, show (entry.address + k) % 4 = k by omega,
      ite_eq_left some, pickWord, dite_eq_left some]

theorem writer_owner (one : OneOwner stores) {i : ι} {entry : Stored} (member : entry ∈ stores i) {byte : Nat}
    (covers : At entry byte) : writer stores byte = some i := by
  have h : ∃ i, ∃ entry ∈ stores i, At entry byte := ⟨i, entry, member, covers⟩
  unfold writer
  rw [dite_eq_left h]
  obtain ⟨other, member', covers'⟩ := h.choose_spec
  exact congrArg some (one _ i other member' entry member byte covers' covers)

/-- A store that lands in any order leaves a memory that all stores of the interval may leave. -/
theorem Settles.put (words : Words stores) {before after : Memory} (settles : Settles stores before after)
    {i : ι} {op : Pending} (listed : ∀ entry ∈ entriesOf op .lds, entry ∈ stores i)
    {order : List (Nat × Word)} (perm : order.Perm (op.stores .lds)) :
    Settles stores before (after.put op.size order) := by
  have entry_ok {entry : Nat × Word} (member : entry ∈ op.stores .lds) :
      (⟨entry.1, op.size, entry.2⟩ : Stored) ∈ stores i ∧ op.size = 4 ∧ entry.1 % 4 = 0 := by
    have here := listed _ (List.mem_map_of_mem member)
    exact ⟨here, words i _ here⟩
  refine ⟨fun byte free => ?_, fun j entry member => ?_⟩
  · exact (Memory.put_apart op.size order byte after fun entry inside covers =>
      free i _ (entry_ok (perm.subset inside)).1 covers).trans (settles.free byte free)
  · obtain ⟨wide, aligned⟩ := words j entry member
    have cells : ∀ other ∈ order, (other.1 = entry.address ∧ op.size = 4 ∧
          (entry.address, other.2) ∈ op.stores .lds) ∨
        ∀ k < 4, ¬(other.1 ≤ entry.address + k ∧ entry.address + k < other.1 + op.size) := by
      intro other inside
      have inside := perm.subset inside
      obtain ⟨-, size, aligned'⟩ := entry_ok inside
      by_cases same : other.1 = entry.address
      · exact .inl ⟨same, size, same ▸ inside⟩
      · exact .inr fun k small covers => same (by omega)
    rcases Memory.put_cell (fun value => (entry.address, value) ∈ op.stores .lds) op.size entry.address 4 order
      after cells with ⟨kept, -⟩ | ⟨value, stored, holds⟩
    · obtain ⟨j', last, member', same, bytes⟩ := settles.taken j entry member
      exact ⟨j', last, member', same, fun k small => (kept k small).trans (bytes k small)⟩
    · exact ⟨i, _, (entry_ok stored).1, rfl, holds⟩

end Memory

section Histories

variable {Group : Type} {waves : Nat} {launch : Launch Group waves} {G : Graph} {bounds : List Nat}
  {events : List Event}

theorem historyStores_congr (wf : G.Wf) (time : timely G bounds events = true) {g : Group}
    {lds lds' : Nat → Memory} {interval : Nat} (same : ∀ k ≤ interval, lds k = lds' k) :
    historyStores launch G events g lds interval = historyStores launch G events g lds' interval :=
  funext fun _ => ldsStoresIn_congr wf time (waveEnv_same same)

/-- A history that is kept up to an interval `n + count` and goes on with any word that is stored. -/
noncomputable def continued (launch : Launch Group waves) (G : Graph) (events : List Event) (g : Group)
    (lds : Nat → Memory) (n : Nat) : Nat → Nat → Memory
  | 0 => lds
  | count + 1 =>
    let before := continued launch G events g lds n count
    fun k => if k ≤ n + count then before k else
      land (historyStores launch G events g before (n + count)) (before (n + count))

theorem continued_stable (g : Group) (lds : Nat → Memory) (n : Nat) {k m : Nat} (le : k ≤ n + m) :
    ∀ more, continued launch G events g lds n (m + more) k = continued launch G events g lds n m k
  | 0 => rfl
  | more + 1 => (ite_eq_left (show k ≤ n + (m + more) by omega)).trans (continued_stable g lds n le more)

/-- A history up to interval `n` belongs to a whole one. -/
theorem Lands.extend (wf : G.Wf) (time : timely G bounds events = true) {g : Group}
    (words : ∀ lds interval, Words (historyStores launch G events g lds interval)) {lds : Nat → Memory}
    {n : Nat} (start : lds 0 = launch.lds g) (settled : ∀ interval < n,
      Settles (historyStores launch G events g lds interval) (lds interval) (lds (interval + 1))) :
    ∃ whole, (∀ k ≤ n, whole k = lds k) ∧ Lands launch G events g whole := by
  let whole (k : Nat) : Memory := continued launch G events g lds n k k
  have same (m k : Nat) (le : k ≤ n + m) : whole k = continued launch G events g lds n m k := by
    rcases Nat.le_total k m with less | less
    · obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le less
      exact (continued_stable g lds n (by omega) more).symm
    · obtain ⟨more, eq⟩ := Nat.exists_eq_add_of_le less
      change continued launch G events g lds n k k = _
      conv_lhs => arg 7; rw [eq]
      exact continued_stable g lds n le more
  have kept (k : Nat) (le : k ≤ n) : whole k = lds k := same 0 k (by omega)
  refine ⟨whole, kept, (kept 0 (Nat.zero_le _)).trans start, fun interval => ?_⟩
  by_cases early : interval < n
  · rw [historyStores_congr wf time fun k le => kept k (by omega), kept _ (by omega), kept _ (by omega)]
    exact settled interval early
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
    rw [historyStores_congr wf time fun k le => same m k le, same m _ (Nat.le_refl _), same (m + 1) (n + m + 1) (by omega)]
    have next : continued launch G events g lds n (m + 1) (n + m + 1) = land
        (historyStores launch G events g (continued launch G events g lds n m) (n + m))
        (continued launch G events g lds n m (n + m)) := ite_eq_right (by omega)
    rw [next]
    exact settles_land (words _ _) _

theorem history_nonempty (wf : G.Wf) (time : timely G bounds events = true)
    (words : ∀ g lds interval, Words (historyStores launch G events g lds interval)) :
    Nonempty (History launch G events) := by
  have each (g : Group) := Lands.extend (n := 0) wf time (words g) (lds := fun _ => launch.lds g) rfl
    fun _ less => absurd less (Nat.not_lt_zero _)
  exact ⟨fun g => (each g).choose, fun g => (each g).choose_spec.2⟩

end Histories

/-! ### The family of plans -/

section Family

variable {Group : Type} {waves : Nat} {launch : Launch Group waves} {program : Program} {access : Access}
  {bounds : List Nat} {events : List Event} {last : SymPoint}

/-- The stores of the waves under a history. -/
def storesUnder (launch : Launch Group waves) (G : Graph) (events : List Event)
    (lds : Group → Nat → Memory) : Stores Group waves where
  global := historyGlobal launch G events lds
  lds g := historyStores launch G events g (lds g)

/-- What is left to prove of the operations of a run. -/
structure MixedFacts (launch : Launch Group waves) (access : Access) (G : Graph) (events : List Event) :
    Prop where
  words : ∀ g lds interval, Words (historyStores launch G events g lds interval)
  owner : ∀ g lds interval, OneOwner (historyStores launch G events g lds interval)
  once : ∀ g i lds, StoresOnce (operations (historyEnv launch g i lds) G events)
  oneGlobal : ∀ c : History launch G events, OneWriter (historyGlobal launch G events c.1)
  safe : ∀ (c : History launch G events) g i, ∀ event ∈ events,
    event.Safe (storesUnder launch G events c.1) access g (historyEnv launch g i (c.1 g)) G
  /-- No LDS operation crosses a barrier. -/
  waited : Group → Fin waves → ∀ pc interval older ops, Event.unwaited pc interval older ops ∉ events

theorem SymOp.stores_reads {env : Env} {G : Graph} {op : SymOp} (plain : op.adds = false) {space : Space}
    (stores : (op.denote env G).stores space ≠ []) : (op.denote env G).reads = [] := by
  cases op with
  | store | nstore => rfl
  | rmw => cases plain
  | _ => exact absurd rfl stores

/-- The environment in which the run of a plan describes a wave. -/
def planEnv (P : Plan Group waves) (launch : Launch Group waves) (g : Group) (i : Fin waves) : Env where
  regs := launch.regs g i
  param _ := 0
  laneParam _ _ := 0
  global := P.globalStart
  final := P.globalEnd
  lds := P.ldsAt g
  start := 0

theorem planEnv_same (G : Graph) (lds : Group → Nat → Memory) (g : Group) (i : Fin waves) (interval : Nat) :
    (planEnv (historyPlan launch G events lds) launch g i).SameUntil interval
      (historyEnv launch g i (lds g)) := ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun _ _ => rfl⟩

variable {G : Graph}

/-- Every event holds in the plan of a history. -/
theorem MixedFacts.holds (facts : MixedFacts launch access G events) (wf : G.Wf)
    (time : timely G bounds events = true) (c : History launch G events) (g : Group) (i : Fin waves) :
    ∀ event ∈ events, event.HoldsWith (historyPlan launch G events c.1) mixedCells access g i
      (planEnv (historyPlan launch G events c.1) launch g i) G := by
  intro event member
  have ok := facts.safe c g i event member
  have same := planEnv_same (launch := launch) (events := events) G c.1 g i
  cases event with
  | check required => exact (checked_env wf time (same _) required).mpr ok
  | decided condition taken =>
    change (_ != _) = _
    rw [value_env wf time (same _)]
    exact ok
  | unwaited => exact facts.waited g i _ _ _ _ member
  | update | readback => exact ok.elim
  | access interval op =>
    have plain := (timely_access time member).1
    have listed : (interval, op.denote (historyEnv launch g i (c.1 g)) G) ∈
        operations (historyEnv launch g i (c.1 g)) G events :=
      (mem_operations time).mpr ⟨interval, op, member, by
        rw [show (historyEnv launch g i (c.1 g)).start = 0 from rfl, Nat.zero_add]⟩
    change Plan.OpValid _ access g i (0 + interval) _ ∨ Plan.ShareValid _ _ access g i (0 + interval) _
    rw [Nat.zero_add, access_env wf time (same interval) member]
    generalize eq : op.denote (historyEnv launch g i (c.1 g)) G = pending at ok listed
    have late : pending.isLate = false := eq ▸ SymOp.denote_plain plain
    obtain ⟨allowed, unwritten⟩ := ok
    rw [eq] at allowed unwritten
    have toLds : ∀ entry ∈ pending.stores .lds, (⟨entry.1, pending.size, entry.2⟩ : Stored) ∈
        historyStores launch G events g (c.1 g) interval i := fun entry stored =>
      List.mem_flatMap.mpr ⟨_, listed, by rw [ite_eq_left rfl]; exact List.mem_map_of_mem stored⟩
    have global : ∀ entry ∈ pending.stores .global, ∀ k < pending.size,
        (historyPlan launch G events c.1).Owned g i interval .global (entry.1 + k) ∧
        (historyPlan launch G events c.1).target g interval .global (entry.1 + k) = wordByte entry.2 k := by
      intro entry stored k small
      have covers : At ⟨entry.1, pending.size, entry.2⟩ (entry.1 + k) :=
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left small _⟩
      have inside : (⟨entry.1, pending.size, entry.2⟩ : Stored) ∈ historyGlobal launch G events c.1 (g, i) :=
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
        · have free : ∀ w, ∀ entry ∈ historyGlobal launch G events c.1 w, ¬At entry (address + k) :=
            fun w entry used => free w entry used k small
          exact ⟨writer_free free, landed_frame _ free⟩
        · have free : ∀ j, ∀ entry ∈ historyStores launch G events g (c.1 g) interval j,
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

/-- Every wave is present and reaches the start of the run in at most `limit` steps, with operations that
store nothing. This holds under every plan of the family. -/
structure EnteredWith (P : Plan Group waves) (program : Program) (access : Access)
    (start : Machine Group waves) (launch : Launch Group waves) (pc : Nat) (known : List (SReg × Word))
    (limit : Nat) : Prop where
  wave : ∀ g i, start.wave g i = { regs := (start.wave g i).regs, pc := (start.wave g i).pc }
  reaches : ∀ g i, ∃ count ≤ limit, ∃ ops y, (∀ entry ∈ ops, ∀ space, entry.2.placed space = []) ∧
    StepsBy (P.NextSettled mixedCells program access g i) count
      { regs := (start.wave g i).regs, pc := (start.wave g i).pc } ops y ∧
    ({ regs := .launch known, pc := pc } : SymPoint).Describes (planEnv P launch g i) y

/-- One symbolic run to the program end gives a family of plans, one for each history of LDS. -/
theorem mixed_choices {start : Machine Group waves} {code : Code} (of : code.Of program)
    {known : List (SReg × Word)} {pc steps limit : Nat} {decisions : List Bool}
    (ran : run code [] steps decisions { regs := .launch known, pc := pc } = .ok (last, events))
    (finished : last.finished = true) (wf : last.regs.graph.Wf)
    (time : timely last.regs.graph bounds events = true)
    (facts : MixedFacts launch access last.regs.graph events)
    (global : start.global = launch.global) (lds : start.lds = launch.lds)
    (stale : ∀ cache g byte value, ¬start.stale cache g byte value)
    (enter : ∀ c : History launch last.regs.graph events,
      EnteredWith (historyPlan launch last.regs.graph events c.1) program access start launch pc known limit) :
    ∃ path : History launch last.regs.graph events → Plan.Path Group waves,
      (∀ c g i, (path c).length g i ≤ limit + steps) ∧
      Plan.Choices (fun c => historyPlan launch last.regs.graph events c.1) (fun _ => mixedCells) path program
        access start := by
  have all : ∀ (c : History launch last.regs.graph events) g i, ∃ count ≤ limit + steps, ∃ silent y,
      ∃ point : Nat → Point, (∀ entry ∈ silent, ∀ space, entry.2.placed space = []) ∧
      Points ((historyPlan launch last.regs.graph events c.1).NextSettled mixedCells program access g i) count
        { regs := (start.wave g i).regs, pc := (start.wave g i).pc }
        (silent ++ operations (historyEnv launch g i (c.1 g)) last.regs.graph events) y point ∧
      y.finished = true ∧ y.interval = last.interval := by
    intro c g i
    obtain ⟨count, few, silent, x, none, first, here⟩ := (enter c).reaches g i
    obtain ⟨count', few', y, second, final⟩ := run_sound_with (C := mixedCells) of ⟨rfl, rfl, rfl⟩ steps here rfl ran
      (facts.holds wf time c g i)
    have same : operations (planEnv (historyPlan launch last.regs.graph events c.1) launch g i) last.regs.graph
        events = operations (historyEnv launch g i (c.1 g)) last.regs.graph events := by
      refine List.filterMap_congr fun event member => ?_
      have plain := timely_plain time event member
      cases event with
      | access interval op =>
        exact congrArg (fun pending => some (0 + interval, pending))
          (access_env wf time (planEnv_same _ c.1 g i interval) member)
      | update | readback => exact plain.elim
      | unwaited => exact absurd member (facts.waited g i _ _ _ _)
      | check | decided => rfl
    rw [same] at second
    obtain ⟨point, points⟩ := (first.append second).points
    exact ⟨_, by omega, silent, y, point, none, points, final.finished.trans finished,
      final.interval.trans (Nat.zero_add _)⟩
  choose count few silent y point none points done interval using all
  have ended (c) (g) (i) : (point c g i (count c g i)).issued =
      ((silent c g i ++ operations (historyEnv launch g i (c.1 g)) last.regs.graph events).map Prod.snd).reverse := by
    rw [(points c g i).last, (points c g i).issued, List.append_nil]
  have issued {c g i entry} (member : entry ∈ operations (historyEnv launch g i (c.1 g)) last.regs.graph events) :
      entry.2 ∈ (point c g i (count c g i)).issued := by
    rw [ended, List.mem_reverse]
    exact List.mem_map_of_mem (List.mem_append_right _ member)
  refine ⟨fun c => ⟨point c, count c, fun _ => last.interval⟩, few, { valid := fun c => ?_, adapts := ?_ }⟩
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
        by_cases free : ∀ w, ∀ entry ∈ historyGlobal launch last.regs.graph events c.1 w, ¬At entry byte
        · exact .inl (landed_frame _ free)
        · simp only [not_forall, not_not] at free
          obtain ⟨⟨g, i⟩, entry, member, covers⟩ := free
          obtain ⟨op, listed, stored⟩ := List.mem_flatMap.mp member
          exact .inr ⟨g, i, op.2, issued listed, storesAt_of_entry ⟨entry, stored, covers⟩⟩
      lds_covered := fun g t _ byte => by
        by_cases free : ∀ i, ∀ entry ∈ historyStores launch last.regs.graph events g (c.1 g) t i, ¬At entry byte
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
            operations (historyEnv launch g i (c.1 g)) last.regs.graph events) := by
          refine List.pairwise_append.mpr ⟨?_, facts.once g i (c.1 g), fun a first b _ _ byte _ store => ?_⟩
          · refine List.pairwise_of_forall_mem_list fun a first b _ _ byte _ store => ?_
            obtain ⟨entry, stored, _⟩ := store
            rw [none c g i a first] at stored; cases stored
          · obtain ⟨entry, stored, _⟩ := store
            rw [none c g i a first] at stored; cases stored
        rw [split] at once
        exact (List.pairwise_append.mp once).2.2 _ listed _ List.mem_cons_self rfl byte stores covers }
  · intro c g i n less op order recent mixed perm
    classical
    obtain ⟨byte, -, stores⟩ := mixed
    dsimp only at less recent ⊢
    obtain ⟨before, after, split, -⟩ := (points c g i).order (fun k less => ((points c g i).next k less).2) n less op recent
    generalize (point c g i n).interval = t at split ⊢
    have listed : (t, op) ∈ operations (historyEnv launch g i (c.1 g)) last.regs.graph events := by
      have : (t, op) ∈ silent c g i ++ operations (historyEnv launch g i (c.1 g)) last.regs.graph events := by
        rw [split]; exact List.mem_append_right _ List.mem_cons_self
      refine (List.mem_append.mp this).resolve_left fun silently => ?_
      obtain ⟨entry, stored, _⟩ := stores
      rw [none c g i _ silently] at stored; cases stored
    have perm : order.Perm (op.stores .lds) := by
      obtain ⟨event, -, eq⟩ := List.mem_filterMap.mp listed
      cases event with
      | access | update | readback =>
        cases Option.some.inj eq
        rwa [SymOp.puts_eq] at perm
      | _ => cases eq
    let changed : Nat → Memory := Function.update (c.1 g) (t + 1) ((c.1 g (t + 1)).put op.size order)
    have old {k} (le : k ≤ t) : changed k = c.1 g k := Function.update_of_ne (by omega) ..
    obtain ⟨whole, kept, lands⟩ := Lands.extend (n := t + 1) (lds := changed) wf time (facts.words g)
      ((old (Nat.zero_le _)).trans (c.2 g).start) fun interval below => by
        rw [historyStores_congr wf time fun k le => old (by omega), old (by omega)]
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

end Family

end AMDGPU.Symbolic
