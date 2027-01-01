import AMDGPU.Symbolic.Meaning.Grids
import AMDGPU.Symbolic.MetaTheory.RunSound
import AMDGPU.Reconstruct.Sound

/-!
From one symbolic run for each wave to the whole grid. `Plan.ofStores` builds the plan from the
stores of the waves. `grid_sound` turns the runs into `Plan.Valid` and with it into
`Machine.Correct`, which covers every interleaving of the grid.
-/

namespace AMDGPU.Symbolic

variable {Group : Type} {waves : Nat} {P : Plan Group waves} {program : Program} {access : Access}

/-- Where a sequence of steps passes, and which operations it has issued since the last barrier when
it passes a barrier. -/
structure Points (step : Point → Point → Prop) (count : Nat) (x : Point) (ops : List (Nat × Pending)) (y : Point)
    (point : Nat → Point) : Prop where
  first : point 0 = x
  last : point count = y
  next : ∀ k < count, step (point k) (point (k + 1))
  issued : y.issued = (ops.map Prod.snd).reverse ++ x.issued
  monotone : x.interval ≤ y.interval
  later : ∀ entry ∈ ops, x.interval ≤ entry.1
  before : ∀ entry ∈ ops, entry.1 ≤ y.interval
  barrier : ∀ interval, x.interval ≤ interval → interval < y.interval →
    ∃ k < count, (point k).interval = interval ∧ (point (k + 1)).interval = interval + 1 ∧
      (∀ entry ∈ ops, entry.1 = interval → entry.2 ∈ (point k).recent) ∧
      (interval = x.interval → ∀ op ∈ x.recent, op ∈ (point k).recent)
  /-- The operations of the interval in which the steps end. -/
  final : ∀ entry ∈ ops, entry.1 = y.interval → entry.2 ∈ y.recent
  carried : x.interval = y.interval → ∀ op ∈ x.recent, op ∈ y.recent
  /-- An operation comes after those that are recent when it is issued, if none crosses a barrier. -/
  order : (∀ k < count, (point (k + 1)).interval ≠ (point k).interval → (point k).carried = []) →
    ∀ k < count, ∀ op, (point (k + 1)).recent = op :: (point k).recent →
    ∃ before after, ops = before ++ ((point k).interval, op) :: after ∧
      ∀ old ∈ (point k).recent, (old ∈ x.recent ∧ (point k).interval = x.interval) ∨
        ((point k).interval, old) ∈ before
  /-- A recent operation was issued in the interval of the point, if none crosses a barrier. -/
  recorded : (∀ k < count, (point (k + 1)).interval ≠ (point k).interval → (point k).carried = []) →
    ∀ k ≤ count, ∀ op ∈ (point k).recent, (op ∈ x.recent ∧ (point k).interval = x.interval) ∨
      ((point k).interval, op) ∈ ops

theorem StepsBy.points {step : Point → Point → Prop} {count : Nat} {x y : Point}
    {ops : List (Nat × Pending)} (h : StepsBy step count x ops y) :
    ∃ point, Points step count x ops y point := by
  induction h with
  | @nil x =>
    exact ⟨fun _ => x, rfl, rfl, by simp, by simp, Nat.le_refl _, by simp, by simp, fun t low high => by omega,
      by simp, fun _ _ member => member, by simp,
      fun _ _ _ _ member => .inl ⟨member, rfl⟩⟩
  | @cons count x y z first rest next emits _ ih =>
    obtain ⟨point, h⟩ := ih
    refine ⟨fun k => match k with | 0 => x | k + 1 => point k, rfl, h.last, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k lt
      cases k with
      | zero => dsimp only; rw [h.first]; exact next
      | succ k => exact h.next k (by omega)
    · rw [h.issued]
      cases emits with
      | none issued => simp [issued]
      | one issued => simp [issued]
      | barrier issued => simp [issued]
    · have := h.monotone
      cases emits with
      | none _ _ interval => omega
      | one _ _ interval => omega
      | barrier _ interval => omega
    · intro entry member
      cases emits with
      | none _ _ interval => rw [← interval]; exact h.later entry member
      | one _ _ interval =>
        rcases List.mem_cons.mp member with rfl | member
        · exact Nat.le_refl _
        · rw [← interval]; exact h.later entry member
      | barrier _ interval => have := h.later entry member; omega
    · intro entry member
      have monotone := h.monotone
      cases emits with
      | none => exact h.before entry member
      | one _ _ interval =>
        rcases List.mem_cons.mp member with rfl | member
        · dsimp only; omega
        · exact h.before entry member
      | barrier => exact h.before entry member
    · intro t low high
      cases emits with
      | none _ recent interval =>
        obtain ⟨k, lt, here, there, ops, carried⟩ := h.barrier t (by omega) high
        exact ⟨k + 1, by omega, here, there, ops, fun same op member =>
          carried (same.trans interval.symm) op (recent ▸ member)⟩
      | one _ recent interval =>
        obtain ⟨k, lt, here, there, ops, carried⟩ := h.barrier t (by omega) high
        refine ⟨k + 1, by omega, here, there, ?_, fun same op member =>
          carried (same.trans interval.symm) op (by rw [recent]; exact List.mem_cons_of_mem _ member)⟩
        intro entry member same
        rcases List.mem_cons.mp member with rfl | member
        · exact carried (same.symm.trans interval.symm) _ (by rw [recent]; exact List.mem_cons_self)
        · exact ops entry member same
      | barrier _ interval =>
        by_cases now : t = x.interval
        · subst now
          refine ⟨0, by omega, rfl, by dsimp only; rw [h.first, interval], ?_, fun _ _ member => member⟩
          intro entry member same
          have := h.later entry member
          omega
        · obtain ⟨k, lt, here, there, ops, _⟩ := h.barrier t (by omega) high
          exact ⟨k + 1, by omega, here, there, ops, fun same => absurd same now⟩
    · intro entry member same
      cases emits with
      | none => exact h.final entry member same
      | one _ recent interval =>
        rcases List.mem_cons.mp member with rfl | member
        · exact h.carried (interval.trans same) _ (by rw [recent]; exact List.mem_cons_self)
        · exact h.final entry member same
      | barrier => exact h.final entry member same
    · intro same op member
      cases emits with
      | none _ recent interval => exact h.carried (interval.trans same) op (recent ▸ member)
      | one _ recent interval =>
        exact h.carried (interval.trans same) op (by rw [recent]; exact List.mem_cons_of_mem _ member)
      | barrier _ interval =>
        have := h.monotone
        omega
    · intro settled k lt op same
      have rested : y.interval ≠ x.interval → x.carried = [] := fun changed =>
        settled 0 (by omega) (by dsimp only; rwa [h.first])
      cases k with
      | zero =>
        dsimp only at same ⊢
        rw [h.first] at same
        cases emits with
        | none _ recent => rw [recent] at same; exact absurd same (List.cons_ne_self _ _).symm
        | one _ recent =>
          rw [recent] at same
          cases same
          exact ⟨[], rest, rfl, fun old member => .inl ⟨member, rfl⟩⟩
        | barrier _ interval recent => rw [recent, rested (by omega)] at same; cases same
      | succ k =>
        obtain ⟨before, after, split, old⟩ := h.order (fun k lt => settled (k + 1) (by omega)) k (by omega) op same
        refine ⟨first ++ before, after, by rw [split, List.append_assoc], fun other member => ?_⟩
        rcases old other member with ⟨early, interval⟩ | listed
        · dsimp only
          cases emits with
          | none _ recent same => exact .inl ⟨recent ▸ early, interval.trans same⟩
          | one _ recent same =>
            rw [recent] at early
            rcases List.mem_cons.mp early with rfl | early
            · exact .inr (by rw [interval, same]; exact List.mem_append_left _ List.mem_cons_self)
            · exact .inl ⟨early, interval.trans same⟩
          | barrier _ interval recent => rw [recent, rested (by omega)] at early; cases early
        · exact .inr (List.mem_append_right _ listed)
    · intro settled k le op member
      have rested : y.interval ≠ x.interval → x.carried = [] := fun changed =>
        settled 0 (by omega) (by dsimp only; rwa [h.first])
      cases k with
      | zero => exact .inl ⟨member, rfl⟩
      | succ k =>
        rcases h.recorded (fun k lt => settled (k + 1) (by omega)) k (by omega) op member with
          ⟨early, interval⟩ | listed
        · dsimp only
          cases emits with
          | none _ recent same => exact .inl ⟨recent ▸ early, interval.trans same⟩
          | one _ recent same =>
            rw [recent] at early
            rcases List.mem_cons.mp early with rfl | early
            · exact .inr (by rw [interval, same]; exact List.mem_append_left _ List.mem_cons_self)
            · exact .inl ⟨early, interval.trans same⟩
          | barrier _ interval recent => rw [recent, rested (by omega)] at early; cases early
        · exact .inr (List.mem_append_right _ listed)

/-- Where the steps leave the interval of an operation, the operation is among the recent ones. -/
theorem Points.passes {step : Point → Point → Prop} {count : Nat} {x y : Point}
    {ops : List (Nat × Pending)} {point : Nat → Point} (h : Points step count x ops y point)
    (start : x.interval = 0) {entry : Nat × Pending} (member : entry ∈ ops) {interval : Nat}
    (same : entry.1 = interval) : ∃ k ≤ count, (point k).interval = interval ∧
      (k < count → (point (k + 1)).interval = interval + 1) ∧ entry.2 ∈ (point k).recent := by
  rcases Nat.lt_or_ge interval y.interval with passed | last
  · obtain ⟨k, less, here, there, recent, _⟩ := h.barrier interval (by omega) passed
    exact ⟨k, Nat.le_of_lt less, here, fun _ => there, recent entry member same⟩
  · have ended : y.interval = interval := Nat.le_antisymm last (same ▸ h.before entry member)
    refine ⟨count, Nat.le_refl _, ?_, fun less => absurd less (Nat.lt_irrefl _), ?_⟩
    · rw [h.last]; exact ended
    · rw [h.last]; exact h.final entry member (same.trans ended.symm)

section Stores

theorem storesAt_of_entry {op : Pending} {space : Space} {byte : Nat}
    (stores : ∃ entry ∈ entriesOf op space, At entry byte) : op.StoresAt space byte :=
  Pending.storesAt_stores (by simpa [entriesOf, At] using stores)

variable {ι : Type} (stores : ι → List Stored)

variable {stores}

theorem landed_written (one : OneWriter stores) (memory : Memory) {i : ι} {entry : Stored}
    (member : entry ∈ stores i) {byte : Nat} (covers : At entry byte) :
    landed stores memory byte = byteOf entry byte := by
  have h : ∃ value, ∃ i, ∃ entry ∈ stores i, At entry byte ∧ byteOf entry byte = value :=
    ⟨_, i, entry, member, covers, rfl⟩
  unfold landed
  rw [dite_eq_left h]
  obtain ⟨j, other, member', covers', eq⟩ := h.choose_spec
  rw [← eq]
  exact (one j i other member' entry member byte covers' covers).2

theorem landed_frame (memory : Memory) {byte : Nat}
    (free : ∀ i, ∀ entry ∈ stores i, ¬At entry byte) : landed stores memory byte = memory byte := by
  unfold landed
  exact dite_eq_right fun ⟨_, i, entry, member, covers, _⟩ => free i entry member covers

theorem landed_cases (memory : Memory) (byte : Nat) : landed stores memory byte = memory byte ∨
    ∃ i, ∃ entry ∈ stores i, At entry byte := by
  by_cases h : ∃ i, ∃ entry ∈ stores i, At entry byte
  · exact .inr h
  · exact .inl (landed_frame memory fun i entry member covers => h ⟨i, entry, member, covers⟩)

theorem writer_written (one : OneWriter stores) {i : ι} {entry : Stored}
    (member : entry ∈ stores i) {byte : Nat} (covers : At entry byte) :
    writer stores byte = some i := by
  have h : ∃ i, ∃ entry ∈ stores i, At entry byte := ⟨i, entry, member, covers⟩
  unfold writer
  rw [dite_eq_left h]
  obtain ⟨other, member', covers'⟩ := h.choose_spec
  exact congrArg some (one _ i other member' entry member byte covers' covers).1

theorem writer_free {byte : Nat} (free : ∀ i, ∀ entry ∈ stores i, ¬At entry byte) :
    writer stores byte = none := by
  unfold writer
  exact dite_eq_right fun ⟨i, entry, member, covers⟩ => free i entry member covers

end Stores

/-- An operation is valid in the plan of the stores if it is allowed, reads bytes that no wave writes
in this interval, and stores what the list says. -/
theorem Stores.opValid {stores : Stores Group waves} {global : Memory} {lds : Group → Memory}
    (oneGlobal : OneWriter stores.global) (oneLds : ∀ g interval, OneWriter (stores.lds g interval))
    {g : Group} {i : Fin waves} {interval : Nat} {op : Pending} (allowed : op.Allowed access)
    (reads : ∀ entry ∈ op.reads, stores.Unwritten g interval entry.2 op.size entry.1)
    (toGlobal : ∀ entry ∈ entriesOf op .global, entry ∈ stores.global (g, i))
    (toLds : ∀ entry ∈ entriesOf op .lds, entry ∈ stores.lds g interval i)
    (plain : op.isLate = false) :
    (stores.plan global lds).OpValid access g i interval op where
  allowed := allowed
  plain := plain
  reads := by
    rintro ⟨space, address⟩ member k lt
    have free := reads _ member
    cases space
    · have free : ∀ w, ∀ entry ∈ stores.global w, ¬At entry (address + k) :=
        fun w entry used => free w entry used k lt
      exact ⟨writer_free free, landed_frame _ free⟩
    · have free : ∀ j, ∀ entry ∈ stores.lds g interval j, ¬At entry (address + k) :=
        fun j entry used => free j entry used k lt
      exact ⟨writer_free free, landed_frame _ free⟩
  stores := by
    intro space entry member k lt
    have covers : At ⟨entry.1, op.size, entry.2⟩ (entry.1 + k) :=
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left lt _⟩
    have byte : byteOf ⟨entry.1, op.size, entry.2⟩ (entry.1 + k) = wordByte entry.2 k := by
      rw [byteOf, Nat.add_sub_cancel_left]
    cases space
    · have listed := toGlobal _ (List.mem_map_of_mem member)
      exact ⟨writer_written oneGlobal listed covers, (landed_written oneGlobal _ listed covers).trans byte⟩
    · have listed := toLds _ (List.mem_map_of_mem member)
      exact ⟨writer_written (oneLds g interval) listed covers,
        (landed_written (oneLds g interval) _ listed covers).trans byte⟩

/-- An LDS load may cross the barrier at the end of an interval if no wave of its workgroup writes the bytes
it reads in the next one. -/
theorem Stores.carries {stores : Stores Group waves} {global : Memory} {lds : Group → Memory} {g : Group}
    {i : Fin waves} {interval : Nat} {outstanding : List Pending} {op : Pending}
    (reads : ∀ entry ∈ op.reads, stores.Unwritten g (interval + 1) entry.2 op.size .lds)
    (load : op.placed .lds = []) :
    (stores.plan global lds).Carries .none g i interval outstanding op where
  stores entry member k lt := by
    obtain ⟨entry, member, -⟩ := (Pending.storesAt_puts _).mpr ⟨entry, member, Nat.le_refl _, by omega⟩
    rw [load] at member
    cases member
  filled _ byte := by
    rintro ⟨entry, member, -⟩
    rw [load] at member
    cases member
  reads entry member _ k lt := by
    have free : ∀ j, ∀ stored ∈ stores.lds g (interval + 1) j, ¬At stored (entry.2 + k) :=
      fun j stored used => reads entry member j stored used k lt
    exact .inl ⟨writer_free free, landed_frame _ free⟩

/-- The plan of the stores is covered if every listed store is issued. -/
theorem Stores.covered {stores : Stores Group waves} {global : Memory} {lds : Group → Memory}
    {ops : Group → Fin waves → List (Nat × Pending)} {barriers : Group → Nat}
    (issuedGlobal : ∀ g i, ∀ store ∈ stores.global (g, i),
      ∃ entry ∈ ops g i, store ∈ entriesOf entry.2 .global)
    (issuedLds : ∀ g interval i, interval < barriers g → ∀ store ∈ stores.lds g interval i,
      ∃ entry ∈ ops g i, entry.1 = interval ∧ store ∈ entriesOf entry.2 .lds) :
    Covered (stores.plan global lds) ops barriers where
  global byte _ := (landed_cases (stores := stores.global) global byte).imp id
    fun ⟨(g, i), store, member, covers⟩ => by
      obtain ⟨entry, issued, stored⟩ := issuedGlobal g i store member
      exact ⟨g, i, entry, issued, storesAt_of_entry ⟨store, stored, covers⟩⟩
  lds g interval lt byte := (landed_cases (stores := stores.lds g interval) _ byte).imp id
    fun ⟨i, store, member, covers⟩ => by
      obtain ⟨entry, issued, same, stored⟩ := issuedLds g interval i lt store member
      exact ⟨i, entry, issued, same, storesAt_of_entry ⟨store, stored, covers⟩⟩

/-- Symbolic runs give a path through the plan. -/
theorem WaveRuns.valid {start : Machine Group waves}
    {ops : Group → Fin waves → List (Nat × Pending)} {barriers : Group → Nat}
    (h : WaveRuns P program access start ops barriers) (covered : Covered P ops barriers) :
    ∃ path, P.Valid program access start path := by
  have all : ∀ g i, ∃ (count : Nat) (x y : Point) (point : Nat → Point),
      Points (P.Next program access g i) count x (ops g i) y point ∧ start.wave g i = x.launch ∧
      x = { regs := x.regs, pc := x.pc, finished := x.finished } ∧
      y.finished = true ∧ y.interval ≤ barriers g := by
    intro g i
    rcases h.run g i with ⟨absent, none⟩ | ⟨launch, p, last, env, env', describes, reaches, finished,
      interval⟩
    · obtain ⟨point, points⟩ := (StepsBy.nil (next := P.Next program access g i)
        (x := { regs := (start.wave g i).regs, pc := (start.wave g i).pc, finished := true })).points
      exact ⟨0, _, _, point, none ▸ points, absent.trans (by simp [Point.launch]), rfl, rfl,
        Nat.zero_le _⟩
    · obtain ⟨count, y, steps, final⟩ := reaches _ describes
      obtain ⟨point, points⟩ := steps.points
      exact ⟨count, _, y, point, points, launch.trans (by simp [Point.launch]), rfl, final.finished.trans finished,
        final.interval.trans_le interval⟩
  choose count x y point points launch fresh finished interval using all
  have first : ∀ g i, point g i 0 = x g i := fun g i => (points g i).first
  have ended : ∀ g i, (point g i (count g i)).issued = ((ops g i).map Prod.snd).reverse := by
    intro g i
    rw [(points g i).last, (points g i).issued, fresh g i, List.append_nil]
  refine ⟨{ point := point, length := count, barriers := barriers }, ?_⟩
  exact {
    waves_start := fun g i => by dsimp only; rw [first]; exact launch g i
    points_start := fun g i => by dsimp only; rw [first]; exact fresh g i
    global_start := h.global_start
    lds_start := h.lds_start
    next := fun g i => (points g i).next
    finished := fun g i => by dsimp only; rw [(points g i).last]; exact finished g i
    barriers := fun g i => by dsimp only; rw [(points g i).last]; exact interval g i
    stale_start := h.stale_start
    sums_apart := fun g i op member byte touches => by
      dsimp only at member
      rw [ended, List.mem_reverse] at member
      obtain ⟨entry, listed, rfl⟩ := List.mem_map.mp member
      exact covered.sums_apart g i entry listed byte touches
    sums := fun word kind aligned sum => by
      rw [covered.sums word kind aligned sum]
      refine congrArg (Multiset.foldl kind.eval _) ?_
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
      rw [ended]
      exact contributions_perm word (List.reverse_perm _).symm
    global_covered := fun byte plain => (covered.global byte plain).imp id
      fun ⟨g, i, entry, member, store, stored, covers⟩ => by
        refine ⟨g, i, entry.2, ?_, store, stored, covers⟩
        dsimp only
        rw [(points g i).last, (points g i).issued]
        exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map_of_mem member))
    lds_covered := fun g t lt byte => (covered.lds g t lt byte).imp id
      fun ⟨i, entry, member, same, store, stored, covers⟩ => by
        obtain ⟨k, le, here, leaves, recent⟩ := (points g i).passes (by rw [fresh g i]) member same
        exact ⟨i, k, le, here, leaves, entry.2, recent, store, stored, covers⟩ }

/-- The grid neither faults nor races, always makes progress, terminates, and ends with the global
memory of the plan, in every interleaving. -/
theorem grid_sound [Fintype Group] [DecidableEq Group] {start : Machine Group waves}
    {ops : Group → Fin waves → List (Nat × Pending)} {barriers : Group → Nat}
    (h : WaveRuns P program access start ops barriers) (covered : Covered P ops barriers) :
    ∃ steps, start.Correct program access P.globalEnd steps := by
  obtain ⟨path, valid⟩ := h.valid covered
  exact ⟨_, valid.correct⟩

/-- One symbolic run from launch to the program end proves the whole grid, once its events hold for
every wave that is not absent and the plan has no other changes of memory. -/
theorem grid_of_run [Fintype Group] [DecidableEq Group] {start : Machine Group waves} {code : Code}
    (of : code.Of program) {known : List (SReg × Word)} {pc steps : Nat} {decisions : List Bool}
    {readbacks : List Nat} {last : SymPoint} {events : List Event}
    (ran : run code [] steps decisions { regs := .launch known, pc := pc } readbacks = .ok (last, events))
    (finished : last.finished = true) (launch : Launched P start pc known)
    (valid : ∀ g i, Machine.Runs start g i → ∀ event ∈ events,
      event.Holds P access g i (launchEnv P start g i) last.regs.graph)
    (covered : Covered P (issuedBy P start last.regs.graph events) fun _ => last.interval) :
    ∃ bound, start.Correct program access P.globalEnd bound := by
  refine grid_sound { launch with run := fun g i => ?_ } covered
  rcases launch.wave g i with absent | ⟨here, holds⟩
  · refine .inl ⟨absent, ite_eq_right fun running => ?_⟩
    rw [Machine.Runs, absent] at running
    cases running
  · have running : Machine.Runs start g i := by rw [Machine.Runs, here]
    have pcs : (start.wave g i).pc = pc := by rw [here]
    refine .inr ⟨by rw [pcs]; exact here, { regs := .launch known, pc := pc }, last, launchEnv P start g i, launchEnv P start g i, ?_,
      ?_, finished, (Nat.zero_add _).le⟩
    · exact { regs := launch_describes known holds, pc := pcs, interval := rfl, vm := .nil
              lgkm := .nil, vm_global := fun op member => absurd member List.not_mem_nil
              finished := rfl, stores := fun entry member => absurd member List.not_mem_nil }
    · rw [issuedBy, ite_eq_left running]
      exact Reaches.of_run of ⟨rfl, rfl, rfl⟩ ran rfl (valid g i running)

/-- `grid_of_run` for waves whose execution is composed from several runs, for example with loops. -/
theorem grid_of_waves [Fintype Group] [DecidableEq Group] {start : Machine Group waves} {pc : Nat}
    {last : SymPoint} {issued : Env → List (Nat × Pending)} {final : Env → Env} {barriers : Group → Nat}
    (launch : Launched P start pc []) (finished : last.finished = true)
    (reaches : ∀ g i, Machine.Runs start g i → Reaches P program access g i
      { regs := .launch [], pc } (launchEnv P start g i) (issued (launchEnv P start g i)) last
      (final (launchEnv P start g i)))
    (within : ∀ g i, Machine.Runs start g i →
      (final (launchEnv P start g i)).start + last.interval ≤ barriers g)
    (covered : Covered P (issuedByWave P start issued) barriers) :
    ∃ bound, start.Correct program access P.globalEnd bound := by
  refine grid_sound { launch with run := fun g i => ?_ } covered
  rcases launch.wave g i with absent | ⟨here, _⟩
  · refine .inl ⟨absent, ite_eq_right fun running => ?_⟩
    rw [Machine.Runs, absent] at running
    cases running
  · have running : Machine.Runs start g i := by rw [Machine.Runs, here]
    have pcs : (start.wave g i).pc = pc := by rw [here]
    refine .inr ⟨by rw [pcs]; exact here, { regs := .launch [], pc }, last, launchEnv P start g i,
      final (launchEnv P start g i), ?_, ?_, finished, within g i running⟩
    · exact { regs := launch_describes [] (by simp), pc := pcs, interval := rfl, vm := .nil
              lgkm := .nil, vm_global := fun op member => absurd member List.not_mem_nil
              finished := rfl, stores := fun entry member => absurd member List.not_mem_nil }
    · rw [issuedByWave, ite_eq_left running]
      exact reaches g i running

end AMDGPU.Symbolic
