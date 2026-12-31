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
structure Points (P : Plan Group waves) (program : Program) (access : Access) (g : Group)
    (i : Fin waves) (count : Nat) (x : Point) (ops : List (Nat × Pending)) (y : Point)
    (point : Nat → Point) : Prop where
  first : point 0 = x
  last : point count = y
  next : ∀ k < count, P.Next program access g i (point k) (point (k + 1))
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

theorem Steps.points {g : Group} {i : Fin waves} {count : Nat} {x y : Point}
    {ops : List (Nat × Pending)} (h : Steps P program access g i count x ops y) :
    ∃ point, Points P program access g i count x ops y point := by
  induction h with
  | @nil x =>
    exact ⟨fun _ => x, rfl, rfl, by simp, by simp, Nat.le_refl _, by simp, by simp, fun t low high => by omega,
      by simp, fun _ _ member => member⟩
  | @cons count x y z first rest next emits _ ih =>
    obtain ⟨point, h⟩ := ih
    refine ⟨fun k => match k with | 0 => x | k + 1 => point k, rfl, h.last, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

section Stores

/-- The low `size` bytes of a word, stored from an address on. -/
structure Stored where
  address : Nat
  size : Nat
  value : Word

/-- An entry writes a byte. -/
def At (entry : Stored) (byte : Nat) : Prop :=
  entry.address ≤ byte ∧ byte < entry.address + entry.size

/-- The byte an entry writes. -/
def byteOf (entry : Stored) (byte : Nat) : BitVec 8 := wordByte entry.value (byte - entry.address)

/-- What an operation stores. -/
def entriesOf (op : Pending) (space : Space) : List Stored :=
  (op.stores space).map fun entry => ⟨entry.1, op.size, entry.2⟩

theorem storesAt_iff {op : Pending} {space : Space} {byte : Nat} :
    op.StoresAt space byte ↔ ∃ entry ∈ entriesOf op space, At entry byte := by
  simp [Pending.StoresAt, entriesOf, At]

variable {ι : Type} (stores : ι → List Stored)

/-- No byte has two writers or gets two values. -/
def OneWriter : Prop := ∀ i j, ∀ a ∈ stores i, ∀ b ∈ stores j, ∀ byte, At a byte → At b byte →
  i = j ∧ byteOf a byte = byteOf b byte

open Classical in
/-- Memory after the stores. A byte that no store covers keeps its value. -/
noncomputable def landed (memory : Memory) : Memory := fun byte =>
  if h : ∃ value, ∃ i, ∃ entry ∈ stores i, At entry byte ∧ byteOf entry byte = value then h.choose
  else memory byte

open Classical in
noncomputable def writer (byte : Nat) : Option ι :=
  if h : ∃ i, ∃ entry ∈ stores i, At entry byte then some h.choose else none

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

/-- What each wave stores, LDS by barrier interval. -/
structure Stores (Group : Type) (waves : Nat) where
  global : Group × Fin waves → List Stored
  lds : Group → Nat → Fin waves → List Stored

/-- The plan in which these stores are the only changes of memory. -/
noncomputable def Stores.plan (stores : Stores Group waves) (global : Memory)
    (lds : Group → Memory) : Plan Group waves where
  globalStart := global
  globalEnd := landed stores.global global
  ldsAt g := Nat.rec (lds g) fun interval memory => landed (stores.lds g interval) memory
  globalOwner := writer stores.global
  ldsOwner g interval := writer (stores.lds g interval)

/-- No store of the grid covers one of the `size` bytes that are read. LDS bytes are only compared with
the stores of the same workgroup and barrier interval. -/
def Stores.Unwritten (stores : Stores Group waves) (g : Group) (interval address size : Nat) :
    Space → Prop
  | .global => ∀ w, ∀ entry ∈ stores.global w, ∀ k < size, ¬At entry (address + k)
  | .lds => ∀ i, ∀ entry ∈ stores.lds g interval i, ∀ k < size, ¬At entry (address + k)

/-- An operation is valid in the plan of the stores if it is allowed, reads bytes that no wave writes
in this interval, and stores what the list says. -/
theorem Stores.opValid {stores : Stores Group waves} {global : Memory} {lds : Group → Memory}
    (oneGlobal : OneWriter stores.global) (oneLds : ∀ g interval, OneWriter (stores.lds g interval))
    {g : Group} {i : Fin waves} {interval : Nat} {op : Pending} (allowed : op.Allowed access)
    (reads : ∀ entry ∈ op.reads, stores.Unwritten g interval entry.2 op.size entry.1)
    (toGlobal : ∀ entry ∈ entriesOf op .global, entry ∈ stores.global (g, i))
    (toLds : ∀ entry ∈ entriesOf op .lds, entry ∈ stores.lds g interval i)
    (plain : op.isAtomic = false) :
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

/-- A symbolic run of every wave from launch to the program end. A wave may end before the other waves
of its workgroup have passed all barriers, and a partial workgroup has absent waves. -/
structure WaveRuns (P : Plan Group waves) (program : Program) (access : Access)
    (start : Machine Group waves) (ops : Group → Fin waves → List (Nat × Pending))
    (barriers : Group → Nat) : Prop where
  global_start : P.globalStart = start.global
  lds_start : ∀ g, P.ldsAt g 0 = start.lds g
  /-- No cache holds a value from before the launch. -/
  stale_start : ∀ cache g byte value, ¬start.stale cache g byte value
  run : ∀ g i,
    start.wave g i = { regs := (start.wave g i).regs, pc := (start.wave g i).pc, status := .done } ∧
      ops g i = [] ∨
    start.wave g i = { regs := (start.wave g i).regs, pc := (start.wave g i).pc } ∧
      ∃ (p last : SymPoint) (env env' : Env),
        p.Describes env { regs := (start.wave g i).regs, pc := (start.wave g i).pc } ∧
        Reaches P program access g i p env (ops g i) last env' ∧
        last.finished = true ∧ env'.start + last.interval ≤ barriers g

/-- Every changed byte is stored by a listed operation, and accumulated words end with the operands of
the listed updates. The last two fields only matter for a plan with accumulated words. -/
structure Covered (P : Plan Group waves) (ops : Group → Fin waves → List (Nat × Pending))
    (barriers : Group → Nat) : Prop where
  global : ∀ byte, P.Plain .global byte → P.globalEnd byte = P.globalStart byte ∨
    ∃ g i, ∃ entry ∈ ops g i, entry.2.StoresAt .global byte
  lds : ∀ g interval, interval < barriers g → ∀ byte,
    P.ldsAt g (interval + 1) byte = P.ldsAt g interval byte ∨
      ∃ i, ∃ entry ∈ ops g i, entry.1 = interval ∧ entry.2.StoresAt .lds byte
  sums_apart : ∀ g i, ∀ entry ∈ ops g i, ∀ byte,
    entry.2.ReadsAt .global byte ∨ entry.2.StoresAt .global byte → P.Plain .global byte := by
      exact fun _ _ _ _ _ _ => rfl
  sums : ∀ [Fintype Group] word kind, word % 4 = 0 → P.globalSum word = some kind →
    P.globalEnd.read word = (∑ g, ∑ i, contributions word ((ops g i).map Prod.snd)).foldl kind.eval
      (P.globalStart.read word) := by
        intro _ _ _ _ sum; cases sum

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
      exact ⟨g, i, entry, issued, storesAt_iff.mpr ⟨store, stored, covers⟩⟩
  lds g interval lt byte := (landed_cases (stores := stores.lds g interval) _ byte).imp id
    fun ⟨i, store, member, covers⟩ => by
      obtain ⟨entry, issued, same, stored⟩ := issuedLds g interval i lt store member
      exact ⟨i, entry, issued, same, storesAt_iff.mpr ⟨store, stored, covers⟩⟩

/-- Symbolic runs give a path through the plan. -/
theorem WaveRuns.valid {start : Machine Group waves}
    {ops : Group → Fin waves → List (Nat × Pending)} {barriers : Group → Nat}
    (h : WaveRuns P program access start ops barriers) (covered : Covered P ops barriers) :
    ∃ path, P.Valid program access start path := by
  have all : ∀ g i, ∃ (count : Nat) (x y : Point) (point : Nat → Point),
      Points P program access g i count x (ops g i) y point ∧ start.wave g i = x.launch ∧
      x = { regs := x.regs, pc := x.pc, finished := x.finished } ∧
      y.finished = true ∧ y.interval ≤ barriers g := by
    intro g i
    rcases h.run g i with ⟨absent, none⟩ | ⟨launch, p, last, env, env', describes, reaches, finished,
      interval⟩
    · obtain ⟨point, points⟩ := (Steps.nil (P := P) (program := program) (access := access) (g := g)
        (i := i) (x := { regs := (start.wave g i).regs, pc := (start.wave g i).pc
                         finished := true })).points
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
        have start : (x g i).interval = 0 := by rw [fresh g i]
        rcases Nat.lt_or_ge t (y g i).interval with passed | last
        · obtain ⟨k, less, here, there, recent, _⟩ := (points g i).barrier t (by omega) passed
          exact ⟨i, k, Nat.le_of_lt less, here, fun _ => there, entry.2, recent entry member same,
            store, stored, covers⟩
        · have ended : (y g i).interval = t := Nat.le_antisymm last (same ▸ (points g i).before entry member)
          refine ⟨i, count g i, Nat.le_refl _, ?_, fun less => absurd less (Nat.lt_irrefl _),
            entry.2, ?_, store, stored, covers⟩
          · dsimp only; rw [(points g i).last]; exact ended
          · dsimp only; rw [(points g i).last]
            exact (points g i).final entry member (same.trans ended.symm) }

/-- The grid neither faults nor races, always makes progress, terminates, and ends with the global
memory of the plan, in every interleaving. -/
theorem grid_sound [Fintype Group] [DecidableEq Group] {start : Machine Group waves}
    {ops : Group → Fin waves → List (Nat × Pending)} {barriers : Group → Nat}
    (h : WaveRuns P program access start ops barriers) (covered : Covered P ops barriers) :
    ∃ steps, start.Correct program access P.globalEnd steps := by
  obtain ⟨path, valid⟩ := h.valid covered
  exact ⟨_, valid.correct⟩

/-- The environment of a wave at launch. -/
def launchEnv (P : Plan Group waves) (start : Machine Group waves) (g : Group) (i : Fin waves) :
    Env where
  regs := (start.wave g i).regs
  param _ := 0
  laneParam _ _ := 0
  global := P.globalStart
  final := P.globalEnd
  lds := P.ldsAt g
  start := 0

/-- How the waves of a grid launch: at `pc` with the known scalar registers, or absent. -/
structure Launched (P : Plan Group waves) (start : Machine Group waves) (pc : Nat)
    (known : List (SReg × Word)) : Prop where
  wave : ∀ g i, start.wave g i = { regs := (start.wave g i).regs, pc := (start.wave g i).pc
                                   status := .done } ∨
    start.wave g i = { regs := (start.wave g i).regs, pc := pc } ∧
      ∀ entry ∈ known, (start.wave g i).regs.sgpr entry.1 = entry.2
  global_start : P.globalStart = start.global
  lds_start : ∀ g, P.ldsAt g 0 = start.lds g
  stale_start : ∀ cache g byte value, ¬start.stale cache g byte value

/-- The waves that are not absent. -/
def Machine.Runs (start : Machine Group waves) (g : Group) (i : Fin waves) : Prop :=
  (start.wave g i).status = .running

open Classical in
/-- What the waves of a grid issue when each one follows the same symbolic run. -/
noncomputable def issuedBy (P : Plan Group waves) (start : Machine Group waves) (G : Graph)
    (events : List Event) (g : Group) (i : Fin waves) : List (Nat × Pending) :=
  if Machine.Runs start g i then operations (launchEnv P start g i) G events else []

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

open Classical in
/-- What the waves of a grid issue, from what a wave issues in its launch environment. -/
noncomputable def issuedByWave (P : Plan Group waves) (start : Machine Group waves)
    (issued : Env → List (Nat × Pending)) (g : Group) (i : Fin waves) : List (Nat × Pending) :=
  if Machine.Runs start g i then issued (launchEnv P start g i) else []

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
