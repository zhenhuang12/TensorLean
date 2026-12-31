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
  later : ∀ entry ∈ ops, x.interval ≤ entry.1
  barrier : ∀ interval, x.interval ≤ interval → interval < y.interval →
    ∃ k < count, (point k).interval = interval ∧ (point (k + 1)).interval = interval + 1 ∧
      (∀ entry ∈ ops, entry.1 = interval → entry.2 ∈ (point k).recent) ∧
      (interval = x.interval → ∀ op ∈ x.recent, op ∈ (point k).recent)

theorem Steps.points {g : Group} {i : Fin waves} {count : Nat} {x y : Point}
    {ops : List (Nat × Pending)} (h : Steps P program access g i count x ops y) :
    ∃ point, Points P program access g i count x ops y point := by
  induction h with
  | @nil x =>
    exact ⟨fun _ => x, rfl, rfl, by simp, by simp, by simp, fun t low high => by omega⟩
  | @cons count x y z first rest next emits _ ih =>
    obtain ⟨point, h⟩ := ih
    refine ⟨fun k => match k with | 0 => x | k + 1 => point k, rfl, h.last, ?_, ?_, ?_, ?_⟩
    · intro k lt
      cases k with
      | zero => dsimp only; rw [h.first]; exact next
      | succ k => exact h.next k (by omega)
    · rw [h.issued]
      cases emits with
      | none issued => simp [issued]
      | one issued => simp [issued]
      | barrier issued => simp [issued]
    · intro entry member
      cases emits with
      | none _ _ interval => rw [← interval]; exact h.later entry member
      | one _ _ interval =>
        rcases List.mem_cons.mp member with rfl | member
        · exact Nat.le_refl _
        · rw [← interval]; exact h.later entry member
      | barrier _ interval => have := h.later entry member; omega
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

section Stores

/-- An entry writes a byte. -/
def At (entry : Nat × Word) (byte : Nat) : Prop := entry.1 ≤ byte ∧ byte < entry.1 + 4

/-- The byte an entry writes. -/
def byteOf (entry : Nat × Word) (byte : Nat) : BitVec 8 := wordByte entry.2 (byte - entry.1)

variable {ι : Type} (stores : ι → List (Nat × Word))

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

theorem landed_written (one : OneWriter stores) (memory : Memory) {i : ι} {entry : Nat × Word}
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

theorem writer_written (one : OneWriter stores) {i : ι} {entry : Nat × Word}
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
  global : Group × Fin waves → List (Nat × Word)
  lds : Group → Nat → Fin waves → List (Nat × Word)

/-- The plan in which these stores are the only changes of memory. -/
noncomputable def Stores.plan (stores : Stores Group waves) (global : Memory)
    (lds : Group → Memory) : Plan Group waves where
  globalStart := global
  globalEnd := landed stores.global global
  ldsAt g := Nat.rec (lds g) fun interval memory => landed (stores.lds g interval) memory
  globalOwner := writer stores.global
  ldsOwner g interval := writer (stores.lds g interval)

/-- No store of the grid covers a byte of the word that is read. LDS words are only compared with
the stores of the same workgroup and barrier interval. -/
def Stores.Unwritten (stores : Stores Group waves) (g : Group) (interval address : Nat) :
    Space → Prop
  | .global => ∀ w, ∀ entry ∈ stores.global w, ∀ k < 4, ¬At entry (address + k)
  | .lds => ∀ i, ∀ entry ∈ stores.lds g interval i, ∀ k < 4, ¬At entry (address + k)

/-- An operation is valid in the plan of the stores if it is allowed, reads words that no wave writes
in this interval, and stores what the list says. -/
theorem Stores.opValid {stores : Stores Group waves} {global : Memory} {lds : Group → Memory}
    (oneGlobal : OneWriter stores.global) (oneLds : ∀ g interval, OneWriter (stores.lds g interval))
    {g : Group} {i : Fin waves} {interval : Nat} {op : Pending} (allowed : op.Allowed access)
    (reads : ∀ entry ∈ op.reads, stores.Unwritten g interval entry.2 entry.1)
    (toGlobal : ∀ entry ∈ op.stores .global, entry ∈ stores.global (g, i))
    (toLds : ∀ entry ∈ op.stores .lds, entry ∈ stores.lds g interval i) :
    (stores.plan global lds).OpValid access g i interval op where
  allowed := allowed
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
    have covers : At entry (entry.1 + k) := ⟨by omega, by omega⟩
    have byte : byteOf entry (entry.1 + k) = wordByte entry.2 k := by
      rw [byteOf, Nat.add_sub_cancel_left]
    cases space
    · have listed := toGlobal entry member
      exact ⟨writer_written oneGlobal listed covers, (landed_written oneGlobal _ listed covers).trans byte⟩
    · have listed := toLds entry member
      exact ⟨writer_written (oneLds g interval) listed covers,
        (landed_written (oneLds g interval) _ listed covers).trans byte⟩

/-- A symbolic run of every wave from launch to the program end. -/
structure WaveRuns (P : Plan Group waves) (program : Program) (access : Access)
    (start : Machine Group waves) (ops : Group → Fin waves → List (Nat × Pending))
    (barriers : Group → Nat) : Prop where
  launch : ∀ g i, start.wave g i = { regs := (start.wave g i).regs, pc := (start.wave g i).pc }
  global_start : P.globalStart = start.global
  lds_start : ∀ g, P.ldsAt g 0 = start.lds g
  run : ∀ g i, ∃ (p last : SymPoint) (env env' : Env),
    p.Describes env { regs := (start.wave g i).regs, pc := (start.wave g i).pc } ∧
      Reaches P program access g i p env (ops g i) last env' ∧
      last.finished = true ∧ env'.start + last.interval = barriers g

/-- Every changed byte is stored by a listed operation. -/
structure Covered (P : Plan Group waves) (ops : Group → Fin waves → List (Nat × Pending))
    (barriers : Group → Nat) : Prop where
  global : ∀ byte, P.globalEnd byte = P.globalStart byte ∨
    ∃ g i, ∃ entry ∈ ops g i, entry.2.WritesAt .global byte
  lds : ∀ g interval, interval < barriers g → ∀ byte,
    P.ldsAt g (interval + 1) byte = P.ldsAt g interval byte ∨
      ∃ i, ∃ entry ∈ ops g i, entry.1 = interval ∧ entry.2.WritesAt .lds byte

/-- The plan of the stores is covered if every listed store is issued. -/
theorem Stores.covered {stores : Stores Group waves} {global : Memory} {lds : Group → Memory}
    {ops : Group → Fin waves → List (Nat × Pending)} {barriers : Group → Nat}
    (issuedGlobal : ∀ g i, ∀ store ∈ stores.global (g, i),
      ∃ entry ∈ ops g i, store ∈ entry.2.stores .global)
    (issuedLds : ∀ g interval i, interval < barriers g → ∀ store ∈ stores.lds g interval i,
      ∃ entry ∈ ops g i, entry.1 = interval ∧ store ∈ entry.2.stores .lds) :
    Covered (stores.plan global lds) ops barriers where
  global byte := (landed_cases (stores := stores.global) global byte).imp id
    fun ⟨(g, i), store, member, covers⟩ => by
      obtain ⟨entry, issued, stored⟩ := issuedGlobal g i store member
      exact ⟨g, i, entry, issued, store, stored, covers⟩
  lds g interval lt byte := (landed_cases (stores := stores.lds g interval) _ byte).imp id
    fun ⟨i, store, member, covers⟩ => by
      obtain ⟨entry, issued, same, stored⟩ := issuedLds g interval i lt store member
      exact ⟨i, entry, issued, same, store, stored, covers⟩

/-- Symbolic runs give a path through the plan. -/
theorem WaveRuns.valid {start : Machine Group waves}
    {ops : Group → Fin waves → List (Nat × Pending)} {barriers : Group → Nat}
    (h : WaveRuns P program access start ops barriers) (covered : Covered P ops barriers) :
    ∃ path, P.Valid program access start path := by
  have all : ∀ g i, ∃ (count : Nat) (y : Point) (point : Nat → Point),
      Points P program access g i count
        { regs := (start.wave g i).regs, pc := (start.wave g i).pc } (ops g i) y point ∧
      y.finished = true ∧ y.interval = barriers g := by
    intro g i
    obtain ⟨p, last, env, env', describes, reaches, finished, interval⟩ := h.run g i
    obtain ⟨count, y, steps, final⟩ := reaches _ describes
    obtain ⟨point, points⟩ := steps.points
    exact ⟨count, y, point, points, final.finished.trans finished, final.interval.trans interval⟩
  choose count y point points finished interval using all
  have first : ∀ g i, point g i 0 =
      { regs := (start.wave g i).regs, pc := (start.wave g i).pc } := fun g i => (points g i).first
  refine ⟨{ point := point, length := count, barriers := barriers }, ?_⟩
  exact {
    waves_start := fun g i => by dsimp only; rw [first]; exact h.launch g i
    points_start := fun g i => by dsimp only; rw [first]
    global_start := h.global_start
    lds_start := h.lds_start
    next := fun g i => (points g i).next
    finished := fun g i => by dsimp only; rw [(points g i).last]; exact finished g i
    barriers := fun g i => by dsimp only; rw [(points g i).last]; exact interval g i
    global_covered := fun byte => (covered.global byte).imp id
      fun ⟨g, i, entry, member, store, stored, covers⟩ => by
        refine ⟨g, i, entry.2, ?_, store, stored, covers⟩
        dsimp only
        rw [(points g i).last, (points g i).issued]
        exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map_of_mem member))
    lds_covered := fun g t lt byte => (covered.lds g t lt byte).imp id
      fun ⟨i, entry, member, same, store, stored, covers⟩ => by
        obtain ⟨k, less, here, there, recent, _⟩ := (points g i).barrier t (Nat.zero_le _)
          (by rw [interval]; exact lt)
        exact ⟨i, k, less, here, there, entry.2, recent entry member same, store, stored, covers⟩ }

/-- The grid neither faults nor races, always makes progress, terminates, and ends with the global
memory of the plan, in every interleaving. -/
theorem grid_sound [Fintype Group] [DecidableEq Group] {start : Machine Group waves}
    {ops : Group → Fin waves → List (Nat × Pending)} {barriers : Group → Nat} (positive : 0 < waves)
    (h : WaveRuns P program access start ops barriers) (covered : Covered P ops barriers) :
    ∃ steps, start.Correct program access P.globalEnd steps := by
  obtain ⟨path, valid⟩ := h.valid covered
  exact ⟨_, valid.correct positive⟩

/-- The environment of a wave at launch. -/
def launchEnv (P : Plan Group waves) (start : Machine Group waves) (g : Group) (i : Fin waves) :
    Env where
  regs := (start.wave g i).regs
  param _ := 0
  laneParam _ _ := 0
  global := P.globalStart
  lds := P.ldsAt g
  start := 0

/-- One symbolic run from launch to the program end proves the whole grid, once its events hold for
every wave and the plan has no other changes of memory. -/
theorem grid_of_run [Fintype Group] [DecidableEq Group] {start : Machine Group waves} {code : Code}
    (of : code.Of program) {known : List (SReg × Word)} {pc steps : Nat} {last : SymPoint}
    {events : List Event}
    (ran : run code [] steps [] { regs := .launch known, pc := pc } = .ok (last, events))
    (finished : last.finished = true) (positive : 0 < waves)
    (launch : ∀ g i, start.wave g i = { regs := (start.wave g i).regs, pc := pc })
    (holds : ∀ g i, ∀ entry ∈ known, (start.wave g i).regs.sgpr entry.1 = entry.2)
    (global_start : P.globalStart = start.global) (lds_start : ∀ g, P.ldsAt g 0 = start.lds g)
    (valid : ∀ g i, ∀ event ∈ events,
      event.Holds P access g i (launchEnv P start g i) last.regs.graph)
    (covered : Covered P (fun g i => operations (launchEnv P start g i) last.regs.graph events)
      fun _ => last.interval) :
    ∃ bound, start.Correct program access P.globalEnd bound := by
  have pcs : ∀ g i, (start.wave g i).pc = pc := fun g i => congrArg Wave.pc (launch g i)
  refine grid_sound positive { launch := ?_, global_start, lds_start, run := ?_ } covered
  · intro g i; rw [pcs]; exact launch g i
  · intro g i
    refine ⟨_, last, launchEnv P start g i, launchEnv P start g i, ?_,
      Reaches.of_run of ⟨rfl, rfl⟩ ran rfl (valid g i), finished, Nat.zero_add _⟩
    exact ⟨launch_describes known (holds g i), pcs g i, rfl, .nil, .nil, rfl⟩

end AMDGPU.Symbolic
