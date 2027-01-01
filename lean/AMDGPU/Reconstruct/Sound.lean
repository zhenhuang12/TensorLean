import AMDGPU.Reconstruct.Schedule
import AMDGPU.Semantics.MachineRun

/-! What a valid plan establishes about every interleaved execution. -/

namespace AMDGPU

namespace Plan

variable {Group : Type} {waves : Nat} {P : Plan Group waves} {C : Cells Group waves}
  {program : Program} {access : Access} {start : Machine Group waves} {path : Path Group waves}

theorem Inv.no_fault [Fintype Group] (V : P.ValidWith C program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P C path interval n m) (g : Group) (i : Fin waves) :
    ¬(m.wave g i).Faulty program access := by
  rintro ⟨running, fault⟩
  have w := inv.wave g i
  have move := V.moves g i _ (running_lt V w running)
  have status := w.status
  rw [running] at status
  have quiet : ∀ {instr : Instr},
      (path.point g i (n g i)).Quiet instr → ¬(m.wave g i).Blocked instr := by
    rintro instr quiet (⟨op, member, hazard⟩ | ⟨op, member, hazard⟩)
    · rw [quiet.vm op (w.vm.subset member)] at hazard
      cases hazard
    · rw [quiet.lgkm op (w.lgkm.sub.subset member)] at hazard
      cases hazard
  have fetched : ∀ {instr size}, program (path.point g i (n g i)).pc = some (instr, size) →
      program (m.wave g i).pc = some (instr, size) := by
    intro _ _ h; rw [status.1]; exact h
  generalize path.point g i (n g i + 1) = y at move
  cases move with
  | regs _ fetch clear effect | wait _ fetch clear effect | exit _ fetch clear effect =>
    simp only [fetched fetch, w.effect_eq running (.of_clear clear), effect, or_false] at fault
    exact quiet (.of_clear clear) fault
  | memory _ fetch free effect holds =>
    simp only [fetched fetch, w.effect_eq running free, effect] at fault
    exact fault.elim (quiet free) (· holds.allowed)
  | @barrier instr _ _ fetch effect =>
    have clear : ∀ op ∈ (path.point g i (n g i)).vm ++ (path.point g i (n g i)).lgkm,
        op.hazard instr = false := fun op _ => barrier_no_hazard effect op
    simp only [fetched fetch, w.effect_eq running (.of_clear clear), effect, or_false] at fault
    exact quiet (.of_clear clear) fault

/-- What an outstanding operation changes: an owned byte, a shared cell or a joint word by a store, or an
accumulated word by the atomic operation the plan has for it. -/
theorem Inv.writes [Fintype Group] (V : P.ValidWith C program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P C path interval n m) {g i op}
    (member : op ∈ (m.wave g i).outstanding) {space byte} (writes : op.WritesAt space byte) :
    (P.Sole C g (interval g) space byte ∧ P.Owned g i (interval g) space byte) ∨
      (space = .global ∧ ¬P.Single C .global byte ∧ C.cell byte = none ∧ op.isAtomic = true) ∨
      (space = .global ∧ ∃ entry ∈ op.stores .global, entry.1 ≤ byte ∧ byte < entry.1 + op.size ∧
        C.Takes (g, i) op.size entry) ∨
      space = .lds ∧ op.isLate = false ∧ C.joint g (interval g) byte ≠ none := by
  have w := inv.wave g i
  have holds := w.holds V member
  cases atomic : op.isAtomic with
  | false =>
    obtain ⟨entry, stored, low, high⟩ :=
      (Pending.storesAt_puts P.globalEnd).mp (Pending.writes_stores atomic writes)
    rcases V.stored w.bound (V.outstanding_issued g i _ w.bound op
      ((subset_outstanding w.vm w.lgkm.sub).subset member)) holds stored low high with
      own | ⟨rfl, takes⟩ | ⟨rfl, plain, joins⟩
    · exact .inl own
    · exact .inr (.inr (.inl ⟨rfl, entry, Pending.puts_global _ ▸ stored, low, high, takes⟩))
    · exact .inr (.inr (.inr ⟨rfl, plain, joins.joint low high⟩))
  | true =>
    have kind := (holds.atomic_writes atomic writes).1
    subst kind
    refine .inr (.inl ⟨rfl, holds.not_single atomic writes, ?_, rfl⟩)
    by_contra cell
    obtain ⟨-, plain | solo⟩ := holds.atomic_writes atomic writes
    · exact plain (V.cells_apart byte cell).2
    · exact cell (V.solo_apart byte (by rw [solo]; simp)).2.2

/-- What an outstanding operation reads, one wave writes or nobody. -/
theorem Inv.reads_sole [Fintype Group] {interval n} {m : Machine Group waves}
    (inv : Inv P C path interval n m) {h j b} (hb : b ∈ (m.wave h j).outstanding)
    (plain : b.isAtomic = false) {space byte} (reads : b.ReadsAt space byte) :
    P.Sole C h (interval h) space byte := by
  obtain ⟨entry, read, rfl, low, high⟩ := reads
  have := ((inv.wave h j).reads b hb plain entry read (byte - entry.2) (by omega)).1
  rwa [Nat.add_sub_cancel' low] at this

/-- Conflicting operations on a joint word store one number to it. -/
theorem Inv.races_joint [Fintype Group] (V : P.ValidWith C program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P C path interval n m) {g i j} {a b : Pending}
    (ha : a ∈ (m.wave g i).outstanding) (hb : b ∈ (m.wave g j).outstanding) {byte : Nat}
    {cell : Joint} (joint : C.joint g (interval g) byte = some cell) (conflict : a.Conflicts b .lds byte) :
    a.SameWord b byte cell.number := by
  have writes_lds : ∀ {k} {op : Pending}, op ∈ (m.wave g k).outstanding → op.WritesAt .lds byte →
      op.isLate = false := by
    intro k op out writes
    rcases inv.writes V out writes with ⟨sole, -⟩ | ⟨global, -⟩ | ⟨global, -⟩ | ⟨-, plain, -⟩
    · exact absurd (joint.symm.trans sole) (Option.some_ne_none _)
    · cases global
    · cases global
    · exact plain
  have silent : ∀ {k} {op : Pending}, op ∈ (m.wave g k).outstanding → ¬op.ReadsAt .lds byte := by
    intro k op out reads
    cases kind : op.isAtomic with
    | false => exact absurd (joint.symm.trans (inv.reads_sole out kind reads)) (Option.some_ne_none _)
    | true =>
      have holds := (inv.wave g k).holds V out
      cases (holds.atomic_writes kind (Pending.atomic_reads kind reads)).1
  obtain ⟨width, lowC, highC, whole⟩ := V.joint_within g (interval g) byte cell joint
  -- Every entry that touches the cell is a word of it, with a listed value.
  have joins : ∀ {k} {op : Pending}, op ∈ (m.wave g k).outstanding → op.isLate = false →
      ∀ x ∈ op.stores .lds, ∀ k' < cell.width, x.1 ≤ cell.address + k' → cell.address + k' < x.1 + op.size →
        C.Joins g (interval g) op x ∧ C.joint g (interval g) x.1 = some cell := by
    intro k op out plain x stored k' small low high
    have w := inv.wave g k
    rcases V.stored w.bound (V.outstanding_issued g k _ w.bound op
      ((subset_outstanding w.vm w.lgkm.sub).subset out)) (w.holds V out)
      ((Pending.puts_plain plain).symm ▸ stored) low high with ⟨sole, -⟩ | ⟨global, -⟩ | ⟨-, -, joins⟩
    · exact absurd ((whole k' small).symm.trans sole) (Option.some_ne_none _)
    · cases global
    · refine ⟨joins, ?_⟩
      obtain ⟨cell', -, -, here, -⟩ := joins
      have same := here (cell.address + k' - x.1) (by omega)
      rw [Nat.add_sub_cancel' low, whole k' small] at same
      have start := here 0 (by omega)
      rwa [Nat.add_zero, ← same] at start
  have covers : ∀ {k} {op : Pending}, op ∈ (m.wave g k).outstanding → op.isLate = false →
      ∀ index x, (op.stores .lds)[index]? = some x → x.1 ≤ byte → byte < x.1 + op.size →
        cell.width = op.width ∧ ∃ value, op.access? index = some (cell.address, value) ∧
          C.Lists g (interval g) cell value := by
    intro k op out plain index x found low high
    have stored := List.mem_of_getElem? found
    obtain ⟨here, start⟩ := joins out plain x stored (byte - cell.address) (by omega) (by omega) (by omega)
    obtain ⟨size, same, -⟩ := here.size stored start
    obtain ⟨cell', -, -, words, -, access⟩ := here
    have first := words 0 (by omega)
    rw [Nat.add_zero, start] at first
    cases first
    obtain ⟨value, access⟩ := access index found
    refine ⟨same, value, access, ?_⟩
    have listed : ∀ {y}, y ∈ op.stores .lds → ∀ k' < cell.width, y.1 = cell.address + k' →
        C.joined g (interval g) y.1 y.2 := by
      intro y stored' k' small eq
      obtain ⟨-, -, -, -, listed, -⟩ :=
        (joins out plain y stored' k' small (by omega) (by omega)).1
      exact listed
    exact fun k small => listed (Pending.access?_words found access k (same ▸ small)) (4 * k) small rfl
  obtain ⟨writes, other, -⟩ := conflict
  have plainA := writes_lds ha writes
  have plainB := writes_lds hb (other.resolve_left (silent hb))
  -- Both operations have the width of the cell.
  have widths : ∀ {k} {op : Pending}, op ∈ (m.wave g k).outstanding → op.isLate = false →
      op.WritesAt .lds byte → cell.width = op.width := by
    intro k op out plain ⟨x, stored, low, high⟩
    have stored : x ∈ op.stores .lds := by cases op <;> first | exact stored | cases plain
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp stored
    exact (covers out plain index x found low high).1
  have sameA := widths ha plainA writes
  refine ⟨⟨plainA, plainB⟩, ⟨silent ha, silent hb⟩,
    sameA.symm.trans (widths hb plainB (other.resolve_left (silent hb))), ?_⟩
  intro index index' x y storedA storedB lowA highA lowB highB
  obtain ⟨-, v, accessA, listedA⟩ := covers ha plainA index x storedA lowA highA
  obtain ⟨-, w, accessB, listedB⟩ := covers hb plainB index' y storedB lowB highB
  exact ⟨cell.address, v, w, accessA, accessB,
    sameA ▸ V.joint_same g (interval g) byte cell v w joint listedA listedB⟩

/-- Conflicting operations of two waves store to one shared cell, or one number to a joint word. -/
theorem Inv.races [Fintype Group] (V : P.ValidWith C program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P C path interval n m) {g i h j}
    (different : (g, i) ≠ (h, j)) {a b : Pending} (ha : a ∈ (m.wave g i).outstanding)
    (hb : b ∈ (m.wave h j).outstanding) {space : Space} {byte : Nat} (shared : space = .lds → g = h)
    (conflict : a.Conflicts b space byte) :
    (space = .global ∧ C.cell byte ≠ none ∧ a.SameCell b byte) ∨
      space = .lds ∧ ∃ cell, C.joint g (interval g) byte = some cell ∧ a.SameWord b byte cell.number := by
  by_cases joint : space = .lds ∧ C.joint g (interval g) byte ≠ none
  · obtain ⟨rfl, joint⟩ := joint
    cases shared rfl
    obtain ⟨cell, joint⟩ := Option.ne_none_iff_exists'.mp joint
    exact .inr ⟨rfl, cell, joint, inv.races_joint V ha hb joint conflict⟩
  left
  obtain ⟨writes, other, mixed⟩ := conflict
  have cell : ∀ {wave size} {entry : Nat × Word}, C.Takes wave size entry → entry.1 ≤ byte →
      byte < entry.1 + size → C.cell byte = some (entry.1, size) := by
    intro wave size entry takes low high
    have := takes.1 (byte - entry.1) (by omega)
    rwa [Nat.add_sub_cancel' low] at this
  -- What the other wave reads has one writer, and what it writes is told by `Inv.writes`.
  have reads : b.isAtomic = false → b.ReadsAt space byte → P.Sole C h (interval h) space byte :=
    fun plain read => inv.reads_sole hb plain read
  replace other : (b.isAtomic = false ∧ b.ReadsAt space byte) ∨ b.WritesAt space byte := by
    cases kind : b.isAtomic with
    | false => exact other.imp_left (⟨rfl, ·⟩)
    | true => exact .inr (other.elim (Pending.atomic_reads kind) id)
  rcases inv.writes V ha writes with ⟨single, ownA⟩ | ⟨rfl, accumulated, alone, atomic⟩ |
    ⟨rfl, x, storedA, lowA, highA, takesA⟩ | ⟨lds, -, here⟩
  rotate_right
  · exact absurd ⟨lds, here⟩ joint
  · -- The second wave cannot own the byte too.
    exfalso
    have alone : ¬P.Owned h j (interval h) space byte := by
      intro ownB
      cases space with
      | global => exact different (Option.some.inj (ownA.symm.trans ownB))
      | lds =>
        cases shared rfl
        exact different (congrArg (Prod.mk g) (Option.some.inj (ownA.symm.trans ownB)))
    rcases other with ⟨plain, entry', read, rfl, low', high'⟩ | writes'
    · obtain ⟨-, fixed⟩ := (inv.wave h j).reads b hb plain entry' read (byte - entry'.2) (by omega)
      rw [Nat.add_sub_cancel' low'] at fixed
      rcases fixed with (⟨free, -⟩ | ⟨-, ownB, -⟩) | ⟨lds, ownB, -⟩
      · generalize entry'.1 = space at *
        cases space with
        | global => exact Option.some_ne_none _ (ownA.symm.trans free)
        | lds =>
          cases shared rfl
          exact Option.some_ne_none _ (ownA.symm.trans free)
      · exact alone ownB
      · exact alone (lds ▸ ownB)
    · rcases inv.writes V hb writes' with ⟨-, own⟩ | ⟨rfl, accumulated, -⟩ |
        ⟨rfl, y, -, low, high, takes⟩ | ⟨rfl, -, here⟩
      · exact alone own
      · exact accumulated single
      · exact takes.not_single low high single
      · cases shared rfl
        exact here single
  · exfalso
    rcases other with read | writes'
    · exact accumulated (reads read.1 read.2)
    · rcases inv.writes V hb writes' with ⟨single, -⟩ | ⟨-, -, -, atomic'⟩ |
        ⟨-, y, -, low, high, takes⟩ | ⟨lds, -⟩
      · exact accumulated single
      · exact mixed ⟨atomic, atomic'⟩
      · exact Option.some_ne_none _ ((cell takes low high).symm.trans alone)
      · cases lds
  · have here := cell takesA lowA highA
    have silent : ¬b.ReadsAt .global byte := fun read => by
      cases kind : b.isAtomic with
      | false => exact takesA.not_single lowA highA (reads kind read)
      | true =>
        rcases inv.writes V hb (Pending.atomic_reads kind read) with ⟨single, -⟩ | ⟨-, -, alone, -⟩ |
          ⟨-, y, stored, -⟩ | ⟨lds, -⟩
        · exact takesA.not_single lowA highA single
        · exact Option.some_ne_none _ (here.symm.trans alone)
        · rw [← Pending.puts_global P.globalEnd,
            (Pending.arrived_atomic kind (fun _ _ => P.globalEnd) .global).2] at stored
          cases stored
        · cases lds
    refine ⟨rfl, by rw [here]; simp, silent, x, storedA, ?_⟩
    rcases inv.writes V hb (other.resolve_left fun read => silent read.2) with ⟨single, -⟩ |
      ⟨-, -, alone, -⟩ |
      ⟨-, y, storedB, lowB, highB, takesB⟩ | ⟨lds, -⟩
    · exact absurd single (takesA.not_single lowA highA)
    · exact absurd (here.symm.trans alone) (Option.some_ne_none _)
    · have same := here.symm.trans (cell takesB lowB highB)
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      exact ⟨y, storedB, same.1, same.2, lowA, highA⟩
    · cases lds

variable [DecidableEq Group]

theorem Inv.progress [Fintype Group] (V : P.ValidWith C program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P C path interval n m) (unfinished : ¬m.Finished) :
    ∃ m', m.Step program m' := by
  -- An outstanding operation can always complete.
  have drain : ∀ g i, (m.wave g i).outstanding ≠ [] → ∃ m', m.Step program m' := by
    intro g i some
    cases hv : (m.wave g i).vm with
    | cons op rest => exact ⟨_, .completeVm g i hv (m.allows_coherent g op)⟩
    | nil =>
      cases hl : (m.wave g i).lgkm with
      | cons op rest =>
        exact ⟨_, .completeLgkm g i (before := []) hl (.inr (by simp)) (m.allows_coherent g op)⟩
      | nil =>
        cases hf : (m.wave g i).flat with
        | cons op rest =>
          exact ⟨_, .completeFlat g i (before := []) hf (m.allows_coherent g op)⟩
        | nil => simp [Wave.outstanding, hv, hl, hf] at some
  simp only [Machine.Finished, not_forall] at unfinished
  obtain ⟨g, i, unfinished⟩ := unfinished
  by_cases run : ∃ j, (m.wave g j).status = .running
  · obtain ⟨j, running⟩ := run
    have w := inv.wave g j
    have move := V.moves g j _ (running_lt V w running)
    have status := w.status
    rw [running] at status
    generalize path.point g j (n g j + 1) = y at move
    cases move with
    | regs _ fetch clear effect =>
      rw [← status.1] at fetch
      exact ⟨_, .issue g j (.regs running fetch ((w.effect_eq running (.of_clear clear)).trans effect))⟩
    | memory _ fetch free effect =>
      rw [← status.1] at fetch
      exact ⟨_, .issue g j (.memory running fetch ((w.effect_eq running free).trans effect))⟩
    | wait _ fetch clear effect =>
      rw [← status.1] at fetch
      by_cases idle : (m.wave g j).outstanding = []
      · refine ⟨_, .issue g j (.wait running fetch ((w.effect_eq running (.of_clear clear)).trans effect) ?_)⟩
        simp only [Wave.outstanding, List.append_eq_nil_iff] at idle
        exact ⟨by simp [idle.1.1], by simp [idle.1.2], fun _ _ => idle.2⟩
      · exact drain g j idle
    | barrier _ fetch effect =>
      rw [← status.1] at fetch
      exact ⟨_, .issue g j (.barrier running fetch
        ((w.effect_eq running (.of_clear fun op _ => barrier_no_hazard effect op)).trans effect))⟩
    | exit _ fetch clear effect =>
      rw [← status.1] at fetch
      by_cases idle : (m.wave g j).outstanding = []
      · exact ⟨_, .issue g j (.exit running fetch ((w.effect_eq running (.of_clear clear)).trans effect) idle)⟩
      · exact drain g j idle
  · -- Nobody runs, so the unfinished wave waits and its barrier opens.
    have waiting : (m.wave g i).status = .barrier := by
      cases h : (m.wave g i).status with
      | running => exact absurd ⟨i, h⟩ run
      | barrier => rfl
      | done => exact absurd h unfinished
    exact ⟨_, .release g ⟨i, waiting⟩ fun j running => run ⟨j, running⟩⟩

omit [DecidableEq Group] in
theorem Inv.result [Fintype Group] (V : P.ValidWith C program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P C path interval n m) (finished : m.Finished) :
    P.Outcome C m.global := by
  refine ⟨fun byte alone => ?_, fun byte shared => ?_⟩
  rotate_left
  · obtain ⟨g, i, op, member, entry, stored, low, high⟩ := V.cells_covered byte shared
    have w := inv.wave g i
    have status := w.status
    rw [finished g i] at status
    rw [← status.1] at member
    rcases w.landed .global (.inl rfl) op member with h | h
    · rw [status.2] at h; simp at h
    · exact (h entry stored byte low high).resolve_left fun single => shared single.1.2.1
  by_cases plain : P.Plain .global byte
  rotate_left
  · obtain ⟨kind, sum⟩ := Option.ne_none_iff_exists'.mp plain
    have aligned : byte / 4 * 4 % 4 = 0 := by omega
    have nothing : ∀ g i, left path n m (byte / 4 * 4) g i = 0 := by
      intro g i
      have status := (inv.wave g i).status
      rw [finished g i] at status
      rw [left, status.2, status.1]
      exact unlanded_done _ _
    have word := inv.sum _ kind aligned sum
    simp only [nothing, Finset.sum_const_zero, Multiset.foldl_zero] at word
    have here := congrArg (wordByte · (byte % 4)) word
    simp only [Memory.wordByte_read _ _ _ (show byte % 4 < 4 by omega)] at here
    rwa [show byte / 4 * 4 + byte % 4 = byte by omega] at here
  by_cases single : C.solo byte = none
  swap
  · obtain ⟨⟨g, i⟩, owner⟩ := Option.ne_none_iff_exists'.mp single
    have cell := inv.solo byte g i owner
    have status := (inv.wave g i).status
    rw [finished g i] at status
    have landed : ∀ op ∈ (path.point g i (path.length g i)).issued, op.WritesAt .global byte →
        m.global byte = P.globalEnd byte := fun op issued writes =>
      (cell.lands op (by rw [status.1]; exact issued) writes).resolve_left (by simp [status.2])
    by_cases touched : ∃ op ∈ (path.point g i (path.length g i)).issued, op.WritesAt .global byte
    · obtain ⟨op, issued, writes⟩ := touched
      exact landed op issued writes
    · refine (cell.silent fun op issued writes => touched ⟨op, status.1 ▸ issued, writes⟩).trans ?_
      rcases V.solo_covered byte single with same | ⟨h, j, op, issued, writes⟩
      · exact same.symm
      · -- The only wave that writes to the cell is the one the plan lists.
        exfalso
        have done := (inv.wave h j).status
        rw [finished h j] at done
        obtain ⟨_, rfl, alone⟩ := V.solo_writer (Nat.le_refl _) issued
          (V.issued_holds h j _ (Nat.le_refl _) op issued).choose_spec writes single
        cases (alone.owner writes).symm.trans owner
        exact touched ⟨_, issued, writes⟩
  rcases V.global_covered byte ⟨plain, alone, single⟩ with same
      | ⟨g, i, op, member, entry, stored, low, high⟩
  · exact (inv.global byte ⟨plain, alone, single⟩).elim (·.trans same.symm) id
  · have w := inv.wave g i
    have status := w.status
    rw [finished g i] at status
    rw [← status.1] at member
    rcases w.landed .global (.inl rfl) op member with h | h
    · rw [status.2] at h; simp at h
    · rcases h entry stored byte low high with ⟨-, same, -⟩ | ⟨_, _, _, _, cell, -⟩
      · exact same
      · exact absurd (alone.symm.trans cell) (by simp)

omit [DecidableEq Group] in
/-- The same in whatever order the L2 caches are written back after the program. -/
theorem Inv.leaves [Fintype Group] (V : P.ValidWith C program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P C path interval n m) (finished : m.Finished) {memory : Memory}
    (leaves : m.Leaves memory) : P.Outcome C memory := by
  have result := inv.result V finished
  exact ⟨fun byte alone => (inv.coherent.stays leaves alone).trans (result.1 byte alone),
    fun byte shared => inv.coherent.rests leaves (result.2 byte shared) fun _ _ cell => (V.cell_word cell).2.2⟩

/-- A plan without mixed or joint LDS bytes describes every execution. `Choices.correct` covers the others.
-/
theorem ValidWith.correct [Fintype Group] (V : P.ValidWith C program access start path)
    (single : ∀ g interval byte, ¬C.mixed g interval byte := by exact fun _ _ _ => id)
    (sole : ∀ g interval byte, C.joint g interval byte = none := by exact fun _ _ _ => rfl) :
    start.CorrectWith program access (C.cell · ≠ none) (P.Outcome C)
      (total path (fun _ _ => 0) start) where
  no_fault m h := by obtain ⟨_, _, inv⟩ := Inv.reachable V single sole h; exact inv.no_fault V
  races m h := by
    obtain ⟨_, _, inv⟩ := Inv.reachable V single sole h
    exact fun _ _ _ _ different _ ha _ hb _ _ shared conflict =>
      .inl ((inv.races V different ha hb shared conflict).resolve_right fun ⟨_, _, joint, _⟩ => absurd (joint.symm.trans (sole _ _ _)) (Option.some_ne_none _))
  progress m h := by obtain ⟨_, _, inv⟩ := Inv.reachable V single sole h; exact inv.progress V
  terminates run steps first step := by
    have : ∀ k ≤ steps, ∃ interval n, Inv P C path interval n (run k) ∧
        k + total path n (run k) ≤ total path (fun _ _ => 0) start := by
      intro k
      induction k with
      | zero => intro _; rw [first]; exact ⟨_, _, Inv.initial V, by omega⟩
      | succ k ih =>
        intro bound
        obtain ⟨_, _, inv, le⟩ := ih (by omega)
        obtain ⟨interval, n, inv, less⟩ := inv.step V single sole (step k (by omega))
        exact ⟨interval, n, inv, by omega⟩
    obtain ⟨_, _, _, le⟩ := this steps (Nat.le_refl _)
    omega
  result m h := by obtain ⟨_, _, inv⟩ := Inv.reachable V single sole h; exact inv.result V
  leaves m h finished _ := by obtain ⟨_, _, inv⟩ := Inv.reachable V single sole h; exact inv.leaves V finished

omit [DecidableEq Group] in
theorem Outcome.eq {memory : Memory} (outcome : P.Outcome .none memory) : memory = P.globalEnd :=
  funext fun byte => outcome.1 byte rfl

theorem Valid.correct [Fintype Group] (V : P.Valid program access start path) :
    start.Correct program access P.globalEnd (total path (fun _ _ => 0) start) :=
  have h := V.toWith.correct
  { no_fault := h.no_fault
    no_race := fun m reachable ⟨g, i, h', j, different, a, ha, b, hb, space, byte, shared,
        conflict⟩ =>
      (h.races m reachable g i h' j different a ha b hb space byte shared conflict).elim
        (·.2.1 rfl) fun ⟨_, _, never, _⟩ => never
    progress := h.progress
    terminates := h.terminates
    result := fun m reachable finished => (h.result m reachable finished).eq
    leaves := fun m reachable finished memory left => (h.leaves m reachable finished memory left).eq }

end Plan

end AMDGPU
