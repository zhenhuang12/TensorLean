import AMDGPU.AITER.AttnFwdShared.Stores
import AMDGPU.Symbolic.MetaTheory.LdsHistories

/-!
The runs of the grid have no conflicting accesses and stay inside what a launch allows, for every group and
wave. These are the premises of `grid_of_runs`.
-/

namespace AMDGPU.AITER.AttnFwdShared

open Symbolic Lowering AMDGPU.AITER.AttnFwd Run

set_option maxRecDepth 1000000

attribute [local irreducible] cell lseCell stride pointer

/-- The run of a workgroup, whose second id is its tile. -/
abbrev Object.runOf (object : Object) {L : Dispatch} (g : L.Group) : Run := object.run g.2.1

/-- What all workgroups store if LDS has the history `history`. -/
abbrev Object.storesUnder (object : Object) {L : Dispatch} (launch : Launch L.Group 4)
    (history : L.Group → ℕ → Memory) : Stores L.Group 4 :=
  groupStoresUnder launch (fun g => (object.runOf g).graph) (fun g => (object.runOf g).events) history

/-- LDS of each workgroup if no word is stored with two values. -/
noncomputable abbrev Object.settled (object : Object) {L : Dispatch} (launch : Launch L.Group 4) (g : L.Group) :
    ℕ → Memory :=
  ldsAt launch.global (object.runOf g).graph (object.runOf g).events (launch.regs g) (launch.lds g)

/-- The registers and memories that the run of a workgroup describes. -/
noncomputable abbrev Object.env (object : Object) {L : Dispatch} (launch : Launch L.Group 4) (g : L.Group)
    (i : Fin 4) : Env :=
  historyEnv launch g i (object.settled launch g)

/-- What all workgroups store. -/
noncomputable abbrev Object.stores (object : Object) {L : Dispatch} (launch : Launch L.Group 4) :
    Stores L.Group 4 :=
  object.storesUnder launch (object.settled launch)

/-- The registers of all waves are as the main code expects them. -/
def Prepared (object : Object) (L : Dispatch) (before : Memory) (launch : Launch L.Group 4) : Prop :=
  launch.global = before ∧ ∀ g (i : Fin 4), Ready L before g.1 g.2.1 g.2.2 i (object.env launch g i)

/-- The registers do not depend on LDS. -/
theorem Prepared.under {object : Object} {L : Dispatch} {before : Memory} {launch : Launch L.Group 4}
    (ready : Prepared object L before launch) (g : L.Group) (lds : ℕ → Memory) (i : Fin 4) :
    Ready L before g.1 g.2.1 g.2.2 i (historyEnv launch g i lds) :=
  let here := ready.2 g i
  ⟨here.global, here.base, here.args, here.first, here.second, here.third, here.item⟩

/-- What the object is proved to do. -/
noncomputable abbrev Object.spec (object : Object) : MemSpec :=
  (dense object.share object.queries object.keys object.divide).memSpec ℝ

/-- In every workgroup of every launch that the build serves, LDS is used without conflicts and holds what the
tables of the runs say. -/
def Object.LdsHolds (object : Object) : Prop :=
  ∀ {L : Dispatch} {before : Memory} {B : ℕ} {input : Input object.share object.queries object.keys B}
    {launch : Launch L.Group 4}, Launched L before object.queries object.keys B input →
    Placement L before object.share object.queries object.keys object.divide B → Prepared object L before launch →
    ∀ (g : L.Group) {access : Access}, access.ldsBytes = 32768 →
      ((object.runOf g).tables g.2.1).Facts (object.runOf g).graph (object.runOf g).events launch access g

/-- LDS of a workgroup is as if all of them followed its run. -/
theorem groupStores_lds {Group : Type} {waves : ℕ} (launch : Launch Group waves) (G : Group → Graph)
    (events : Group → List Event) (g : Group) :
    (groupStores launch G events).lds g = (runStores launch (G g) (events g)).lds g := rfl

theorem Run.lds_safe {Group : Type} {run : Run} {tile : ℕ} {G : Group → Graph} {events : Group → List Event}
    {launch : Launch Group 4} {access : Access} {g : Group}
    (lds : (run.tables tile).Facts (G g) (events g) launch access g) (i : Fin 4) {event : Event}
    (listed : event ∈ events g) (covered : LdsTables.covers event = true) :
    event.Safe (groupStores launch G events) access g (storedEnv launch (G g) (events g) g i) (G g) :=
  LdsTables.covers_safe (groupStores_lds launch G events g).symm covered (lds.safe i event listed covered)

variable {object : Object} {L : Dispatch} {before : Memory} {queries keys B : ℕ} {divide : Bool}
  {input : Input object.share object.queries object.keys B} {launch : Launch L.Group 4} {history : L.Group → ℕ → Memory}

theorem oCell_eq {z r x c : ℕ} (hz : z < B) (hr : r < queries) (hx : x < 2) (hc : c < 128) :
    oCell L ((⟨z, hz⟩, ⟨r, hr⟩, ⟨x, hx⟩, ⟨c, hc⟩) : Place 2 queries B) = cell L 32 76 80 84 z r x c := by
  rw [oCell]

theorem lCell_eq {z x r : ℕ} (hz : z < B) (hx : x < 2) (hr : r < queries) :
    lCell L ((⟨z, hz⟩, ⟨x, hx⟩, ⟨r, hr⟩) : Row queries B) = lseCell L z x r := by
  rw [lCell]

section

variable (facts : object.Facts) (lds : object.LdsHolds) (launched : Launched L before object.queries object.keys B input)
  (place : Placement L before object.share object.queries object.keys object.divide B)

include launched place

theorem ids (g : L.Group) : g.1.val < 2 ∧ g.2.2.val < B ∧ g.2.2.val < 2 ^ 32 :=
  ⟨lt_of_lt_of_eq g.1.isLt launched.gridX, lt_of_lt_of_eq g.2.2.isLt launched.gridZ,
    lt_trans g.2.2.isLt (place.legal.groups .z).2⟩

omit place in
include facts in
theorem runs_facts (g : L.Group) :
    (object.runOf g).Facts object.code object.share.group object.queries object.keys g.2.1 :=
  facts.runs _ (lt_of_lt_of_eq g.2.1.isLt launched.gridY)

omit facts in
include lds in
theorem lds_safe (ready : Prepared object L before launch) (g : L.Group) (i : Fin 4) {event : Event}
    (listed : event ∈ (object.runOf g).events) (covered : LdsTables.covers event = true) :
    event.Safe (object.stores launch) (object.spec.access ℝ L before) g (object.env launch g i)
      (object.runOf g).graph := by
  have size : (object.spec.access ℝ L before).ldsBytes = 32768 := rfl
  exact Run.lds_safe (G := fun g => (object.runOf g).graph) (events := fun g => (object.runOf g).events)
    (lds launched place ready g size) i listed covered

include facts in
theorem global_written (ready : Prepared object L before launch) {w : L.Group × Fin 4} {entry : Stored}
    (member : entry ∈ (object.storesUnder launch history).global w) :
    Written (object.runOf w.1) object.queries L w.1.1 w.1.2.1 w.1.2.2 w.2 (historyEnv launch w.1 w.2 (history w.1)) entry := by
  obtain ⟨two, inside, small⟩ := ids launched place w.1
  have here := ready.under w.1 (history w.1) w.2
  change entry ∈ globalStoresIn (operations (historyEnv launch w.1 w.2 (history w.1)) _ _) at member
  exact stored_written (runs_facts facts launched w.1) launched place here inside small two member

omit launched place in
/-- Every byte of a stored word belongs to an element of an output. -/
theorem written_cell {run : Run} {queries x y z i : ℕ} {env : Env} {entry : Stored} (two : x < 2) (inside : z < B)
    (written : Written run queries L x y z i env entry) {byte : ℕ} (at_ : At entry byte) :
    (∃ p : Place 2 queries B, oCell L p ≤ byte ∧ byte < oCell L p + 2) ∨ ∃ r : Row queries B, lCell L r ≤ byte ∧ byte < lCell L r + 4 := by
  obtain ⟨low, high⟩ := at_
  cases written with
  | output k j lane address width kSmall jSmall row there =>
    dsimp only at low high
    by_cases first : byte < address + 2
    · refine .inl ⟨(⟨z, inside⟩, ⟨128 * y + (storedRow run.nodes.rowwise k i lane), row⟩, ⟨x, two⟩,
        ⟨columnOf run.nodes.rowwise run.nodes.width k j lane, by have := columnOf_small width kSmall jSmall lane.isLt; omega⟩), ?_⟩
      rw [oCell_eq, ← there]
      omega
    · refine .inl ⟨(⟨z, inside⟩, ⟨128 * y + (storedRow run.nodes.rowwise k i lane), row⟩, ⟨x, two⟩,
        ⟨columnOf run.nodes.rowwise run.nodes.width k j lane + 1, columnOf_small width kSmall jSmall lane.isLt⟩), ?_⟩
      rw [oCell_eq, cell_next, ← there]
      omega
  | sum lane address first row there =>
    dsimp only at low high
    refine .inr ⟨(⟨z, inside⟩, ⟨x, two⟩, ⟨128 * y + (64 * i + lane), row⟩), ?_⟩
    rw [lCell_eq, ← there]
    omega

omit launched in
theorem written_allowed {run : Run} {x y z i : ℕ} {env : Env} {entry : Stored} (two : x < 2) (inside : z < B)
    (written : Written run object.queries L x y z i env entry) : entry.address % 4 = 0 ∧
      ∀ k < 4, (object.spec.access ℝ L before).writable (entry.address + k) := by
  refine ⟨by cases written <;> assumption, fun k small => ?_⟩
  have inside : At entry (entry.address + k) := ⟨by omega, by cases written <;> (dsimp only; omega)⟩
  rcases written_cell two ‹_› written inside with ⟨p, low, high⟩ | ⟨r, low, high⟩
  · exact place.writeO p _ low high
  · exact place.writeL r _ low high

include facts in
/-- A byte of an input or of the arguments is not stored. -/
theorem input_unwritten (ready : Prepared object L before launch) {a : ℤ} (cell : InputCell L object.share object.queries object.keys B a) {byte : ℕ}
    (low : a ≤ byte) (high : byte < a + 2) (w : L.Group × Fin 4) :
    ∀ entry ∈ (object.storesUnder launch history).global w, ¬At entry byte := by
  intro entry member at_
  obtain ⟨two, inside, -⟩ := ids launched place w.1
  rcases written_cell two inside (global_written facts launched place ready member) at_ with ⟨p, l, h⟩ | ⟨r, l, h⟩
  · rcases place.outputInput p a cell with apart | apart <;> simp only [Width.bytes] at apart <;> omega
  · rcases place.rowInput r a cell with apart | apart <;> simp only [Width.bytes] at apart <;> omega

include facts in
theorem kernarg_unwritten (ready : Prepared object L before launch) {k : ℕ} (small : k < 168) (w : L.Group × Fin 4) :
    ∀ entry ∈ (object.storesUnder launch history).global w, ¬At entry (L.kernargBase + k) := by
  intro entry member at_
  obtain ⟨two, inside, -⟩ := ids launched place w.1
  rcases written_cell two inside (global_written facts launched place ready member) at_ with ⟨p, l, h⟩ | ⟨r, l, h⟩
  · rcases place.outputKernarg p k small with apart | apart <;> simp only [Width.bytes] at apart <;> omega
  · rcases place.rowKernarg r k small with apart | apart <;> simp only [Width.bytes] at apart <;> omega

include facts in
theorem oneGlobal (ready : Prepared object L before launch) : OneWriter (object.storesUnder launch history).global := by
  intro v w a memberA b memberB byte atA atB
  obtain ⟨twoV, insideV, -⟩ := ids launched place v.1
  obtain ⟨twoW, insideW, -⟩ := ids launched place w.1
  have groups (first : v.1.1.val = w.1.1.val) (second : v.1.2.1.val = w.1.2.1.val)
      (third : v.1.2.2.val = w.1.2.2.val) (wave : v.2.val = w.2.val) : v = w :=
    Prod.ext (Prod.ext (Fin.ext first) (Prod.ext (Fin.ext second) (Fin.ext third))) (Fin.ext wave)
  have writtenA := global_written facts launched place ready memberA
  have writtenB := global_written facts launched place ready memberB
  -- one byte of two output words lies in one element
  have elements {x x' z z' r r' c c' : ℕ} (hx : x < 2) (hx' : x' < 2) (hz : z < B) (hz' : z' < B) (hr : r < object.queries)
      (hr' : r' < object.queries) (hc : c + 1 < 128) (hc' : c' + 1 < 128) (even : c % 2 = 0) (even' : c' % 2 = 0)
      (l : cell L 32 76 80 84 z r x c ≤ byte) (h : byte < cell L 32 76 80 84 z r x c + 4)
      (l' : cell L 32 76 80 84 z' r' x' c' ≤ byte) (h' : byte < cell L 32 76 80 84 z' r' x' c' + 4) :
      x = x' ∧ z = z' ∧ r = r' ∧ c = c' := by
    have part {x z r c : ℕ} (hx : x < 2) (hz : z < B) (hr : r < object.queries) (hc : c + 1 < 128)
        (l : cell L 32 76 80 84 z r x c ≤ byte) (h : byte < cell L 32 76 80 84 z r x c + 4) :
        ∃ (e : ℕ) (_ : e < 2) (small : c + e < 128), oCell L ((⟨z, hz⟩, ⟨r, hr⟩, ⟨x, hx⟩, ⟨c + e, small⟩) : Place 2 object.queries B) ≤ byte ∧
          byte < oCell L ((⟨z, hz⟩, ⟨r, hr⟩, ⟨x, hx⟩, ⟨c + e, small⟩) : Place 2 object.queries B) + 2 := by
      by_cases first : (byte : ℤ) < cell L 32 76 80 84 z r x c + 2
      · refine ⟨0, by omega, by omega, ?_⟩
        rw [oCell_eq, Nat.add_zero]
        exact ⟨l, first⟩
      · refine ⟨1, by omega, hc, ?_⟩
        rw [oCell_eq, cell_next]
        omega
    obtain ⟨e, he, small, l1, h1⟩ := part hx hz hr hc l h
    obtain ⟨e', he', small', l2, h2⟩ := part hx' hz' hr' hc' l' h'
    by_contra other
    have apart := place.outputs (⟨z, hz⟩, ⟨r, hr⟩, ⟨x, hx⟩, ⟨c + e, small⟩) (⟨z', hz'⟩, ⟨r', hr'⟩, ⟨x', hx'⟩, ⟨c' + e', small'⟩)
      (fun same => other (by
        simp only [Prod.mk.injEq, Fin.mk.injEq] at same
        omega))
    rcases apart with apart | apart <;> simp only [Width.bytes] at apart <;> omega
  cases writtenA with
  | output k j lane address width kSmall jSmall row there =>
    cases writtenB with
    | output k' j' lane' address' width' kSmall' jSmall' row' there' =>
      obtain ⟨la, ha⟩ := atA
      obtain ⟨lb, hb⟩ := atB
      dsimp only at la ha lb hb
      obtain ⟨first, third, row, column⟩ := elements twoV twoW insideV insideW (r := 128 * v.1.2.1 + (storedRow (object.runOf v.1).nodes.rowwise k v.2 lane))
        (r' := 128 * w.1.2.1 + (storedRow (object.runOf w.1).nodes.rowwise k' w.2 lane')) (c := columnOf (object.runOf v.1).nodes.rowwise (object.runOf v.1).nodes.width k j lane)
        (c' := columnOf (object.runOf w.1).nodes.rowwise (object.runOf w.1).nodes.width k' j' lane')
        row row' (columnOf_small width kSmall jSmall lane.isLt) (columnOf_small width' kSmall' jSmall' lane'.isLt)
        columnOf_even columnOf_even (by omega) (by omega) (by omega) (by omega)
      have low := storedRow_small width kSmall v.2.isLt lane.isLt
      have low' := storedRow_small width' kSmall' w.2.isLt lane'.isLt
      have group : v.1 = w.1 := Prod.ext (Fin.ext first) (Prod.ext (Fin.ext (by omega)) (Fin.ext third))
      obtain ⟨g, i⟩ := v
      obtain ⟨g', i'⟩ := w
      obtain rfl : g = g' := group
      obtain ⟨wave, rfl, rfl, sameLane⟩ := spot_injective width i.isLt i'.isLt jSmall jSmall' lane.isLt lane'.isLt (Nat.add_left_cancel row) column
      obtain rfl : i = i' := Fin.ext wave
      obtain rfl : lane = lane' := Fin.ext sameLane
      obtain rfl : address = address' := by exact_mod_cast there.trans there'.symm
      exact ⟨rfl, rfl⟩
    | sum lane' address' first' row' there' =>
      have small := columnOf_small width kSmall jSmall lane.isLt
      rcases written_cell twoV insideV (.output k j lane address width kSmall jSmall row there ‹_›) atA with
        ⟨p, l, h⟩ | ⟨r, l, h⟩
      · obtain ⟨lb, hb⟩ := atB
        dsimp only at lb hb
        have apart := place.outputRow p (⟨_, insideW⟩, ⟨_, twoW⟩, ⟨128 * w.1.2.1 + (64 * w.2 + lane'), row'⟩)
        rw [lCell_eq, ← there'] at apart
        rcases apart with apart | apart <;> simp only [Width.bytes] at apart <;> omega
      · obtain ⟨la, ha⟩ := atA
        dsimp only at la ha
        exfalso
        by_cases half : byte < address + 2
        · have apart := place.outputRow (⟨_, insideV⟩, ⟨128 * v.1.2.1 + (storedRow (object.runOf v.1).nodes.rowwise k v.2 lane), row⟩, ⟨_, twoV⟩,
            ⟨_, Nat.lt_of_succ_lt small⟩) r
          rw [oCell_eq, ← there] at apart
          rcases apart with apart | apart <;> simp only [Width.bytes] at apart <;> omega
        · have apart := place.outputRow (⟨_, insideV⟩, ⟨128 * v.1.2.1 + (storedRow (object.runOf v.1).nodes.rowwise k v.2 lane), row⟩, ⟨_, twoV⟩,
            ⟨_, small⟩) r
          rw [oCell_eq, cell_next, ← there] at apart
          rcases apart with apart | apart <;> simp only [Width.bytes] at apart <;> omega
  | sum lane address first row there =>
    cases writtenB with
    | output k' j' lane' address' width' kSmall' jSmall' row' there' =>
      have small := columnOf_small width' kSmall' jSmall' lane'.isLt
      exfalso
      obtain ⟨la, ha⟩ := atA
      obtain ⟨lb, hb⟩ := atB
      dsimp only at la ha lb hb
      by_cases half : byte < address' + 2
      · have apart := place.outputRow (⟨_, insideW⟩, ⟨128 * w.1.2.1 + (storedRow (object.runOf w.1).nodes.rowwise k' w.2 lane'), row'⟩, ⟨_, twoW⟩,
          ⟨_, Nat.lt_of_succ_lt small⟩) (⟨_, insideV⟩, ⟨_, twoV⟩, ⟨128 * v.1.2.1 + (64 * v.2 + lane), row⟩)
        rw [oCell_eq, lCell_eq, ← there', ← there] at apart
        rcases apart with apart | apart <;> simp only [Width.bytes] at apart <;> omega
      · have apart := place.outputRow (⟨_, insideW⟩, ⟨128 * w.1.2.1 + (storedRow (object.runOf w.1).nodes.rowwise k' w.2 lane'), row'⟩, ⟨_, twoW⟩,
          ⟨_, small⟩) (⟨_, insideV⟩, ⟨_, twoV⟩, ⟨128 * v.1.2.1 + (64 * v.2 + lane), row⟩)
        rw [oCell_eq, cell_next, lCell_eq, ← there', ← there] at apart
        rcases apart with apart | apart <;> simp only [Width.bytes] at apart <;> omega
    | sum lane' address' first' row' there' =>
      obtain ⟨la, ha⟩ := atA
      obtain ⟨lb, hb⟩ := atB
      dsimp only at la ha lb hb
      have same : v.1.1.val = w.1.1.val ∧ v.1.2.2.val = w.1.2.2.val ∧ 128 * v.1.2.1.val + (64 * v.2.val + lane) = 128 * w.1.2.1.val + (64 * w.2.val + lane') := by
        by_contra other
        have apart := place.rows (⟨_, insideV⟩, ⟨_, twoV⟩, ⟨128 * v.1.2.1 + (64 * v.2 + lane), row⟩)
          (⟨_, insideW⟩, ⟨_, twoW⟩, ⟨128 * w.1.2.1 + (64 * w.2 + lane'), row'⟩) (fun same => other (by
            simp only [Prod.mk.injEq, Fin.mk.injEq] at same
            omega))
        rw [lCell_eq, lCell_eq, ← there, ← there'] at apart
        rcases apart with apart | apart <;> simp only [Width.bytes] at apart <;> omega
      cases groups same.1 (by omega) same.2.1 (by omega)
      obtain rfl : lane = lane' := Fin.ext (by omega)
      obtain rfl : address = address' := by exact_mod_cast there.trans there'.symm
      exact ⟨rfl, rfl⟩

omit launched in
theorem global_safe_of {run : Run} (wf : run.graph.Wf) {event : Event} {g : L.Group} {env : Env} {i : Fin 4}
    (two : g.1.val < 2) (inside : g.2.2.val < B) (ok : run.storeOk event = true)
    (written : ∀ {interval op}, event = .access interval op →
      ∀ {entry}, entry ∈ entriesOf (op.denote env run.graph) .global →
        Written run object.queries L g.1 g.2.1 g.2.2 i env entry) :
    event.Safe (object.storesUnder launch history) (object.spec.access ℝ L before) g env run.graph := by
  have store {interval low high base top offset records data words} (same : event = .access interval
      (.store low high (.buffer base top offset records) data words)) (one : run.graph.isOnes low = true)
      (two' : run.graph.isOnes high = true) :
      event.Safe (object.storesUnder launch history) (object.spec.access ℝ L before) g env run.graph := by
    subst same
    refine store_safe fun lane entry listed byte found => ?_
    have stored : ⟨byte, 4, run.graph.value env entry.2 lane⟩ ∈ entriesOf
        ((SymOp.store low high (.buffer base top offset records) data words).denote env run.graph) .global :=
      mem_storeEntries.mpr ⟨lane, full_mask wf env one two' lane, entry, listed, byte, found, rfl⟩
    exact written_allowed place two inside (written rfl stored)
  rcases Bool.or_eq_true_iff.mp ok with some | fine
  · obtain ⟨k, -, fine⟩ := List.any_eq_true.mp some
    unfold outputIs at fine
    split at fine
    · simp only [Bool.and_eq_true] at fine
      exact store rfl fine.1 fine.2.1
    · cases fine
  · unfold sumIs at fine
    split at fine
    · simp only [Bool.and_eq_true] at fine
      exact store rfl fine.1 fine.2.1
    · cases fine

include facts in
/-- Two neighbouring elements of an input may be read, and nobody stores there. -/
theorem input_free (ready : Prepared object L before launch) {byte : ℕ} {base oz oh om z r x c : ℕ}
    (cells : InputCell L object.share object.queries object.keys B (cell L base oz oh om z r x c) ∧ InputCell L object.share object.queries object.keys B (cell L base oz oh om z r x (c + 1 : ℕ)))
    (address : (byte : ℤ) = cell L base oz oh om z r x c) :
    (∀ k < 4, (object.spec.access ℝ L before).readable (byte + k)) ∧
      ∀ w, ∀ entry ∈ (object.storesUnder launch history).global w, ∀ k < 4, ¬At entry (byte + k) := by
  have part (k : ℕ) (small : k < 4) : ∃ a, InputCell L object.share object.queries object.keys B a ∧ a ≤ (byte + k : ℕ) ∧ ((byte + k : ℕ) : ℤ) < a + 2 := by
    by_cases first : k < 2
    · exact ⟨_, cells.1, by rw [← address]; omega⟩
    · refine ⟨_, cells.2, ?_⟩
      rw [cell_next, ← address]
      omega
  constructor
  · intro k small
    obtain ⟨a, inside, low, high⟩ := part k small
    exact place.readInput a inside _ low high
  · intro w entry member k small
    obtain ⟨a, inside, low, high⟩ := part k small
    exact input_unwritten facts launched place ready inside low high w entry member

include facts in
/-- Operations on global memory are safe under every history of LDS. -/
theorem safe_of_covered (ready : Prepared object L before launch) (g : L.Group) (i : Fin 4)
    (covered : ∀ event ∈ (object.runOf g).events, LdsTables.covers event = true →
      event.Safe (object.storesUnder launch history) (object.spec.access ℝ L before) g (historyEnv launch g i (history g))
        (object.runOf g).graph) :
    ∀ event ∈ (object.runOf g).events, event.Safe (object.storesUnder launch history) (object.spec.access ℝ L before) g
      (historyEnv launch g i (history g)) (object.runOf g).graph := by
  intro event listed
  obtain ⟨two, inside, small⟩ := ids launched place g
  have run := runs_facts facts launched g
  have wf := run.ends.wf
  have here := ready.under g (history g) i
  have kind := List.all_eq_true.mp run.classified event listed
  have load {offsets : List Id} {form : ℕ → ℕ → ℕ → Affine}
      (entries : ∀ entry ∈ offsets.zipIdx, (entry.1, form entry.2) ∈
        (object.runOf g).forms object.share.group object.queries object.keys g.2.1 g.1) (k id : ℕ) (found : offsets[k]? = some id)
      (lane : Fin 64) : (object.runOf g).graph.value (historyEnv launch g i (history g)) id lane =
        (form k i lane).value (atoms L g.2.2) :=
    forms_value run place.kernarg two rfl here (entries _ (mem_zipIdx found)) lane
  simp only [Bool.or_eq_true] at kind
  rcases kind with local' | argument | q | k | v | stored | decided
  · exact covered event listed local'
  · refine argument_safe wf here.base ?_ (fun byte inside => ⟨place.readKernarg byte inside, fun w =>
      kernarg_unwritten facts launched place ready inside w⟩) argument
    have := place.legal.aligned
    change L.kernargBase % 8 = 0 at this
    omega
  · refine tensor_load_safe (place := stacked) wf (k0 := 0) (first := 128 * g.2.1) (tensorQ launched place) here inside small two (by decide)
      (load fun entry member => ?_) (fun row column byte hr hc address => ?_) q
    · exact List.mem_append_left _ (List.mem_map_of_mem (f := fun entry : ℕ × ℕ =>
        (entry.1, loadForm stacked object.queries (128 * g.2.1) 3 4 22 g.1 entry.2)) member)
    exact input_free facts launched place ready ⟨.inl ⟨(⟨_, inside⟩, ⟨row, hr⟩, ⟨_, two⟩, ⟨column, by omega⟩), rfl⟩,
      .inl ⟨(⟨_, inside⟩, ⟨row, hr⟩, ⟨_, two⟩, ⟨column + 1, hc⟩), rfl⟩⟩ address
  · refine tensor_load_safe (place := stacked) wf (k0 := 2) (first := 0) (tensorK launched place) here inside small (object.share.head_small two) (by decide)
      (load fun entry member => ?_) (fun row column byte hr hc address => ?_) k
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun entry : ℕ × ℕ =>
        (entry.1, loadForm stacked object.keys 0 6 7 25 (g.1 / object.share.group) entry.2)) member))
    exact input_free facts launched place ready ⟨.inr (.inl ⟨(⟨_, inside⟩, ⟨row, hr⟩, ⟨_, object.share.head_small two⟩, ⟨column, by omega⟩), rfl⟩),
      .inr (.inl ⟨(⟨_, inside⟩, ⟨row, hr⟩, ⟨_, object.share.head_small two⟩, ⟨column + 1, hc⟩), rfl⟩)⟩ address
  · refine tensor_load_safe (place := (object.runOf g).valueRow) wf (k0 := 4) (first := 0) (tensorV launched place) here inside small (object.share.head_small two) (by decide)
      (load fun entry member => ?_) (fun row column byte hr hc address => ?_) v
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map_of_mem (f := fun entry : ℕ × ℕ =>
          (entry.1, loadForm (object.runOf g).valueRow object.keys 0 9 10 28 (g.1 / object.share.group) entry.2)) member)))
    exact input_free facts launched place ready ⟨.inr (.inr ⟨(⟨_, inside⟩, ⟨row, hr⟩, ⟨_, object.share.head_small two⟩, ⟨column, by omega⟩), rfl⟩),
      .inr (.inr ⟨(⟨_, inside⟩, ⟨row, hr⟩, ⟨_, object.share.head_small two⟩, ⟨column + 1, hc⟩), rfl⟩)⟩ address
  · exact global_safe_of place wf two inside stored fun same _ entry =>
      written_of_store run launched place here inside small two (same ▸ stored) entry
  · unfold isDecided at decided
    split at decided
    · rename_i condition taken
      have member : (condition, taken) ∈ (object.runOf g).decisions := List.mem_filterMap.mpr ⟨_, listed, rfl⟩
      have value := forms_value run place.kernarg two rfl here (id := condition)
        (form := fun _ _ => ⟨taken.toNat, []⟩) (by
          refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_cons_of_mem _ ?_))))
          exact List.mem_map_of_mem (f := fun entry : Id × Bool => (entry.1, fun _ _ : ℕ => (⟨entry.2.toNat, []⟩ : Affine))) member) 0
      change ((object.runOf g).graph.value _ condition 0 != 0) = taken
      rw [value]
      cases taken <;> rfl
    · cases decided

include facts lds in
theorem all_safe (ready : Prepared object L before launch) (g : L.Group) (i : Fin 4) :
    ∀ event ∈ (object.runOf g).events, event.Safe (object.stores launch) (object.spec.access ℝ L before) g
      (object.env launch g i) (object.runOf g).graph :=
  safe_of_covered facts launched place ready g i fun _ listed => lds_safe lds launched place ready g i listed

include facts in
/-- Only bytes of the outputs change. -/
theorem frame_kept (ready : Prepared object L before launch) :
    object.spec.frame ℝ L before (landed (object.storesUnder launch history).global launch.global) := by
  intro byte free
  refine (landed_frame launch.global fun w entry member at_ => ?_).trans (congrFun ready.1 byte)
  obtain ⟨two, inside, -⟩ := ids launched place w.1
  rcases written_cell two inside (global_written facts launched place ready member) at_ with ⟨p, l, h⟩ | ⟨r, l, h⟩
  · exact free (place.writeO p byte l h)
  · exact free (place.writeL r byte l h)

end

/-- Runs whose tables take no fact about the calculated values for granted. -/
theorem Object.lds_of_check (facts : object.Facts)
    (checked : ∀ tile < (object.queries + 127) / 128,
      ((object.run tile).tables tile).check (object.run tile).graph (object.run tile).events = true)
    (plain : ∀ tile < (object.queries + 127) / 128, (object.run tile).lds.numbers = []) : object.LdsHolds := by
  intro L before B input launch launched place ready g access size
  have run := runs_facts facts launched g
  obtain ⟨bounds, time⟩ := run.ends.time
  exact LdsTables.check_sound run.ends.wf time (checked _ (lt_of_lt_of_eq g.2.1.isLt launched.gridY)) launch size (fun i => bare_holds (ready.2 g i))
    (plain _ (lt_of_lt_of_eq g.2.1.isLt launched.gridY))

end AMDGPU.AITER.AttnFwdShared
