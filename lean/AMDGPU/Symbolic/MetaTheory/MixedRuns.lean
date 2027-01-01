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

/-- Another memory that the stores of an interval may leave belongs to a history that is the same before
and in other workgroups. -/
theorem History.replace (c : History launch G events) (wf : G.Wf)
    (time : timely G bounds events = true) {g : Group} {t : Nat}
    (words : ∀ lds interval, Words (historyStores launch G events g lds interval)) {after : Memory}
    (settled : Settles (historyStores launch G events g (c.1 g) t) (c.1 g t) after) :
    ∃ c' : History launch G events, (∀ h s, h ≠ g ∨ s ≤ t → c'.1 h s = c.1 h s) ∧ c'.1 g (t + 1) = after := by
  classical
  let changed : Nat → Memory := Function.update (c.1 g) (t + 1) after
  have old {k} (le : k ≤ t) : changed k = c.1 g k := Function.update_of_ne (by omega) ..
  obtain ⟨whole, kept, lands⟩ := Lands.extend (n := t + 1) (lds := changed) wf time words
    ((old (Nat.zero_le _)).trans (c.2 g).start) fun interval below => by
      rw [historyStores_congr wf time fun k le => old (by omega), old (by omega)]
      by_cases now : interval = t
      · subst now
        rw [show changed (interval + 1) = _ from Function.update_self ..]
        exact settled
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

variable {joint : Shares}

section Joint

variable {G : Graph} {lds : Group → Nat → Memory} {g : Group} {t byte : Nat} {cell : Joint}

theorem joint_iff : (historyCells launch G events joint lds).joint g t byte = some cell ↔
    joint t (byte / 4 * 4) ∧ joint.cell t byte = cell := by
  classical
  unfold historyCells
  dsimp only
  split
  · rename_i here; simp [here]
  · rename_i free; simp [free]

/-- The bounds of a cell, and that it only depends on the word of the byte. -/
theorem _root_.AMDGPU.Symbolic.Shares.cell_bounds (joint : Shares) {t : Nat} (byte : Nat) (positive : 0 < joint.words t) :
    (joint.cell t byte).address ≤ byte ∧ byte < (joint.cell t byte).address + (joint.cell t byte).width ∧
      (joint.cell t byte).address % 4 = 0 := by
  have low := Nat.div_mul_le_self (byte / 4) (joint.words t)
  have high := Nat.lt_div_mul_add (a := byte / 4) positive
  simp only [Shares.cell]
  omega

theorem _root_.AMDGPU.Symbolic.Shares.cell_word (joint : Shares) {t : Nat} (byte : Nat) (positive : 0 < joint.words t) :
    (joint.cell t byte).word byte = byte / 4 * 4 := by
  have := joint.cell_bounds (t := t) byte positive
  simp only [Joint.word]; omega

theorem _root_.AMDGPU.Symbolic.Shares.cell_of_word (joint : Shares) {t byte other : Nat} (same : other / 4 = byte / 4) :
    joint.cell t other = joint.cell t byte := by
  simp only [Shares.cell, same]

theorem _root_.AMDGPU.Symbolic.Shares.cell_inside (joint : Shares) {t k : Nat} (byte : Nat)
    (small : k < (joint.cell t byte).width) : joint.cell t ((joint.cell t byte).address + k) = joint.cell t byte ∧
      ((joint.cell t byte).address + k) / 4 * 4 =
        4 * (byte / 4 / joint.words t * joint.words t + k / 4) := by
  simp only [Shares.cell] at small ⊢
  have quotient : (4 * (byte / 4 / joint.words t * joint.words t) + k) / 4 =
      byte / 4 / joint.words t * joint.words t + k / 4 := by omega
  have less : k / 4 < joint.words t := by omega
  rw [quotient]
  refine ⟨?_, Nat.mul_comm _ _⟩
  rw [show (byte / 4 / joint.words t * joint.words t + k / 4) / joint.words t = byte / 4 / joint.words t by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt less, Nat.zero_add]]

theorem ldsOwner_joint (here : joint t (byte / 4 * 4)) :
    (historyPlan launch G events joint lds).ldsOwner g t byte = none := by
  classical exact ite_eq_left here

theorem ldsOwner_free (free : ¬joint t (byte / 4 * 4)) : (historyPlan launch G events joint lds).ldsOwner g t byte =
    writer (historyStores launch G events g (lds g) t) byte := by
  classical exact ite_eq_right free

end Joint

/-- The stores of the waves under a history. -/
def storesUnder (launch : Launch Group waves) (G : Graph) (events : List Event)
    (lds : Group → Nat → Memory) : Stores Group waves where
  global := historyGlobal launch G events lds
  lds g := historyStores launch G events g (lds g)

/-- What is left to prove of the operations of a run. -/
structure MixedFacts (joint : Shares) (launch : Launch Group waves) (access : Access) (G : Graph)
    (events : List Event) : Prop where
  words : ∀ g lds interval, Words (historyStores launch G events g lds interval)
  owner : ∀ g lds interval, (∀ address, ¬joint interval address) →
    OneOwner (historyStores launch G events g lds interval)
  /-- An interval with a joint word has no other stores to LDS. -/
  listed : ∀ g lds interval address, joint interval address →
    ∀ i, ∀ entry ∈ historyStores launch G events g lds interval i, joint interval entry.address
  covered : ∀ g lds interval address, joint interval address →
    ∃ i, ∃ entry ∈ historyStores launch G events g lds interval i, entry.address = address
  /-- All words of a cell are joint. -/
  whole : ∀ interval address, joint interval address → ∀ k < joint.words interval,
    joint interval (4 * (address / 4 / joint.words interval * joint.words interval + k))
  positive : ∀ interval address, joint interval address → 0 < joint.words interval
  /-- There each access of a store writes one cell. -/
  accesses : ∀ g i lds interval address, joint interval address → ∀ op, Event.access interval op ∈ events →
    ∀ (index : Nat) (entry : Nat × Word), ((op.denote (historyEnv launch g i lds) G).stores .lds)[index]? = some entry →
      (op.denote (historyEnv launch g i lds) G).width = 4 * joint.words interval ∧
        ∃ value, (op.denote (historyEnv launch g i lds) G).access? index =
          some ((joint.cell interval entry.1).address, value)
  same : ∀ (c : History launch G events) g interval address, joint interval address →
    ∀ i, ∀ a ∈ historyStores launch G events g (c.1 g) interval i, a.address = address →
    ∀ j, ∀ b ∈ historyStores launch G events g (c.1 g) interval j, b.address = address →
      F32.SameNumber a.value b.value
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
    (planEnv (historyPlan launch G events joint lds) launch g i).SameUntil interval
      (historyEnv launch g i (lds g)) := ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun _ _ => rfl⟩

variable {G : Graph}

theorem MixedFacts.unowned (facts : MixedFacts joint launch access G events) {g : Group} {lds : Nat → Memory}
    {interval : Nat} {i : Fin waves} {entry : Stored}
    (member : entry ∈ historyStores launch G events g lds interval i) (none : ¬joint interval entry.address) :
    ∀ address, ¬joint interval address := fun address here =>
  none (facts.listed g lds interval address here i entry member)

/-- Every event holds in the plan of a history. -/
theorem MixedFacts.holds (facts : MixedFacts joint launch access G events) (wf : G.Wf)
    (time : timely G bounds events = true) (c : History launch G events) (g : Group) (i : Fin waves) :
    ∀ event ∈ events, event.HoldsWith (historyPlan launch G events joint c.1) (historyCells launch G events joint c.1)
      access g i (planEnv (historyPlan launch G events joint c.1) launch g i) G := by
  intro event member
  have ok := facts.safe c g i event member
  have same := planEnv_same (launch := launch) (events := events) (joint := joint) G c.1 g i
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
        (historyPlan launch G events joint c.1).Owned g i interval .global (entry.1 + k) ∧
        (historyPlan launch G events joint c.1).target g interval .global (entry.1 + k) = wordByte entry.2 k := by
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
          refine ⟨?_, ((c.2 g).settles interval).free _ free⟩
          by_cases here : joint interval ((address + k) / 4 * 4)
          · exact ldsOwner_joint here
          · exact (ldsOwner_free here).trans (writer_free free)
      · intro space entry stored k small
        cases space
        · exact global entry stored k small
        · rw [none] at stored; cases stored
    · right
      refine ⟨allowed, eq ▸ SymOp.stores_reads plain (eq ▸ none), fun space entry stored => ?_, late⟩
      cases space
      · exact .inl (global entry stored)
      · obtain ⟨four, aligned⟩ : pending.size = 4 ∧ entry.1 % 4 = 0 := facts.words g _ _ i _ (toLds entry stored)
        have word : ∀ k < 4, (entry.1 + k) / 4 * 4 = entry.1 := fun k small => by omega
        by_cases here : joint interval entry.1
        · have accesses := facts.accesses g i (c.1 g) _ _ here op member
          rw [eq] at accesses
          obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp stored
          refine .inr (.inr (.inr ⟨rfl, joint.cell interval entry.1, (accesses index entry found).1.symm,
            (joint.cell_word _ (facts.positive _ _ here)).trans (by omega),
            fun k small => ?_, ⟨here, i, _, toLds entry stored, rfl, rfl⟩,
            fun index found => (accesses index entry found).2⟩))
          exact joint_iff.mpr ⟨by rwa [word k (four ▸ small)], joint.cell_of_word (by omega)⟩
        · refine .inr (.inr (.inl ⟨rfl, fun k small => ⟨?_, trivial⟩⟩))
          refine (ldsOwner_free (by rwa [word k (four ▸ small)])).trans ?_
          exact writer_owner (facts.owner g (c.1 g) interval (facts.unowned (toLds entry stored) here))
            (toLds entry stored) ⟨Nat.le_add_right _ _, Nat.add_lt_add_left small _⟩

/-- Every wave is present and reaches the start of the run in at most `limit` steps, with operations that
store nothing. This holds under every plan of the family. -/
structure EnteredWith (P : Plan Group waves) (C : Cells Group waves) (program : Program) (access : Access)
    (start : Machine Group waves) (launch : Launch Group waves) (pc : Nat) (known : List (SReg × Word))
    (limit : Nat) : Prop where
  wave : ∀ g i, start.wave g i = { regs := (start.wave g i).regs, pc := (start.wave g i).pc }
  reaches : ∀ g i, ∃ count ≤ limit, ∃ ops y, (∀ entry ∈ ops, (∀ space, entry.2.placed space = []) ∧
      ∀ read ∈ entry.2.reads, read.1 ≠ .lds) ∧
    StepsBy (P.NextSettled C program access g i) count
      { regs := (start.wave g i).regs, pc := (start.wave g i).pc } ops y ∧
    ({ regs := .launch known, pc := pc } : SymPoint).Describes (planEnv P launch g i) y

/-- The points that the waves of a history pass, after operations that store nothing. -/
structure Traced (joint : Shares) (program : Program) (access : Access) (start : Machine Group waves)
    (c : History launch G events) (final : Nat) (count : Group → Fin waves → Nat)
    (silent : Group → Fin waves → List (Nat × Pending)) (point : Group → Fin waves → Nat → Point)
    (y : Group → Fin waves → Point) : Prop where
  none : ∀ g i, ∀ entry ∈ silent g i, (∀ space, entry.2.placed space = []) ∧
    ∀ read ∈ entry.2.reads, read.1 ≠ .lds
  points : ∀ g i, Points ((historyPlan launch G events joint c.1).NextSettled
      (historyCells launch G events joint c.1) program access g i) (count g i)
    { regs := (start.wave g i).regs, pc := (start.wave g i).pc }
    (silent g i ++ operations (historyEnv launch g i (c.1 g)) G events) (y g i) (point g i)
  done : ∀ g i, (y g i).finished = true
  interval : ∀ g i, (y g i).interval = final

section Traced

variable {start : Machine Group waves} {c : History launch G events} {final : Nat} {count : Group → Fin waves → Nat}
  {silent : Group → Fin waves → List (Nat × Pending)} {point : Group → Fin waves → Nat → Point}
  {y : Group → Fin waves → Point}

theorem Traced.issued (traced : Traced joint program access start c final count silent point y) {g : Group}
    {i : Fin waves} {entry : Nat × Pending}
    (member : entry ∈ operations (historyEnv launch g i (c.1 g)) G events) :
    entry.2 ∈ (point g i (count g i)).issued := by
  rw [(traced.points g i).last, (traced.points g i).issued, List.append_nil, List.mem_reverse]
  exact List.mem_map_of_mem (List.mem_append_right _ member)

theorem Traced.valid (traced : Traced joint program access start c final count silent point y)
    (facts : MixedFacts joint launch access G events) (wf : G.Wf) (time : timely G bounds events = true)
    (wave : ∀ g i, start.wave g i = { regs := (start.wave g i).regs, pc := (start.wave g i).pc })
    (global : start.global = launch.global) (lds : start.lds = launch.lds)
    (stale : ∀ cache g byte value, ¬start.stale cache g byte value) :
    (historyPlan launch G events joint c.1).ValidWith (historyCells launch G events joint c.1) program access start
      ⟨point, count, fun _ => final⟩ := by
  have issued {g i entry} := traced.issued (g := g) (i := i) (entry := entry)
  obtain ⟨none, points, done, interval⟩ := traced
  exact {
  waves_start := fun g i => by
    dsimp only; rw [(points g i).first]
    exact (wave g i).trans (by simp [Point.launch])
  points_start := fun g i => by dsimp only; rw [(points g i).first]
  global_start := global.symm
  lds_start := fun g => (c.2 g).start.trans (congrFun lds.symm g)
  next := fun g i k less => ((points g i).next k less).1
  finished := fun g i => by dsimp only; rw [(points g i).last]; exact done g i
  barriers := fun g i => by dsimp only; rw [(points g i).last]; exact (interval g i).le
  stale_start := stale
  reads_apart := fun _ _ _ _ _ _ => .inl ⟨rfl, rfl, rfl⟩
  stores_apart := fun _ _ _ _ _ _ => rfl
  cells_apart := fun _ shared => absurd rfl shared
  cells_covered := fun _ shared => absurd rfl shared
  sums := fun _ _ _ sum => nomatch sum
  global_covered := fun byte _ => by
    by_cases free : ∀ w, ∀ entry ∈ historyGlobal launch G events c.1 w, ¬At entry byte
    · exact .inl (landed_frame _ free)
    · simp only [not_forall, not_not] at free
      obtain ⟨⟨g, i⟩, entry, member, covers⟩ := free
      obtain ⟨op, listed, stored⟩ := List.mem_flatMap.mp member
      exact .inr ⟨g, i, op.2, issued listed, storesAt_of_entry ⟨entry, stored, covers⟩⟩
  lds_covered := fun g t _ byte => by
    by_cases free : ∀ i, ∀ entry ∈ historyStores launch G events g (c.1 g) t i, ¬At entry byte
    · exact .inl (((c.2 g).settles t).free byte free)
    · simp only [not_forall, not_not] at free
      obtain ⟨i, entry, member, covers⟩ := free
      obtain ⟨op, listed, stored⟩ := List.mem_flatMap.mp member
      split at stored
      · obtain ⟨k, le, here, leaves, recent⟩ := (points g i).passes rfl
          (List.mem_append_right _ listed) ‹_›
        exact .inr ⟨i, k, le, here, leaves, op.2, recent, storesAt_of_entry ⟨entry, stored, covers⟩⟩
      · cases stored
  mixed_lands := fun g i n less changed op carried => by
    rw [((points g i).next n less).2 changed] at carried; cases carried
  mixed_once := fun g i n less op recent byte _ stores old member covers => by
    obtain ⟨before, after, split, earlier⟩ := (points g i).order (fun k less => ((points g i).next k less).2) n less op recent
    rcases earlier old member with ⟨early, _⟩ | listed
    · cases early
    have once : StoresOnce (silent g i ++
        operations (historyEnv launch g i (c.1 g)) G events) := by
      refine List.pairwise_append.mpr ⟨?_, facts.once g i (c.1 g), fun a first b _ _ byte _ store => ?_⟩
      · refine List.pairwise_of_forall_mem_list fun a first b _ _ byte _ store => ?_
        obtain ⟨entry, stored, _⟩ := store
        rw [(none g i a first).1] at stored; cases stored
      · obtain ⟨entry, stored, _⟩ := store
        rw [(none g i a first).1] at stored; cases stored
    rw [split] at once
    exact (List.pairwise_append.mp once).2.2 _ listed _ List.mem_cons_self rfl byte stores covers
  joint_apart := fun g t byte some => by
    obtain ⟨address, some⟩ := Option.ne_none_iff_exists'.mp some
    exact ldsOwner_joint (joint_iff.mp some).1
  joint_within := fun g t byte cell some => by
    obtain ⟨here, rfl⟩ := joint_iff.mp some
    obtain ⟨low, high, -⟩ := joint.cell_bounds byte (facts.positive _ _ here)
    refine ⟨.inr ⟨_, rfl⟩, low, high, fun k small => ?_⟩
    obtain ⟨same, word⟩ := joint.cell_inside byte small
    refine joint_iff.mpr ⟨?_, same⟩
    rw [word]
    have := facts.whole _ _ here (k / 4) (by simp only [Shares.cell] at small; omega)
    rwa [Nat.mul_div_cancel _ (by decide : 0 < 4)] at this
  joint_same := by
    rintro g t byte cell v w some first second
    obtain ⟨-, rfl⟩ := joint_iff.mp some
    refine Number.same_words fun k small => ?_
    have small : 4 * k < (joint.cell t byte).width := Nat.mul_lt_mul_of_pos_left small (by decide)
    obtain ⟨here, i, a, first, atA, valueA⟩ := first k small
    obtain ⟨-, j, b, second, atB, valueB⟩ := second k small
    have same := facts.same c g t _ here i a first atA j b second atB
    rwa [valueA, valueB] at same
  joint_unread := fun g i n le op member byte reads => by
    by_contra some
    obtain ⟨address, some⟩ := Option.ne_none_iff_exists'.mp some
    obtain ⟨here, rfl⟩ := joint_iff.mp some
    obtain ⟨j, entry, stored, there⟩ := facts.covered g (c.1 g) _ _ here
    obtain ⟨four, -⟩ := facts.words g _ _ j entry stored
    have listed := ((points g i).recorded (fun k less => ((points g i).next k less).2) n le op member).resolve_left
      (by rintro ⟨early, -⟩; cases early)
    rcases List.mem_append.mp listed with silently | listed
    · obtain ⟨entry, read, lds, -⟩ := reads
      exact (none g i _ silently).2 entry read lds
    obtain ⟨interval, op, inEvents, same⟩ := (mem_operations time).mp listed
    have ok := facts.safe c g i _ inEvents
    obtain ⟨sameInterval, rfl⟩ := Prod.mk.inj same
    rw [show (historyEnv launch g i (c.1 g)).start = 0 from rfl, Nat.zero_add] at sameInterval
    obtain ⟨⟨space, address⟩, read, lds, low, high⟩ := reads
    dsimp only at lds low high
    subst lds
    refine ok.2 _ read j entry (sameInterval ▸ stored) (byte - address) (by omega) ?_
    rw [Nat.add_sub_cancel' low]
    exact ⟨by omega, by omega⟩
  joint_lands := fun g i n less changed op carried => by
    rw [((points g i).next n less).2 changed] at carried; cases carried
  joint_covered := fun g t _ byte some => by
    obtain ⟨address, some⟩ := Option.ne_none_iff_exists'.mp some
    obtain ⟨here, rfl⟩ := joint_iff.mp some
    obtain ⟨i, entry, member, there⟩ := facts.covered g (c.1 g) _ _ here
    obtain ⟨four, -⟩ := facts.words g _ _ i entry member
    obtain ⟨op, listed, stored⟩ := List.mem_flatMap.mp member
    split at stored
    · obtain ⟨k, le, now, leaves, recent⟩ := (points g i).passes rfl
        (List.mem_append_right _ listed) ‹_›
      exact ⟨i, k, le, now, leaves, op.2, recent,
        storesAt_of_entry ⟨entry, stored, show entry.address ≤ byte by omega, show byte < _ + entry.size by omega⟩⟩
    · cases stored }

theorem Traced.adapts (traced : Traced joint program access start c final count silent point y)
    (facts : MixedFacts joint launch access G events) (wf : G.Wf) (time : timely G bounds events = true) :
    ∀ g i n, n < count g i → ∀ op order, (point g i (n + 1)).recent = op :: (point g i n).recent →
      (∃ byte, (historyCells launch G events joint c.1).mixed g (point g i n).interval byte ∧ op.StoresAt .lds byte) →
      order.Perm (op.puts (historyPlan launch G events joint c.1).globalEnd .lds) →
      ∃ c' : History launch G events,
        (∀ h s, h ≠ g ∨ s ≤ (point g i n).interval → c'.1 h s = c.1 h s) ∧
        c'.1 g ((point g i n).interval + 1) = (c.1 g ((point g i n).interval + 1)).put op.size order := by
  obtain ⟨none, points, -, -⟩ := traced
  intro g i n less op order recent mixed perm
  classical
  obtain ⟨byte, -, stores⟩ := mixed
  obtain ⟨before, after, split, -⟩ := (points g i).order (fun k less => ((points g i).next k less).2) n less op recent
  generalize (point g i n).interval = t at split ⊢
  have listed : (t, op) ∈ operations (historyEnv launch g i (c.1 g)) G events := by
    have : (t, op) ∈ silent g i ++ operations (historyEnv launch g i (c.1 g)) G events := by
      rw [split]; exact List.mem_append_right _ List.mem_cons_self
    refine (List.mem_append.mp this).resolve_left fun silently => ?_
    obtain ⟨entry, stored, _⟩ := stores
    rw [(none g i _ silently).1] at stored; cases stored
  have perm : order.Perm (op.stores .lds) := by
    obtain ⟨event, -, eq⟩ := List.mem_filterMap.mp listed
    cases event with
    | access | update | readback =>
      cases Option.some.inj eq
      rwa [SymOp.puts_eq] at perm
    | _ => cases eq
  have settled := ((c.2 g).settles t).put (facts.words g _ _) (fun entry stored =>
    List.mem_flatMap.mpr ⟨_, listed, by rw [ite_eq_left rfl]; exact stored⟩) perm
  obtain ⟨c', before, now⟩ := c.replace wf time (facts.words g) settled
  exact ⟨c', before, now⟩

end Traced

theorem MixedFacts.joins (facts : MixedFacts joint launch access G events)
    (wf : G.Wf) (time : timely G bounds events = true) (c : History launch G events) (g : Group) (t : Nat)
    (value : Nat → Word) (inside : ∃ byte, (historyCells launch G events joint c.1).joint g t byte ≠ none)
    (listed : ∀ byte cell, (historyCells launch G events joint c.1).joint g t byte = some cell →
      (historyCells launch G events joint c.1).joined g t (cell.word byte) (value (cell.word byte))) :
    ∃ c' : History launch G events, (∀ h s, h ≠ g ∨ s ≤ t → c'.1 h s = c.1 h s) ∧
      (∀ byte, (historyCells launch G events joint c.1).joint g t byte = none → c'.1 g (t + 1) byte = c.1 g (t + 1) byte) ∧
      ∀ byte cell, (historyCells launch G events joint c.1).joint g t byte = some cell →
        c'.1 g (t + 1) byte = wordByte (value (cell.word byte)) (byte - cell.word byte) := by
  classical
  obtain ⟨byte, some⟩ := inside
  obtain ⟨address, some⟩ := Option.ne_none_iff_exists'.mp some
  obtain ⟨here, -⟩ := joint_iff.mp some
  let after : Memory := fun byte => if joint t (byte / 4 * 4) then
    wordByte (value (byte / 4 * 4)) (byte % 4) else c.1 g (t + 1) byte
  have settled : Settles (historyStores launch G events g (c.1 g) t) (c.1 g t) after := by
    refine ⟨fun byte free => ?_, fun i entry member => ?_⟩
    · refine (ite_eq_right fun here => ?_).trans (((c.2 g).settles t).free byte free)
      obtain ⟨i, entry, member, there⟩ := facts.covered g (c.1 g) _ _ here
      obtain ⟨four, -⟩ := facts.words g _ _ i entry member
      exact free i entry member ⟨by omega, by omega⟩
    · obtain ⟨four, aligned⟩ := facts.words g _ _ i entry member
      have inside := facts.listed g (c.1 g) t _ here i entry member
      have listed := listed entry.address _
        (joint_iff.mpr ⟨by rwa [show entry.address / 4 * 4 = entry.address by omega], rfl⟩)
      rw [joint.cell_word _ (facts.positive _ _ here), show entry.address / 4 * 4 = entry.address by omega] at listed
      obtain ⟨-, j, last, member', there, same⟩ := listed
      refine ⟨j, last, member', there, fun k small => ?_⟩
      dsimp only [after]
      rw [show (entry.address + k) / 4 * 4 = entry.address by omega, ite_eq_left inside, same,
        show (entry.address + k) % 4 = k by omega]
  obtain ⟨c', before, now⟩ := c.replace wf time (facts.words g) settled
  refine ⟨c', before, fun byte none => (congrFun now byte).trans (ite_eq_right fun here => ?_),
    fun byte cell some => (congrFun now byte).trans ?_⟩
  · exact Option.some_ne_none _ ((joint_iff.mpr ⟨here, rfl⟩).symm.trans none)
  · obtain ⟨here, rfl⟩ := joint_iff.mp some
    refine (ite_eq_left here).trans ?_
    rw [joint.cell_word _ (facts.positive _ _ here),
      show byte - byte / 4 * 4 = byte % 4 by omega]

theorem historyCells_joint (lds lds' : Group → Nat → Memory) :
    (historyCells launch G events joint lds').joint = (historyCells launch G events joint lds).joint := rfl

/-- The run of one wave under a history. -/
theorem MixedFacts.traces {start : Machine Group waves} {code : Code} (of : code.Of program)
    {known : List (SReg × Word)} {pc steps limit : Nat} {decisions : List Bool}
    (ran : run code [] steps decisions { regs := .launch known, pc := pc } = .ok (last, events))
    (finished : last.finished = true) (wf : last.regs.graph.Wf)
    (time : timely last.regs.graph bounds events = true)
    (facts : MixedFacts joint launch access last.regs.graph events) (c : History launch last.regs.graph events)
    (enter : EnteredWith (historyPlan launch last.regs.graph events joint c.1)
      (historyCells launch last.regs.graph events joint c.1) program access start launch pc known limit)
    (g : Group) (i : Fin waves) :
    ∃ count ≤ limit + steps, ∃ silent y,
      ∃ point : Nat → Point, (∀ entry ∈ silent, (∀ space, entry.2.placed space = []) ∧
        ∀ read ∈ entry.2.reads, read.1 ≠ .lds) ∧
      Points ((historyPlan launch last.regs.graph events joint c.1).NextSettled
        (historyCells launch last.regs.graph events joint c.1) program access g i) count
        { regs := (start.wave g i).regs, pc := (start.wave g i).pc }
        (silent ++ operations (historyEnv launch g i (c.1 g)) last.regs.graph events) y point ∧
      y.finished = true ∧ y.interval = last.interval := by
  obtain ⟨count, few, silent, x, none, first, here⟩ := enter.reaches g i
  obtain ⟨count', few', y, second, final⟩ := run_sound_with (C := historyCells launch last.regs.graph events joint c.1) of ⟨rfl, rfl, rfl⟩ steps here rfl ran
    (facts.holds wf time c g i)
  have same : operations (planEnv (historyPlan launch last.regs.graph events joint c.1) launch g i) last.regs.graph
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

/-- One symbolic run to the program end gives a family of plans, one for each history of LDS. -/
theorem mixed_choices {start : Machine Group waves} {code : Code} (of : code.Of program)
    {known : List (SReg × Word)} {pc steps limit : Nat} {decisions : List Bool}
    (ran : run code [] steps decisions { regs := .launch known, pc := pc } = .ok (last, events))
    (finished : last.finished = true) (wf : last.regs.graph.Wf)
    (time : timely last.regs.graph bounds events = true)
    (facts : MixedFacts joint launch access last.regs.graph events)
    (global : start.global = launch.global) (lds : start.lds = launch.lds)
    (stale : ∀ cache g byte value, ¬start.stale cache g byte value)
    (enter : ∀ c : History launch last.regs.graph events,
      EnteredWith (historyPlan launch last.regs.graph events joint c.1) (historyCells launch last.regs.graph events joint c.1)
        program access start launch pc known limit) :
    ∃ path : History launch last.regs.graph events → Plan.Path Group waves,
      (∀ c g i, (path c).length g i ≤ limit + steps) ∧
      Plan.Choices (fun c => historyPlan launch last.regs.graph events joint c.1)
        (fun c => historyCells launch last.regs.graph events joint c.1) path program access start := by
  have all := fun (c : History launch last.regs.graph events) g i =>
    facts.traces of ran finished wf time c (enter c) g i
  choose count few silent y point none points done interval using all
  have traced (c) : Traced joint program access start c last.interval (count c) (silent c) (point c) (y c) :=
    ⟨none c, points c, done c, interval c⟩
  exact ⟨fun c => ⟨point c, count c, fun _ => last.interval⟩, few, {
    valid := fun c => (traced c).valid facts wf time (enter c).wave global lds stale
    adapts := fun c => (traced c).adapts facts wf time
    joint_same := fun c c' => historyCells_joint c.1 c'.1
    joins := fun c g t value _ => facts.joins wf time c g t value }⟩

end Family

end AMDGPU.Symbolic
