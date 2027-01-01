import AMDGPU.Reconstruct.TwinRunsSpec
import AMDGPU.Reconstruct.Outcome
import AMDGPU.Symbolic.MetaTheory.StoredRuns

/-! The plan of flows in which waves store the same data to the same LDS addresses. -/

namespace AMDGPU.Timeline

open Symbolic

variable {Group : Type} {waves : Nat}

/-! ### LDS of the flows -/

theorem ldsUpTo_stable (flows : Fin waves → Flow) (first : Memory) (n : Nat) :
    ∀ k ≤ n, ldsUpTo flows first n k = flowLds flows first k := by
  induction n with
  | zero => intro k le; rw [Nat.le_zero.mp le]; rfl
  | succ n ih =>
    intro k le
    by_cases last : k = n + 1
    · subst last; rfl
    · rw [← ih k (by omega)]
      exact ite_eq_left (by omega)

theorem flowLds_succ {flows : Fin waves → Flow} (causal : ∀ i, (flows i).Causal) (first : Memory) (n : Nat) :
    flowLds flows first (n + 1) = landed (flowStores flows first n) (flowLds flows first n) := by
  have step : flowLds flows first (n + 1) = landed (fun i => ldsStoresIn (flows i (ldsUpTo flows first n)) n)
      (ldsUpTo flows first n n) := ite_eq_right (by omega)
  have stores : (fun i => ldsStoresIn (flows i (ldsUpTo flows first n)) n) = flowStores flows first n :=
    funext fun i => causal i _ _ n (ldsUpTo_stable flows first n)
  rw [step, stores]
  rfl

/-! ### The stores of one interval -/

/-- Stores that cover one byte are to one word and leave the same there. -/
def Alike (stores : Fin waves → List Stored) : Prop := ∀ i j, ∀ a ∈ stores i, ∀ b ∈ stores j, ∀ byte,
  At a byte → At b byte → a.address = b.address ∧ a.size = b.size ∧ ∀ k < a.size, wordByte a.value k = wordByte b.value k

section

variable {stores : Fin waves → List Stored}

theorem Alike.byte (alike : Alike stores) {i j : Fin waves} {a b : Stored} (inA : a ∈ stores i) (inB : b ∈ stores j)
    {byte : Nat} (atA : At a byte) (atB : At b byte) : byteOf a byte = byteOf b byte := by
  obtain ⟨address, -, same⟩ := alike i j a inA b inB byte atA atB
  obtain ⟨low, high⟩ := atA
  unfold byteOf
  rw [← address]
  exact same _ (by omega)

theorem Alike.landed (alike : Alike stores) (memory : Memory) {i : Fin waves} {entry : Stored}
    (member : entry ∈ stores i) {byte : Nat} (covers : At entry byte) :
    landed stores memory byte = byteOf entry byte := by
  have h : ∃ value, ∃ i, ∃ entry ∈ stores i, At entry byte ∧ byteOf entry byte = value :=
    ⟨_, i, entry, member, covers, rfl⟩
  unfold Symbolic.landed
  rw [dite_eq_left h]
  obtain ⟨j, other, member', covers', eq⟩ := h.choose_spec
  rw [← eq]
  exact alike.byte member' member covers' covers

theorem Alike.shared (alike : Alike stores) {i : Fin waves} {entry : Stored} (member : entry ∈ stores i)
    {byte : Nat} (covers : At entry byte) (shared : Shared stores byte) {other : Nat} (inside : At entry other) :
    Shared stores other := by
  obtain ⟨j, k, different, ⟨a, inA, atA⟩, ⟨b, inB, atB⟩⟩ := shared
  obtain ⟨addressA, sizeA, -⟩ := alike i j entry member a inA byte covers atA
  obtain ⟨addressB, sizeB, -⟩ := alike i k entry member b inB byte covers atB
  obtain ⟨low, high⟩ := inside
  exact ⟨j, k, different, ⟨a, inA, ⟨by omega, by omega⟩⟩, ⟨b, inB, ⟨by omega, by omega⟩⟩⟩

/-- The only wave that stores to a byte. -/
theorem writer_alone {i : Fin waves} {entry : Stored} (member : entry ∈ stores i) {byte : Nat}
    (covers : At entry byte) (alone : ¬Shared stores byte) : Symbolic.writer stores byte = some i := by
  have h : ∃ i, ∃ entry ∈ stores i, At entry byte := ⟨i, entry, member, covers⟩
  unfold Symbolic.writer
  rw [dite_eq_left h]
  by_contra other
  exact alone ⟨h.choose, i, fun same => other (congrArg some same), h.choose_spec, entry, member, covers⟩

end

theorem mem_ldsStoresIn {ops : List (Nat × Pending)} {interval : Nat} {entry : Stored} :
    entry ∈ ldsStoresIn ops interval ↔ ∃ op, (interval, op) ∈ ops ∧ entry ∈ entriesOf op .lds := by
  simp only [ldsStoresIn, List.mem_flatMap]
  constructor
  · rintro ⟨⟨t, op⟩, listed, stored⟩
    split at stored
    · rename_i same
      cases same
      exact ⟨op, listed, stored⟩
    · cases stored
  · rintro ⟨op, listed, stored⟩
    exact ⟨_, listed, by rw [ite_eq_left rfl]; exact stored⟩

theorem storesAt_entry {op : Pending} {space : Space} {entry : Stored} (stored : entry ∈ entriesOf op space)
    {byte : Nat} (covers : At entry byte) : op.StoresAt space byte :=
  storesAt_of_entry ⟨entry, stored, covers⟩

/-- An operation in the list that meets another one of its interval is that one. -/
theorem Twinned.same {limit : Nat} {ops : Fin waves → List (Nat × Pending)} (twinned : Twinned limit ops)
    {i j : Fin waves} {interval : Nat} {a b : Pending} (inA : (interval, a) ∈ ops i) (inB : (interval, b) ∈ ops j)
    (meet : Meet a b) : a = b := by
  by_cases wave : i = j
  · subst wave
    by_contra different
    have : Std.Symm fun a b : Nat × Pending => a.1 = b.1 → ¬Meet a.2 b.2 := ⟨fun a b free same meet => free same.symm (by
      obtain ⟨byte, meet⟩ := meet
      exact ⟨byte, by tauto⟩)⟩
    exact (twinned.alone i).forall inA inB (fun same => different (congrArg Prod.snd same)) rfl meet
  · exact (twinned.cross i j wave _ inA _ inB rfl meet).1

theorem Twinned.alike {limit : Nat} {ops : Fin waves → List (Nat × Pending)} (twinned : Twinned limit ops)
    (interval : Nat) : Alike fun i => ldsStoresIn (ops i) interval := by
  intro i j a inA b inB byte atA atB
  obtain ⟨op, listed, storedA⟩ := mem_ldsStoresIn.mp inA
  obtain ⟨op', listed', storedB⟩ := mem_ldsStoresIn.mp inB
  obtain rfl := twinned.same listed listed' ⟨byte, .inl ⟨storesAt_entry storedA atA, storesAt_entry storedB atB⟩⟩
  have tidy := twinned.tidy i _ listed
  obtain ⟨entryA, memberA, rfl⟩ := List.mem_map.mp storedA
  obtain ⟨entryB, memberB, rfl⟩ := List.mem_map.mp storedB
  obtain ⟨alignedA, -⟩ := tidy.stores entryA memberA
  obtain ⟨alignedB, -⟩ := tidy.stores entryB memberB
  obtain ⟨lowA, highA⟩ := atA
  obtain ⟨lowB, highB⟩ := atB
  dsimp only at *
  have address : entryA.1 = entryB.1 := by
    obtain ⟨x, hx⟩ := Nat.dvd_of_mod_eq_zero alignedA
    obtain ⟨y, hy⟩ := Nat.dvd_of_mod_eq_zero alignedB
    have : x = y := by
      by_contra other
      rcases Nat.lt_or_gt_of_ne other with less | less
      · have := Nat.mul_le_mul_left op.size less
        rw [Nat.mul_succ] at this
        omega
      · have := Nat.mul_le_mul_left op.size less
        rw [Nat.mul_succ] at this
        omega
    rw [hx, hy, this]
  refine ⟨address, rfl, fun k small => ?_⟩
  have same := tidy.single _ storedA _ storedB (entryA.1 + k) ⟨by dsimp only; omega, by dsimp only; omega⟩
    ⟨by dsimp only; omega, by dsimp only; omega⟩
  simpa only [byteOf, address, Nat.add_sub_cancel_left] using same

theorem word_ext {a b : Word} (same : ∀ k < 4, wordByte a k = wordByte b k) : a = b := by
  refine BitVec.eq_of_getLsbD_eq fun n small => ?_
  have byte := congrArg (·.getLsbD (n % 8)) (same (n / 8) (by omega))
  simpa only [wordByte, BitVec.getLsbD_extractLsb', show n % 8 < 8 by omega, decide_true, Bool.true_and,
    Nat.div_add_mod] using byte

/-! ### The plan -/

section Plan

variable {flows : Group → Fin waves → Flow} {global : Memory} {first : Group → Memory} {limit : Nat}

theorem stored_size {g : Group} (twinned : Twinned limit fun i => flows g i (flowLds (flows g) (first g)))
    {interval : Nat} {i : Fin waves} {entry : Stored} (member : entry ∈ flowStores (flows g) (first g) interval i) :
    entry.size = 4 ∨ entry.size = 2 := by
  obtain ⟨op, listed, stored⟩ := mem_ldsStoresIn.mp member
  obtain ⟨pair, inside, rfl⟩ := List.mem_map.mp stored
  exact (twinned.stores i _ listed (List.ne_nil_of_mem inside)).2

theorem joint_shared {g : Group} {interval byte address : Nat}
    (joint : (flowCells flows first).joint g interval byte = some address) :
    Shared (flowStores (flows g) (first g) interval) byte ∧
      ∃ i, ∃ entry ∈ flowStores (flows g) (first g) interval i, At entry byte ∧ entry.address = address := by
  unfold flowCells at joint
  dsimp only at joint
  split at joint
  · rename_i h
    obtain ⟨shared, ⟨i, member⟩, covers⟩ := h.choose_spec
    exact ⟨shared, i, _, member, covers, Option.some.inj joint⟩
  · cases joint

theorem joint_at {g : Group} {interval : Nat} (alike : Alike (flowStores (flows g) (first g) interval)) {i : Fin waves}
    {entry : Stored} (member : entry ∈ flowStores (flows g) (first g) interval i) {byte : Nat} (covers : At entry byte)
    (shared : Shared (flowStores (flows g) (first g) interval) byte) :
    (flowCells flows first).joint g interval byte = some entry.address := by
  have h : ∃ entry, Shared (flowStores (flows g) (first g) interval) byte ∧
      (∃ i, entry ∈ flowStores (flows g) (first g) interval i) ∧ At entry byte := ⟨entry, shared, ⟨i, member⟩, covers⟩
  obtain ⟨-, ⟨j, member'⟩, covers'⟩ := h.choose_spec
  exact (dite_eq_left h).trans (congrArg some (alike j i _ member' entry member byte covers' covers).1)

theorem joint_size {g : Group} {interval : Nat} (alike : Alike (flowStores (flows g) (first g) interval)) {i : Fin waves}
    {entry : Stored} (member : entry ∈ flowStores (flows g) (first g) interval i)
    (some : ∀ i, ∀ entry ∈ flowStores (flows g) (first g) interval i, 0 < entry.size) :
    (flowCells flows first).jointSize g interval entry.address = entry.size := by
  have h : ∃ other, (∃ i, other ∈ flowStores (flows g) (first g) interval i) ∧ other.address = entry.address :=
    ⟨entry, ⟨i, member⟩, rfl⟩
  obtain ⟨⟨j, member'⟩, same⟩ := h.choose_spec
  refine (dite_eq_left h).trans ?_
  have large := some j _ member'
  have large' := some i _ member
  exact (alike j i _ member' entry member entry.address ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).2.1

theorem owner_shared {g : Group} {interval byte : Nat} (shared : Shared (flowStores (flows g) (first g) interval) byte) :
    (flowPlan flows global first).ldsOwner g interval byte = none := by
  classical exact ite_eq_left shared

theorem owner_alone {g : Group} {interval byte : Nat} (alone : ¬Shared (flowStores (flows g) (first g) interval) byte) :
    (flowPlan flows global first).ldsOwner g interval byte = Symbolic.writer (flowStores (flows g) (first g) interval) byte := by
  classical exact ite_eq_right alone

/-- What holds of a store to a word of LDS in the plan. -/
theorem store_valid {g : Group} (causal : ∀ i, (flows g i).Causal)
    (twinned : Twinned limit fun i => flows g i (flowLds (flows g) (first g))) {i : Fin waves} {interval : Nat}
    {op : Pending} (listed : (interval, op) ∈ flows g i (flowLds (flows g) (first g))) {entry : Nat × Word}
    (member : entry ∈ op.stores .lds) :
    (∀ k < op.size, (flowPlan flows global first).Owned g i interval .lds (entry.1 + k) ∧
      (flowPlan flows global first).target g interval .lds (entry.1 + k) = wordByte entry.2 k) ∨
      (flowCells flows first).Joins g interval op.size entry := by
  have alike : Alike (flowStores (flows g) (first g) interval) := twinned.alike interval
  have stored : (⟨entry.1, op.size, entry.2⟩ : Stored) ∈ flowStores (flows g) (first g) interval i :=
    mem_ldsStoresIn.mpr ⟨op, listed, List.mem_map_of_mem member⟩
  have large : ∀ i, ∀ entry ∈ flowStores (flows g) (first g) interval i, 0 < entry.size := fun i entry member => by
    have := stored_size twinned member
    omega
  have covers {k : Nat} (small : k < op.size) : At ⟨entry.1, op.size, entry.2⟩ (entry.1 + k) :=
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left small _⟩
  have positive : 0 < op.size := large i _ stored
  have start : At ⟨entry.1, op.size, entry.2⟩ entry.1 := ⟨Nat.le_refl _, Nat.lt_add_of_pos_right positive⟩
  by_cases shared : Shared (flowStores (flows g) (first g) interval) entry.1
  · right
    have size := joint_size alike stored large
    refine ⟨size.symm, fun k small => ?_, shared, i, _, stored, rfl, rfl⟩
    have small : k < op.size := lt_of_lt_of_eq small size
    exact joint_at alike stored (covers small) (alike.shared stored start shared (covers small))
  · left
    intro k small
    have alone : ¬Shared (flowStores (flows g) (first g) interval) (entry.1 + k) := fun other =>
      shared (alike.shared stored (covers small) other start)
    refine ⟨(owner_alone alone).trans (writer_alone stored (covers small) alone), ?_⟩
    change flowLds (flows g) (first g) (interval + 1) (entry.1 + k) = _
    rw [flowLds_succ causal, alike.landed _ stored (covers small), byteOf, Nat.add_sub_cancel_left]

theorem unread {g : Group} (twinned : Twinned limit fun i => flows g i (flowLds (flows g) (first g))) {i : Fin waves}
    {interval : Nat} {op : Pending} (listed : (interval, op) ∈ flows g i (flowLds (flows g) (first g))) {byte : Nat}
    (reads : op.ReadsAt .lds byte) (j : Fin waves) :
    ∀ entry ∈ flowStores (flows g) (first g) interval j, ¬At entry byte := by
  intro entry stored covers
  obtain ⟨other, listed', inside⟩ := mem_ldsStoresIn.mp stored
  obtain rfl := twinned.same listed listed' ⟨byte, .inr (.inr ⟨reads, storesAt_entry inside covers⟩)⟩
  obtain ⟨pair, member, -⟩ := List.mem_map.mp inside
  obtain ⟨read, inReads, -⟩ := reads
  rw [(twinned.stores i _ listed (List.ne_nil_of_mem member)).1] at inReads
  cases inReads

theorem flow_valid_expected : FlowValidExpected := by
  intro Group waves flows global first access g i interval limit op causal twinned oneGlobal listed allowed late unwritten
  have toGlobal : ∀ entry ∈ op.stores .global, ∀ k < op.size,
      (flowPlan flows global first).Owned g i interval .global (entry.1 + k) ∧
      (flowPlan flows global first).target g interval .global (entry.1 + k) = wordByte entry.2 k := by
    intro entry stored k small
    have covers : At ⟨entry.1, op.size, entry.2⟩ (entry.1 + k) :=
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left small _⟩
    have inside : (⟨entry.1, op.size, entry.2⟩ : Stored) ∈ flowGlobal flows first (g, i) :=
      List.mem_flatMap.mpr ⟨_, listed, List.mem_map_of_mem stored⟩
    refine ⟨writer_written oneGlobal inside covers, (landed_written oneGlobal _ inside covers).trans ?_⟩
    rw [byteOf, Nat.add_sub_cancel_left]
  by_cases none : op.stores .lds = []
  · left
    refine ⟨allowed, ?_, ?_, late⟩
    · rintro ⟨space, address⟩ read k small
      cases space with
      | global =>
        have free : ∀ w, ∀ entry ∈ flowGlobal flows first w, ¬At entry (address + k) :=
          fun w entry used => unwritten _ read rfl w entry used k small
        exact ⟨writer_free free, landed_frame _ free⟩
      | lds =>
        have free := unread twinned listed (byte := address + k)
          ⟨_, read, rfl, Nat.le_add_right _ _, Nat.add_lt_add_left small _⟩
        have alone : ¬Shared (flowStores (flows g) (first g) interval) (address + k) :=
          fun ⟨j, _, _, ⟨entry, stored, covers⟩, _⟩ => free j entry stored covers
        refine ⟨(owner_alone alone).trans (writer_free free), ?_⟩
        change flowLds (flows g) (first g) (interval + 1) (address + k) = _
        rw [flowLds_succ causal]
        exact landed_frame _ free
    · intro space entry stored
      cases space with
      | global => exact toGlobal entry stored
      | lds => rw [none] at stored; cases stored
  · right
    refine ⟨allowed, (twinned.stores i _ listed none).1, fun space entry stored => ?_, late⟩
    cases space with
    | global => exact .inl (toGlobal entry stored)
    | lds => exact (store_valid causal twinned listed stored).imp_right fun joins => .inr (.inr ⟨rfl, joins⟩)

end Plan

theorem twins_expected : TwinsExpected := by
  intro Group _ _ waves target program length access start flows barriers limit post P C outside spaced stale causal
    twinned oneGlobal run holds
  have alike (g : Group) (interval : Nat) : Alike (flowStores (flows g) (start.lds g) interval) :=
    (twinned g).alike interval
  have all : ∀ g i, ∃ (count : Nat) (y : Point) (point : Nat → Point),
      Points (P.NextSettled C program access g i) count
        { regs := (start.wave g i).regs, pc := (start.wave g i).pc } (flows g i (P.ldsAt g)) y point ∧
      y.finished = true ∧ y.interval ≤ barriers g := by
    intro g i
    obtain ⟨-, p, last, env, env', describes, reaches, finished, within⟩ := run g i
    obtain ⟨count, y, steps, final⟩ := reaches _ describes
    obtain ⟨point, points⟩ := steps.points
    exact ⟨count, y, point, points, final.finished.trans finished, final.interval.trans_le within⟩
  choose count y point points finished within using all
  have settled (g i) : ∀ k < count g i, (point g i (k + 1)).interval ≠ (point g i k).interval →
      (point g i k).carried = [] := fun k less => ((points g i).next k less).2
  have ended (g i) : (point g i (count g i)).issued = ((flows g i (P.ldsAt g)).map Prod.snd).reverse := by
    rw [(points g i).last, (points g i).issued, List.append_nil]
  -- a byte that is stored in an interval is stored before its wave leaves the interval
  have covered (g t) {i : Fin waves} {entry : Stored} (member : entry ∈ flowStores (flows g) (start.lds g) t i) {byte : Nat}
      (covers : At entry byte) : ∃ i n, n ≤ count g i ∧ (point g i n).interval = t ∧
        (n < count g i → (point g i (n + 1)).interval = t + 1) ∧ Plan.Covers (point g i n).recent .lds byte := by
    obtain ⟨op, listed, stored⟩ := mem_ldsStoresIn.mp member
    obtain ⟨k, le, here, leaves, recent⟩ := (points g i).passes rfl listed rfl
    exact ⟨i, k, le, here, leaves, op, recent, storesAt_entry stored covers⟩
  have joint_covers {g t byte} (joint : C.joint g t byte ≠ none) :
      Shared (flowStores (flows g) (start.lds g) t) byte ∧
        ∃ i, ∃ entry ∈ flowStores (flows g) (start.lds g) t i, At entry byte ∧
          C.joint g t byte = some entry.address ∧ C.jointSize g t entry.address = entry.size := by
    obtain ⟨address, joint⟩ := Option.ne_none_iff_exists'.mp joint
    obtain ⟨shared, i, entry, member, covers, rfl⟩ := joint_shared joint
    refine ⟨shared, i, entry, member, covers, joint, joint_size (alike g t) member fun i entry member => ?_⟩
    have := stored_size (twinned g) member
    omega
  have valid : P.ValidWith C program access start ⟨point, count, barriers⟩ := {
    waves_start := fun g i => by
      dsimp only; rw [(points g i).first]
      exact (run g i).1.trans (by simp [Point.launch])
    points_start := fun g i => by dsimp only; rw [(points g i).first]
    global_start := rfl
    lds_start := fun g => rfl
    next := fun g i k less => ((points g i).next k less).1
    finished := fun g i => by dsimp only; rw [(points g i).last]; exact finished g i
    barriers := fun g i => by dsimp only; rw [(points g i).last]; exact within g i
    stale_start := stale
    reads_apart := fun _ _ _ _ _ _ => .inl ⟨rfl, rfl, rfl⟩
    stores_apart := fun _ _ _ _ _ _ => rfl
    cells_apart := fun _ shared => absurd rfl shared
    cells_covered := fun _ shared => absurd rfl shared
    sums := fun _ _ _ sum => nomatch sum
    global_covered := fun byte _ => (landed_cases (stores := flowGlobal flows start.lds) start.global byte).imp id
      fun ⟨⟨g, i⟩, entry, member, covers⟩ => by
        obtain ⟨op, listed, stored⟩ := List.mem_flatMap.mp member
        refine ⟨g, i, op.2, ?_, storesAt_entry stored covers⟩
        dsimp only
        rw [ended, List.mem_reverse]
        exact List.mem_map_of_mem listed
    lds_covered := fun g t _ byte => by
      refine (landed_cases (stores := flowStores (flows g) (start.lds g) t) (P.ldsAt g t) byte).imp (fun same => ?_)
        fun ⟨i, entry, member, covers⟩ => covered g t member covers
      change flowLds (flows g) (start.lds g) (t + 1) byte = _
      rw [flowLds_succ (causal g)]
      exact same
    joint_apart := fun g t byte joint => owner_shared (joint_covers joint).1
    joint_size := fun g t address => by
      by_cases h : ∃ entry, (∃ i, entry ∈ flowStores (flows g) (start.lds g) t i) ∧ entry.address = address
      · obtain ⟨entry, ⟨i, member⟩, rfl⟩ := h
        rw [joint_size (alike g t) member fun i entry member => by have := stored_size (twinned g) member; omega]
        exact stored_size (twinned g) member
      · classical exact .inl (dite_eq_right h)
    joint_within := fun g t byte address joint => by
      obtain ⟨-, i, entry, member, ⟨low, high⟩, joint', size⟩ := joint_covers (by rw [joint]; exact Option.some_ne_none _)
      cases Option.some.inj (joint'.symm.trans joint)
      rw [size]
      exact ⟨low, high⟩
    joint_same := fun g t address a b ⟨shared, i, x, inX, atX, eqX⟩ ⟨_, j, z, inZ, atZ, eqZ⟩ => by
      subst eqX eqZ atX
      have large {i : Fin waves} {entry : Stored} (member : entry ∈ flowStores (flows g) (start.lds g) t i) : 0 < entry.size := by
        have := stored_size (twinned g) member
        omega
      have largeX := large inX
      have largeZ := large inZ
      obtain ⟨-, -, same⟩ := alike g t i j x inX z inZ x.address ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      rw [joint_size (alike g t) inX fun _ _ => large]
      unfold SameStored
      split
      · rename_i whole
        have : x.value = z.value := word_ext fun k small => same k (by omega)
        rw [this]
        exact ⟨rfl, fun _ => rfl⟩
      · exact same
    joint_unread := fun g i n le op recent byte reads => by
      by_contra joint
      obtain ⟨-, j, entry, member, covers, -⟩ := joint_covers joint
      dsimp only at recent le
      rcases (points g i).recorded (settled g i) n le op recent with ⟨early, -⟩ | listed
      · cases early
      · exact unread (twinned g) listed reads j entry member covers
    joint_lands := fun g i n less changed op carried => by
      rw [settled g i n less changed] at carried; cases carried
    joint_covered := fun g t _ byte joint => by
      obtain ⟨-, i, entry, member, covers, -⟩ := joint_covers joint
      exact covered g t member covers }
  refine Machine.meets_plans_expected Group Unit waves (fun _ => P) (fun _ => C) (fun _ => ⟨point, count, barriers⟩)
    target program length access start (∑ g, ∑ i, count g i) post (fun _ _ => True) outside spaced
    (fun _ g i => ?_) { valid := fun _ => valid, adapts := ?_, joins := ?_ } (fun _ _ => rfl)
    (fun _ _ _ _ _ => trivial) fun _ => holds
  · exact (Finset.single_le_sum (f := fun i => count g i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun g => ∑ i, count g i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g))
  · rintro _ g i n _ op order _ ⟨_, mixed, _⟩
    exact mixed.elim
  · intro _ g t value _ _ joined
    refine ⟨(), fun _ _ _ => rfl, fun _ _ => rfl, fun byte address joint => ?_⟩
    obtain ⟨-, i, entry, member, covers, joint', -⟩ := joint_covers (by rw [joint]; exact Option.some_ne_none _)
    cases Option.some.inj (joint'.symm.trans joint)
    obtain ⟨-, j, other, member', same, valued⟩ := joined byte _ joint
    have large := stored_size (twinned g) member'
    have large' := stored_size (twinned g) member
    obtain ⟨-, size, -⟩ := alike g t i j entry member other member' entry.address ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have covers' : At other byte := ⟨by have := covers.1; omega, by have := covers.2; omega⟩
    change flowLds (flows g) (start.lds g) (t + 1) byte = _
    rw [flowLds_succ (causal g), (alike g t).landed _ member' covers', byteOf, valued, same]

end AMDGPU.Timeline
