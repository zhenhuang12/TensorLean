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

omit flows global first limit in
theorem stores_positive {op : Pending} {space : Space} {entry : Nat × Word} (member : entry ∈ op.stores space) :
    0 < op.size := by
  cases op with
  | store => exact Nat.zero_lt_succ 3
  | nstore _ short => cases short <;> simp [Pending.size]
  | _ => cases member

omit flows global first limit in
/-- An entry is a whole word of its access, or all of it. -/
theorem access_place {op : Pending} {space : Space} {index : Nat} {x : Nat × Word} {address : Nat} {value : BitVec 128}
    (stored : (op.stores space)[index]? = some x) (found : op.access? index = some (address, value)) :
    ∃ m, x.1 = address + 4 * m ∧ 4 * m + op.size ≤ op.width := by
  unfold Pending.access? at found
  split at found
  · obtain ⟨entry, here, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    simp only [Pending.stores] at stored
    split at stored
    · cases here.symm.trans stored
      exact ⟨0, rfl, by simp [Pending.size, Pending.width]⟩
    · simp at stored
  · obtain ⟨entry, here, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    simp only [Pending.stores] at stored
    split at stored
    · cases here.symm.trans stored
      exact ⟨0, rfl, by simp [Pending.width]⟩
    · simp at stored
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨first, here, second, next, same⟩ := found
    split at same <;> rename_i follows
    swap
    · cases same
    cases same
    simp only [Pending.stores] at stored
    split at stored
    · refine ⟨index % 2, ?_, by simp only [Pending.size, Pending.width]; omega⟩
      rcases Nat.mod_two_eq_zero_or_one index with even | odd
      · rw [show index / 2 * 2 = index by omega] at here
        cases here.symm.trans stored
        omega
      · rw [show index / 2 * 2 + 1 = index by omega] at next
        cases next.symm.trans stored
        omega
    · simp at stored
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨first, here, second, next, third, after, last, final, same⟩ := found
    split at same <;> rename_i follows
    swap
    · cases same
    cases same
    simp only [Pending.stores] at stored
    split at stored
    · refine ⟨index % 4, ?_, by simp only [Pending.size, Pending.width]; omega⟩
      have cases : index % 4 = 0 ∨ index % 4 = 1 ∨ index % 4 = 2 ∨ index % 4 = 3 := by omega
      rcases cases with rest | rest | rest | rest
      · rw [show index / 4 * 4 = index by omega] at here
        cases here.symm.trans stored; omega
      · rw [show index / 4 * 4 + 1 = index by omega] at next
        cases next.symm.trans stored; omega
      · rw [show index / 4 * 4 + 2 = index by omega] at after
        cases after.symm.trans stored; omega
      · rw [show index / 4 * 4 + 3 = index by omega] at final
        cases final.symm.trans stored; omega
    · simp at stored
  · cases found

omit flows global first limit in
/-- The access of an entry is the cell at each of its bytes, and the entry is a word of it. -/
theorem AlignedStores.cell {op : Pending} (whole : AlignedStores op) {index : Nat} {entry : Nat × Word}
    (stored : (op.stores .lds)[index]? = some entry) {byte : Nat} (covers : At ⟨entry.1, op.size, entry.2⟩ byte) :
    (∃ value, op.access? index = some ((cellAt op byte).address, value)) ∧ (cellAt op byte).word byte = entry.1 ∧
      (cellAt op byte).size = op.size ∧ (op.width ≤ 4 ∨ 4 ∣ op.width) := by
  obtain ⟨address, value, found, aligned⟩ := whole index entry stored
  obtain ⟨m, place, inside⟩ := access_place stored found
  obtain ⟨size, widths⟩ := Pending.access?_size found
  obtain ⟨low, high⟩ := covers
  dsimp only at low high
  have positive : 0 < op.width := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at widths
    omega
  have here : byte / op.width * op.width = address := by
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero aligned
    rw [Nat.mul_comm op.width q]
    congr 1
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [Nat.mul_comm]; omega
    · rw [Nat.succ_mul, Nat.mul_comm q]; omega
  have kinds : op.width ≤ 4 ∨ 4 ∣ op.width := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at widths
    omega
  refine ⟨⟨value, by rw [found]; exact congrArg (fun a => some (a, value)) here.symm⟩, ?_, size.symm, kinds⟩
  simp only [Joint.word, cellAt, here]
  omega

omit flows global first limit in
theorem StoresTo.entry {op : Pending} {byte : Nat} (stores : StoresTo op byte) :
    ∃ (index : Nat) (entry : Nat × Word), (op.stores .lds)[index]? = some entry ∧
      At ⟨entry.1, op.size, entry.2⟩ byte := by
  obtain ⟨_, member, covers⟩ := stores
  obtain ⟨entry, stored, rfl⟩ := List.mem_map.mp member
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp stored
  exact ⟨index, entry, found, covers⟩

omit flows global first limit in
theorem storesTo {op : Pending} {entry : Nat × Word} (member : entry ∈ op.stores .lds) {byte : Nat}
    (covers : At ⟨entry.1, op.size, entry.2⟩ byte) : StoresTo op byte :=
  ⟨_, List.mem_map_of_mem member, covers⟩

omit flows global first limit in
/-- Accesses of one word or less are aligned if the entries are. -/
theorem aligned_of_single {limit : Nat} {op : Pending} (tidy : Tidy limit op) (stores : op.stores .lds ≠ [])
    (single : op.width = op.size) : AlignedStores op := by
  intro index entry found
  have aligned := (tidy.stores entry (List.mem_of_getElem? found)).1
  cases op with
  | store space writes words =>
    obtain rfl : words = 1 := by simp only [Pending.width, Pending.size] at single; omega
    cases space with
    | lds => exact ⟨entry.1, _, congrArg (Option.map _) found, aligned⟩
    | global => exact absurd rfl stores
  | nstore space short writes =>
    cases space with
    | lds => exact ⟨entry.1, _, congrArg (Option.map _) found, aligned⟩
    | global => exact absurd rfl stores
  | _ => exact absurd rfl stores

/-- The one operation that stores to a shared byte in an interval is issued by two waves. -/
theorem shared_twice {g : Group} (twinned : Twinned limit fun i => flows g i (flowLds (flows g) (first g)))
    {interval byte : Nat} (shared : Shared (flowStores (flows g) (first g) interval) byte) {i : Fin waves} {op : Pending}
    (listed : (interval, op) ∈ flows g i (flowLds (flows g) (first g))) (stores : StoresTo op byte) :
    AlignedStores op ∧ ∀ other, StoresTo op other → Shared (flowStores (flows g) (first g) interval) other := by
  obtain ⟨j, k, different, ⟨a, inA, atA⟩, ⟨b, inB, atB⟩⟩ := shared
  obtain ⟨opA, listedA, storedA⟩ := mem_ldsStoresIn.mp inA
  obtain ⟨opB, listedB, storedB⟩ := mem_ldsStoresIn.mp inB
  have here := storesAt_of_entry stores
  obtain rfl := twinned.same listedA listed ⟨byte, .inl ⟨storesAt_entry storedA atA, here⟩⟩
  obtain rfl := twinned.same listedB listed ⟨byte, .inl ⟨storesAt_entry storedB atB, here⟩⟩
  refine ⟨(twinned.cross j k different _ listedA _ listedB rfl ⟨byte, .inl ⟨here, here⟩⟩).2.2, ?_⟩
  rintro other ⟨entry, member, covers⟩
  exact ⟨j, k, different, ⟨entry, mem_ldsStoresIn.mpr ⟨_, listedA, member⟩, covers⟩,
    ⟨entry, mem_ldsStoresIn.mpr ⟨_, listedB, member⟩, covers⟩⟩

theorem joint_from {g : Group} {interval byte : Nat} {cell : Joint}
    (joint : (flowCells flows first).joint g interval byte = some cell) :
    Shared (flowStores (flows g) (first g) interval) byte ∧
      ∃ i op, (interval, op) ∈ flows g i (flowLds (flows g) (first g)) ∧ StoresTo op byte ∧ cell = cellAt op byte := by
  unfold flowCells at joint
  dsimp only at joint
  split at joint
  · rename_i h
    obtain ⟨shared, ⟨i, listed⟩, stores⟩ := h.choose_spec
    exact ⟨shared, i, _, listed, stores, (Option.some.inj joint).symm⟩
  · cases joint

theorem joint_at {g : Group} (twinned : Twinned limit fun i => flows g i (flowLds (flows g) (first g)))
    {interval byte : Nat} (shared : Shared (flowStores (flows g) (first g) interval) byte) {i : Fin waves} {op : Pending}
    (listed : (interval, op) ∈ flows g i (flowLds (flows g) (first g))) (stores : StoresTo op byte) :
    (flowCells flows first).joint g interval byte = some (cellAt op byte) := by
  have h : ∃ op, Shared (flowStores (flows g) (first g) interval) byte ∧
      (∃ i, (interval, op) ∈ flows g i (flowLds (flows g) (first g))) ∧ StoresTo op byte :=
    ⟨op, shared, ⟨i, listed⟩, stores⟩
  obtain ⟨-, ⟨j, listed'⟩, stores'⟩ := h.choose_spec
  refine (dite_eq_left h).trans (congrArg (fun op => some (cellAt op byte)) ?_)
  exact twinned.same listed' listed ⟨byte, .inl ⟨storesAt_of_entry stores', storesAt_of_entry stores⟩⟩

omit flows global first limit in
/-- Every byte of the access at a byte belongs to an entry, and has the same cell. -/
theorem AlignedStores.inside {op : Pending} (whole : AlignedStores op) {byte : Nat} (stores : StoresTo op byte) {k : Nat}
    (small : k < op.width) : StoresTo op ((cellAt op byte).address + k) ∧
      cellAt op ((cellAt op byte).address + k) = cellAt op byte := by
  obtain ⟨index, entry, stored, covers⟩ := stores.entry
  obtain ⟨⟨value, found⟩, -, -, kinds⟩ := whole.cell stored covers
  constructor
  · obtain ⟨size, -⟩ := Pending.access?_size found
    have word := Pending.access?_words stored found (k / 4) (by omega)
    exact storesTo word ⟨by dsimp only; omega, by dsimp only; omega⟩
  · have quotient : (byte / op.width * op.width + k) / op.width = byte / op.width := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt small, Nat.zero_add]
    simp only [cellAt, quotient]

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
      (flowCells flows first).Joins g interval op entry := by
  have alike : Alike (flowStores (flows g) (first g) interval) := twinned.alike interval
  have stored : (⟨entry.1, op.size, entry.2⟩ : Stored) ∈ flowStores (flows g) (first g) interval i :=
    mem_ldsStoresIn.mpr ⟨op, listed, List.mem_map_of_mem member⟩
  have covers {k : Nat} (small : k < op.size) : At ⟨entry.1, op.size, entry.2⟩ (entry.1 + k) :=
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left small _⟩
  have positive : 0 < op.size := stores_positive member
  have start : At ⟨entry.1, op.size, entry.2⟩ entry.1 := ⟨Nat.le_refl _, Nat.lt_add_of_pos_right positive⟩
  by_cases shared : Shared (flowStores (flows g) (first g) interval) entry.1
  · right
    obtain ⟨whole, everywhere⟩ := shared_twice twinned shared listed (storesTo member start)
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    have same {k : Nat} (small : k < op.size) : cellAt op (entry.1 + k) = cellAt op entry.1 := by
      obtain ⟨⟨_, first⟩, -⟩ := whole.cell found start
      obtain ⟨⟨_, second⟩, -⟩ := whole.cell found (covers small)
      have address := (Prod.mk.inj (Option.some.inj (second.symm.trans first))).1
      simp only [cellAt] at address ⊢
      rw [address]
    refine ⟨cellAt op entry.1, rfl, (whole.cell found start).2.1, fun k small => ?_, ⟨shared, i, _, stored, rfl, rfl⟩,
      fun index found => (whole.cell found start).1⟩
    rw [joint_at twinned (everywhere _ (storesTo member (covers small))) listed (storesTo member (covers small)),
      same small]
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
  rw [twinned.stores i _ listed (List.ne_nil_of_mem member)] at inReads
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
    refine ⟨allowed, twinned.stores i _ listed none, fun space entry stored => ?_, late⟩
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
  have joint_covers {g t byte cell} (joint : C.joint g t byte = some cell) :
      Shared (flowStores (flows g) (start.lds g) t) byte ∧ ∃ i op, (t, op) ∈ flows g i (P.ldsAt g) ∧ AlignedStores op ∧
        StoresTo op byte ∧ cell = cellAt op byte ∧
          ∃ entry ∈ flowStores (flows g) (start.lds g) t i, At entry byte ∧ entry.address = cell.word byte ∧
            entry.size = cell.size := by
    obtain ⟨shared, i, op, listed, stores, rfl⟩ := joint_from joint
    have whole := (shared_twice (twinned g) shared listed stores).1
    obtain ⟨index, entry, stored, covers⟩ := stores.entry
    obtain ⟨-, word, size, -⟩ := whole.cell stored covers
    exact ⟨shared, i, op, listed, whole, stores, rfl, _,
      mem_ldsStoresIn.mpr ⟨op, listed, List.mem_map_of_mem (List.mem_of_getElem? stored)⟩, covers, word.symm, size.symm⟩
  have sized {g t} {i : Fin waves} {entry : Stored} (member : entry ∈ flowStores (flows g) (start.lds g) t i) :
      0 < entry.size := by
    obtain ⟨op, -, stored⟩ := mem_ldsStoresIn.mp member
    obtain ⟨pair, inside, rfl⟩ := List.mem_map.mp stored
    exact stores_positive inside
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
    joint_apart := fun g t byte joint => by
      obtain ⟨cell, joint⟩ := Option.ne_none_iff_exists'.mp joint
      exact owner_shared (joint_covers joint).1
    joint_within := fun g t byte cell joint => by
      obtain ⟨shared, i, op, listed, whole, stores, rfl, -⟩ := joint_covers joint
      obtain ⟨index, entry, stored, covers⟩ := stores.entry
      obtain ⟨⟨value, found⟩, -, -, kinds⟩ := whole.cell stored covers
      obtain ⟨m, place, inside⟩ := access_place stored found
      obtain ⟨low, high⟩ := covers
      dsimp only at low high
      refine ⟨kinds, by omega, ?_, fun k small => ?_⟩
      · show byte < (cellAt op byte).address + op.width
        omega
      · obtain ⟨there, same⟩ := whole.inside stores small
        exact (joint_at (twinned g) ((shared_twice (twinned g) shared listed stores).2 _ there) listed there).trans
          (congrArg some same)
    joint_same := fun g t byte cell a b joint first second => by
      obtain ⟨shared, i, op, listed, whole, stores, rfl, -⟩ := joint_covers joint
      refine ⟨one_dvd _, fun index small => .inl ?_⟩
      have small : index < op.width := by simpa [Number.bytes, cellAt] using small
      obtain ⟨-, j, x, inX, atX, valueX⟩ := first (index / 4) (by simp only [cellAt]; omega)
      obtain ⟨-, k, y, inY, atY, valueY⟩ := second (index / 4) (by simp only [cellAt]; omega)
      have largeX := sized inX
      have largeY := sized inY
      obtain ⟨there, same⟩ := whole.inside (k := 4 * (index / 4)) stores (by omega)
      obtain ⟨at_, entry, stored, covers⟩ := there.entry
      obtain ⟨-, word, size, -⟩ := whole.cell stored covers
      have inside : (⟨entry.1, op.size, entry.2⟩ : Stored) ∈ flowStores (flows g) (start.lds g) t i :=
        mem_ldsStoresIn.mpr ⟨op, listed, List.mem_map_of_mem (List.mem_of_getElem? stored)⟩
      obtain ⟨-, sizeX, -⟩ := alike g t i j _ inside x inX _ covers ⟨by omega, by omega⟩
      obtain ⟨-, -, bytes⟩ := alike g t j k x inX y inY _ ⟨Nat.le_of_eq atX, by omega⟩ ⟨Nat.le_of_eq atY, by omega⟩
      have within : index % 4 < x.size := by
        rw [← sizeX, ← size]
        simp only [Joint.size, cellAt]
        omega
      have byte := bytes (index % 4) within
      rw [valueX, valueY] at byte
      have part (v : BitVec 128) : wordByte (v.extractLsb' (32 * (index / 4)) 32) (index % 4) =
          v.extractLsb' (8 * index) 8 := by
        refine BitVec.eq_of_getLsbD_eq fun n less => ?_
        simp only [wordByte, BitVec.getLsbD_extractLsb', less, decide_true, Bool.true_and]
        rw [decide_eq_true (show 8 * (index % 4) + n < 32 by omega), Bool.true_and]
        congr 1
        omega
      rw [part, part] at byte
      simp only [Number.part, Number.bytes, cellAt, Nat.mul_one]
      rw [byte]
    joint_unread := fun g i n le op recent byte reads => by
      by_contra joint
      obtain ⟨cell, joint⟩ := Option.ne_none_iff_exists'.mp joint
      obtain ⟨-, j, -, -, -, -, -, entry, member, covers, -⟩ := joint_covers joint
      dsimp only at recent le
      rcases (points g i).recorded (settled g i) n le op recent with ⟨early, -⟩ | listed
      · cases early
      · exact unread (twinned g) listed reads j entry member covers
    joint_lands := fun g i n less changed op carried => by
      rw [settled g i n less changed] at carried; cases carried
    joint_covered := fun g t _ byte joint => by
      obtain ⟨cell, joint⟩ := Option.ne_none_iff_exists'.mp joint
      obtain ⟨-, i, -, -, -, -, -, entry, member, covers, -⟩ := joint_covers joint
      exact covered g t member covers }
  refine Machine.meets_plans_expected Group Unit waves (fun _ => P) (fun _ => C) (fun _ => ⟨point, count, barriers⟩)
    target program length access start (∑ g, ∑ i, count g i) post (fun _ _ number => number = .bits) outside spaced
    (fun _ g i => ?_) { valid := fun _ => valid, adapts := ?_, joins := ?_ } (fun _ _ => rfl)
    (fun _ g t byte cell joint => by obtain ⟨-, -, -, -, -, -, rfl, -⟩ := joint_covers joint; rfl) fun _ => holds
  · exact (Finset.single_le_sum (f := fun i => count g i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun g => ∑ i, count g i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g))
  · rintro _ g i n _ op order _ ⟨_, mixed, _⟩
    exact mixed.elim
  · intro _ g t value _ _ joined
    refine ⟨(), fun _ _ _ => rfl, fun _ _ => rfl, fun byte cell joint => ?_⟩
    obtain ⟨-, i, op, -, -, -, -, entry, member, covers, address, -⟩ := joint_covers joint
    obtain ⟨-, j, other, member', same, valued⟩ := joined byte _ joint
    have large := sized member'
    have large' := sized member
    obtain ⟨-, size, -⟩ := alike g t i j entry member other member' entry.address ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have covers' : At other byte := ⟨by have := covers.1; omega, by have := covers.2; omega⟩
    change flowLds (flows g) (start.lds g) (t + 1) byte = _
    rw [flowLds_succ (causal g), (alike g t).landed _ member' covers', byteOf, valued, same]

end AMDGPU.Timeline
