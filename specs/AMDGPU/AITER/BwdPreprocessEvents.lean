import AMDGPU.AITER.BwdPreprocessSafe

/-!
Every global operation of an accepted run is allowed by the launch, reads nothing that is written, and
stores only entries of active rows. Each entry is stored once, with the word that `deltaOk` found.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Symbolic Symbolic.Checked
open _root_.AMDGPU.AITER.BwdPreprocess.Shared (Launch)

namespace Shape

variable {s : Shape} {l : Launch} {g : Ids} {G : Graph} {env : Env} {wave : Nat} {log : Log (Option Wide)}
  {kernargs : List (Nat × Nat)} {kernargBytes shared : Nat}

/-! ### Loads -/

/-- The bytes that a lane loads from an input lie in an active row. -/
theorem load_byte (seen : Seen s l g) (pre : l.Pre kernargs kernargBytes) (headDim : s.headDim = l.call.headDim)
    {event : Event} {load : Load} (isLoad : load? event = some load) (sized : load.size = 2 ∨ load.size = 4)
    (ok : s.EventOk l g G env log event) {lane : Fin 64} {extra byte : Nat} (listed : extra ∈ load.deltas)
    (found : (Symbolic.Address.buffer load.low load.high load.offset load.records).byte? env G extra lane = some byte) :
    byte % load.size = 0 ∧ ∀ k < load.size, l.Readable kernargBytes (byte + k) := by
  unfold EventOk at ok
  rw [isLoad] at ok
  obtain ⟨pointer, which, buffer, places⟩ := ok
  have place := places lane
  simp only [Symbolic.Address.byte?, buffer.records, buffer.low, buffer.high] at found
  have limit : (BitVec.ofNat 32 records).toNat = records := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold records; omega)
  rw [limit] at found
  split at found
  · rename_i below
    split at place
    · omega
    · rename_i pointer' m d there
      obtain ⟨-, inside, spaced, here, far⟩ := place
      by_cases active : Active s l g m
      · obtain ⟨-, -, aligned, fits⟩ := spaced extra listed
        have reaches : ∀ offset base, InputRow s l g pointer m offset base → byte = base + (2 * d + extra) := by
          intro offset base row
          have := row.offsets d (by omega)
          rw [here active, this] at found
          have := row.start
          have := Option.some.inj found
          omega
        have on := (seen.active m inside).mp active
        have multiple := row_aligned pre (rowOf (s := s) (g := g) m)
        have mod : ∀ base, base % 16 = 0 → (base + (2 * d + extra)) % load.size = 0 := by
          intro base even
          rcases sized with same | same <;> rw [same] at aligned ⊢ <;> omega
        rcases which with rfl | rfl
        · obtain ⟨offset, row⟩ := seen.out m inside active
          rw [reaches _ _ row]
          exact ⟨mod _ multiple.1, fun k small => .inr (.inr ⟨_, on, .inl (by omega)⟩)⟩
        · obtain ⟨offset, row⟩ := seen.dOut m inside active
          rw [reaches _ _ row]
          exact ⟨mod _ multiple.2, fun k small => .inr (.inr ⟨_, on, .inr (by omega)⟩)⟩
      · have := far active
        omega
  · cases found

/-- A narrow load is safe if each lane reads aligned bytes that it may read and that nobody stores. -/
theorem nload_safe {Group : Type} {waves : Nat} {stores : Stores Group waves} {access : Access} {group : Group}
    {interval : Nat} {form : NarrowLoad} {dst : VReg} {low high old : Id} {low' high' offset records' : Id}
    {delta : Nat} (each : ∀ (lane : Fin 64) byte,
      (Symbolic.Address.buffer low' high' offset records').byte? env G delta lane = some byte →
      byte % form.size = 0 ∧ ∀ k < form.size, access.readable (byte + k) ∧
        ∀ w, ∀ entry ∈ stores.global w, ¬Symbolic.At entry (byte + k)) :
    Event.Safe stores access group env G
      (.access interval (.nload form dst low high (.buffer low' high' offset records') delta old)) := by
  have all : ∀ entry ∈ ((SymOp.nload form dst low high (.buffer low' high' offset records') delta old).denote
      env G).reads, entry.1 = .global ∧ entry.2 % form.size = 0 ∧ ∀ k < form.size, access.readable (entry.2 + k) ∧
        ∀ w, ∀ stored ∈ stores.global w, ¬Symbolic.At stored (entry.2 + k) := by
    intro entry member
    simp only [SymOp.denote, Pending.reads, List.mem_filterMap, List.mem_finRange, true_and] at member
    obtain ⟨lane, found⟩ := member
    split at found
    · simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta] at found
      obtain ⟨byte, here, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨rfl, each lane byte here⟩
    · cases found
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨space, address⟩ member
    obtain ⟨rfl, aligned, reads⟩ := all _ member
    exact ⟨aligned, fun k small => (reads k small).1⟩
  · intro entry member; cases member
  · intro entry member; cases member
  · rintro ⟨space, address⟩ member
    obtain ⟨rfl, -, reads⟩ := all _ member
    exact fun w stored listed k small => (reads k small).2 w stored listed

/-! ### Stores -/

/-- What a wave stores to global memory with this event: the entries of active rows. -/
theorem store_entry (seen : Seen s l g) {event : Event} {store : Load} {data : Id} {interval : Nat} {low high : Id}
    (shape : event = .access interval (.store low high
      (.buffer store.low store.high store.offset store.records) [(0, data)]))
    (isStore : store? event = some store) (ok : s.EventOk l g G env log event) {entry : Symbolic.Stored}
    (stored : entry ∈ entriesOf ((SymOp.store low high
      (.buffer store.low store.high store.offset store.records) [(0, data)]).denote env G) .global) :
    ∃ lane m, s.storePlace G log store lane = some m ∧ m < s.preBlock ∧ Active s l g m ∧
      entry = ⟨l.deltaAddress (rowOf (s := s) (g := g) m), 4, G.value env data lane⟩ := by
  obtain ⟨lane, -, word, listed, byte, found, rfl⟩ := mem_storeEntries.mp stored
  cases List.mem_singleton.mp listed
  have notLoad : load? event = none := by rw [shape]; rfl
  unfold EventOk at ok
  rw [notLoad, isStore] at ok
  obtain ⟨buffer, places⟩ := ok
  have place := places lane
  simp only [Symbolic.Address.byte?, buffer.records, buffer.low, buffer.high] at found
  have limit : (BitVec.ofNat 32 records).toNat = records := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold records; omega)
  rw [limit] at found
  split at found
  · rename_i below
    split at place
    · omega
    · rename_i m there
      obtain ⟨inside, here, far⟩ := place
      by_cases active : Active s l g m
      · refine ⟨lane, m, there, inside, active, ?_⟩
        have := (seen.delta m inside active).2
        rw [here active] at found
        have := Option.some.inj found
        rw [← this, ← (seen.delta m inside active).2]
        rfl
      · have := far active
        omega
  · cases found

/-- The entry of every active row is stored by the lane that has its place. -/
theorem entry_stored (seen : Seen s l g) (wf : G.Wf) {store : Load} {data : Id} {interval : Nat} {low high : Id}
    (ones : (G.isOnes low && G.isOnes high) = true)
    (isStore : store? (.access interval (.store low high
      (.buffer store.low store.high store.offset store.records) [(0, data)])) = some store)
    (ok : s.EventOk l g G env log (.access interval (.store low high
      (.buffer store.low store.high store.offset store.records) [(0, data)]))) {lane : Fin 64} {m : Nat}
    (there : s.storePlace G log store lane = some m) (inside : m < s.preBlock) (active : Active s l g m) :
    (⟨l.deltaAddress (rowOf (s := s) (g := g) m), 4, G.value env data lane⟩ : Symbolic.Stored) ∈
      entriesOf ((SymOp.store low high
        (.buffer store.low store.high store.offset store.records) [(0, data)]).denote env G) .global := by
  rw [Bool.and_eq_true] at ones
  unfold EventOk at ok
  rw [isStore] at ok
  obtain ⟨buffer, places⟩ := ok
  have place := places lane
  rw [there] at place
  obtain ⟨-, here, -⟩ := place
  have limit : (BitVec.ofNat 32 records).toNat = records := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold records; omega)
  obtain ⟨below, address⟩ := seen.delta m inside active
  refine mem_storeEntries.mpr ⟨lane, full_mask wf env ones.1 ones.2 lane, (0, data), List.mem_singleton_self _, _, ?_,
    rfl⟩
  simp only [Symbolic.Address.byte?, buffer.records, buffer.low, buffer.high]
  rw [limit, here active, if_pos (by omega), ← address]
  rfl

/-! ### All global operations -/

/-- **Safety.** Where stores reach only entries of active rows, an accepted global event is safe. -/
theorem global_safe {Group : Type} {waves : Nat} {stores : Stores Group waves} {group : Group}
    (seen : Seen s l g) (pre : l.Pre kernargs kernargBytes) (headDim : s.headDim = l.call.headDim) (wf : G.Wf)
    (small : s.preloaded ≤ 16) (entry : s.AtEntry l g env wave)
    (written : ∀ w, ∀ entry ∈ stores.global w, ∀ byte, Symbolic.At entry byte → l.Written byte) {event : Event}
    (ok : s.EventOk l g G env log event) (scalar : s.scalarOk G kernargBytes event = true)
    (global : isGlobal event = true) : event.Safe stores (l.access kernargBytes shared) group env G := by
  have free : ∀ {byte}, l.Readable kernargBytes byte → ∀ w, ∀ entry ∈ stores.global w, ¬Symbolic.At entry byte :=
    fun readable w entry listed covers => read_apart pre readable (written w entry listed _ covers)
  cases event with
  | access interval op =>
    cases op with
    | sload dst low high delta count =>
      have reads : ∃ base, base % 4 = 0 ∧ delta % 4 = 0 ∧
          (pair (G.value env low 0) (G.value env high 0)).toNat = base ∧
          ∀ k < delta + 4 * count, l.Readable kernargBytes (base + k) := by
        simp only [scalarOk, Bool.and_eq_true, Bool.or_eq_true] at scalar
        obtain ⟨multiple, ⟨isLow, isHigh, below⟩ | ⟨varlen, isRow, below⟩⟩ := scalar
        · have below := Nat.ble_eq.mp below
          have aligned := pre.kernarg_aligned
          refine ⟨l.kernarg.toNat, by omega, Nat.eq_of_beq_eq_true multiple, ?_, fun k less => .inl (by omega)⟩
          rw [Graph.isSgpr_value env wf isLow, Graph.isSgpr_value env wf isHigh, entry.kernarg]
        · have below := Nat.ble_eq.mp below
          obtain ⟨packed, isPacked, address, -, -⟩ := seen.offsets varlen
          have aligned := (pre.offsets packed isPacked).1
          have batch := seen.describes.batch
          refine ⟨s.rows l g, by omega, Nat.eq_of_beq_eq_true multiple,
            rowPointer_value wf entry small varlen isRow 0, fun k less => .inr (.inl ⟨packed, isPacked, ?_⟩)⟩
          omega
      obtain ⟨base, aligned, multiple, address, readable⟩ := reads
      have each : ∀ entry ∈ ((SymOp.sload dst low high delta count).denote env G).reads,
          ∃ k < count, entry = (.global, base + (delta + 4 * k)) := by
        intro entry member
        simp only [SymOp.denote, Pending.reads, List.map_map, List.mem_map, List.mem_range] at member
        obtain ⟨k, small, rfl⟩ := member
        exact ⟨k, small, by simp only [Function.comp, address]⟩
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro entry member
        obtain ⟨k, small, rfl⟩ := each entry member
        refine ⟨show (base + (delta + 4 * k)) % 4 = 0 by omega, fun n less => ?_⟩
        have less : n < 4 := less
        rw [Nat.add_assoc]
        exact readable (delta + 4 * k + n) (by omega)
      · intro entry member; cases member
      · intro entry member; cases member
      · intro entry member
        obtain ⟨k, small, rfl⟩ := each entry member
        intro w stored listed n less
        have less : n < 4 := less
        rw [Nat.add_assoc]
        exact free (readable (delta + 4 * k + n) (by omega)) w stored listed
    | vload dst low high address deltas =>
      cases address with
      | buffer low' high' offset records' =>
        refine vload_safe fun lane extra listed byte found => ?_
        obtain ⟨aligned, readable⟩ := load_byte seen pre headDim (load := ⟨low', high', offset, records', deltas, 4⟩)
          rfl (.inr rfl) ok listed found
        exact ⟨aligned, readable, fun w stored inStores k less => free (readable k less) w stored inStores⟩
      | lds => cases global
      | global => exact ok.elim
    | nload form dst low high address delta old =>
      cases address with
      | buffer low' high' offset records' =>
        refine nload_safe fun lane byte found => ?_
        obtain ⟨aligned, readable⟩ := load_byte seen pre headDim (load := ⟨low', high', offset, records', [delta], 2⟩)
          rfl (.inl rfl) ok (List.mem_singleton_self _) found
        have size : form.size = 1 ∨ form.size = 2 := by unfold NarrowLoad.size; split <;> simp
        dsimp only at aligned readable
        refine ⟨by rcases size with same | same <;> rw [same] <;> omega, fun k less => ?_⟩
        have := readable k (by omega)
        exact ⟨this, free this⟩
      | lds => cases global
      | global => exact ok.elim
    | store low high address data words =>
      cases address with
      | buffer low' high' offset records' =>
        have single : ∃ word, data = [(0, word)] ∧ words = 1 := by
          unfold EventOk at ok
          rcases data with _ | ⟨⟨_ | n, word⟩, _ | ⟨b, rest⟩⟩ <;> rcases words with _ | _ | words <;>
            first | exact ⟨_, rfl, rfl⟩ | exact ok.elim
        obtain ⟨word, rfl, rfl⟩ := single
        have reached := fun entry stored => store_entry (entry := entry) seen
          (store := ⟨low', high', offset, records', [0], 4⟩) rfl rfl ok stored
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro entry member; cases member
        · intro entry member
          have inside : (⟨entry.1, 4, entry.2⟩ : Symbolic.Stored) ∈ entriesOf ((SymOp.store low high
              (.buffer low' high' offset records') [(0, word)]).denote env G) .global := List.mem_map_of_mem member
          obtain ⟨lane, m, -, row, active, same⟩ := reached _ inside
          have on := (seen.active m row).mp active
          have address : entry.1 = l.deltaAddress (rowOf (s := s) (g := g) m) := congrArg Symbolic.Stored.address same
          have aligned := pre.domain.aligned.2.2
          refine ⟨?_, fun k less => ⟨_, on, ?_⟩⟩
          · change entry.1 % 4 = 0
            rw [address]; unfold Launch.deltaAddress; omega
          · have less : k < 4 := less
            omega
        · intro entry member; cases member
        · intro entry member; cases member
      | lds => cases global
      | global =>
        unfold EventOk at ok
        rcases data with _ | ⟨⟨_ | n, word⟩, _ | ⟨b, rest⟩⟩ <;> exact ok.elim
    | _ => exact ok.elim
  | _ => cases global

end Shape

end AMDGPU.AITER.BwdPreprocess.Addresses
