import AMDGPU.Reconstruct.FootprintValues
import AMDGPU.Symbolic.MetaTheory.StepSound

/-! The bytes of LDS that `gather` lists are those the operations touch, and `separate` compares
them. -/

namespace AMDGPU.Footprint

open Symbolic Lanes

/-- `known` lists values of the nodes in this environment. -/
def Correct (log : Log (Option Nat)) (env : Env) (G : Graph) : Prop :=
  ∀ id < G.size, ∀ packed, value? log id = some packed → ofWords (G.value env id) = packed

/-! ### Operations -/

/-- The range of bytes of a store. -/
def range (entry : Stored) : Nat × Nat := (entry.address, entry.size)

section Touched

variable {log : Log (Option Nat)} {env : Env} {G : Graph}

theorem mask_lane (correct : Correct log env G) {low high : Id} (inLow : low < G.size)
    (inHigh : high < G.size) {a b mask : Nat} (foundLow : value? log low = some a)
    (foundHigh : value? log high = some b) (found : mask? a b = some mask) (lane : Fin 64) :
    (laneMask env G low high)[lane] = mask.testBit lane := by
  rw [← correct low inLow a foundLow, ← correct high inHigh b foundHigh] at found
  exact uniform_mask found 0 lane

theorem spread_eq (mask offset : Nat) (deltas : List Nat) (size : Nat) (active : Fin 64 → Bool)
    (base : Fin 64 → Nat) (same : ∀ lane, active lane = mask.testBit lane)
    (at_ : ∀ lane, base lane = Lanes.lane offset lane) :
    spread mask offset deltas size = (List.finRange 64).flatMap fun lane =>
      if active lane then deltas.map fun delta => (base lane + delta, size) else [] := by
  rw [spread, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun lane _ => ?_
  rw [same, at_, force_eq]
  cases mask.testBit lane.val <;> rfl

theorem base_eq (correct : Correct log env G) {offset : Id}
    (inside : offset < G.size) {packed : Nat}
    (found : value? log offset = some packed) (lane : Fin 64) :
    (G.value env offset lane).toNat = Lanes.lane packed lane := by
  rw [← correct offset inside packed found, read_expected]

theorem active_mem {mask : Lanes Bool} {addresses : Lanes (Option Nat)} {space : Space}
    {entry : Space × Nat} (member : entry ∈ (List.finRange 64).filterMap fun lane =>
      if mask[lane] then addresses[lane].map (space, ·) else none) :
    ∃ lane : Fin 64, mask[lane] = true ∧ ∃ address, addresses[lane] = some address ∧
      entry = (space, address) := by
  obtain ⟨lane, -, eq⟩ := List.mem_filterMap.mp member
  split at eq
  · rename_i active
    obtain ⟨address, found, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨lane, active, address, found, rfl⟩
  · cases eq

theorem nload_reads {space : Space} {form : NarrowLoad} {dst : VReg} {mask : Lanes Bool}
    {addresses : Lanes (Option Nat)} {old : Lanes Word} {entry : Space × Nat}
    (member : entry ∈ (Pending.nload space form dst mask addresses old).reads) :
    ∃ lane : Fin 64, mask[lane] = true ∧ ∃ address, addresses[lane] = some address ∧
      entry = (space, address) := active_mem member

theorem vload_reads {space : Space} {dst : VReg} {mask : Lanes Bool}
    {addresses : List (Lanes (Option Nat))} {entry : Space × Nat}
    (member : entry ∈ (Pending.vload space dst mask addresses).reads) :
    ∃ lanes ∈ addresses, ∃ lane : Fin 64, mask[lane] = true ∧ ∃ address,
      lanes[lane] = some address ∧ entry = (space, address) := by
  obtain ⟨lanes, listed, member⟩ := List.mem_flatMap.mp member
  exact ⟨lanes, listed, active_mem member⟩

theorem lds_byte {offset : Id} {delta : Nat} {lane : Fin 64} {address : Nat}
    (found : (Vector.ofFn fun lane => (Symbolic.Address.lds offset).byte? env G delta lane)[lane] =
      some address) : address = (G.value env offset lane).toNat + delta := by
  rw [Fin.getElem_fin, Vector.getElem_ofFn] at found
  exact (Option.some.inj found).symm

/-- What `touched?` establishes about an operation. -/
structure Touches (op : Pending) (touched : Touched) : Prop where
  reads : ∀ entry ∈ op.reads, entry.1 = .lds → (entry.2, op.size) ∈ touched.reads
  writes : (entriesOf op .lds).map range = touched.writes
  plain : (touched.reads ≠ [] ∨ touched.writes ≠ []) → op.isLate = false

theorem isGlobal_touches {op : SymOp} (h : op.isGlobal = true) :
    Touches (op.denote env G) ⟨[], []⟩ := by
  have none (pending : Pending) (space : pending.space = .global)
      (reads : ∀ entry ∈ pending.reads, entry.1 = pending.space)
      (stores : pending.space = .global → pending.stores .lds = []) : Touches pending ⟨[], []⟩ :=
    { reads := fun entry member lds => by
        have := (reads entry member).symm.trans lds
        rw [space] at this; cases this
      writes := by rw [entriesOf, stores space]; rfl
      plain := by simp }
  cases op with
  | sload dst low high delta count =>
    refine none _ rfl (fun entry member => ?_) fun _ => rfl
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp member; rfl
  | deliver => exact none _ rfl (fun entry member => by cases member) fun _ => rfl
  | tload | bload => cases h
  | vload dst low high address deltas =>
    cases address with
    | lds => cases h
    | _ =>
      refine none _ rfl (fun entry member => ?_) fun _ => rfl
      obtain ⟨_, -, _, -, _, -, rfl⟩ := vload_reads member; rfl
  | nload form dst low high address delta old =>
    cases address with
    | lds => cases h
    | _ =>
      refine none _ rfl (fun entry member => ?_) fun _ => rfl
      obtain ⟨_, -, _, -, rfl⟩ := nload_reads member; rfl
  | store low high address data | nstore short low high address delta data
  | rmw kind low high address delta data =>
    cases address with
    | lds => cases h
    | _ => exact none _ rfl (fun entry member => by cases member) fun _ => rfl

theorem mem_spread {mask : Lanes Bool} {base : Fin 64 → Nat} {deltas : List Nat} {delta size : Nat}
    (member : delta ∈ deltas) {lane : Fin 64} (active : mask[lane] = true) :
    (base lane + delta, size) ∈ (List.finRange 64).flatMap fun lane =>
      if mask[lane] then deltas.map fun delta => (base lane + delta, size) else [] := by
  refine List.mem_flatMap.mpr ⟨lane, List.mem_finRange lane, ?_⟩
  rw [ite_eq_left active]
  exact List.mem_map.mpr ⟨delta, member, rfl⟩

theorem touched_spec (correct : Correct log env G) {op : SymOp}
    (inside : ∀ id ∈ op.ids, id < G.size)
    {touched : Touched} (found : touched? log op = some touched) :
    Touches (op.denote env G) touched := by
  cases op with
  | sload | deliver => cases found; exact isGlobal_touches rfl
  | tload target dst offset delta | bload target dst offset delta =>
    simp only [SymOp.ids, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at inside
    obtain ⟨packed, foundOffset, eq⟩ := Option.bind_eq_some_iff.mp found
    cases eq
    refine ⟨?_, rfl, fun _ => rfl⟩
    rintro ⟨space, address⟩ member -
    rw [spread_eq _ _ _ _ (fun lane => (Pending.allLanes)[lane])
      (fun lane => (G.value env offset lane).toNat) (fun lane => ?_)
          (base_eq correct inside foundOffset)]
    · obtain ⟨lane, -, member⟩ := List.mem_flatMap.mp member
      have active : (Pending.allLanes)[lane] = true := by simp [Pending.allLanes]
      have at_ : (Vector.ofFn fun lane => (G.value env offset lane).toNat + delta)[lane] =
          (G.value env offset lane).toNat + delta := by simp
      rcases List.mem_cons.mp member with eq | member
      · cases eq
        rw [at_]
        exact mem_spread (base := fun lane => (G.value env offset lane).toNat) (size := 4)
          (List.mem_cons_self ..) active
      · cases List.mem_singleton.mp member
        rw [at_, Nat.add_assoc]
        exact mem_spread (base := fun lane => (G.value env offset lane).toNat) (size := 4)
          (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)) active
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_true lane.isLt]; simp [Pending.allLanes]
  | vload dst low high address deltas =>
    cases address with
    | global | buffer => cases found; exact isGlobal_touches rfl
    | lds offset =>
      simp only [SymOp.ids, Address.ids, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp,
        forall_eq] at inside
      simp only [touched?, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
      obtain ⟨a, foundLow, b, foundHigh, mask, foundMask, packed, foundOffset, eq⟩ := found
      cases eq
      refine ⟨?_, rfl, fun _ => rfl⟩
      rintro ⟨space, address⟩ member -
      rw [spread_eq _ _ _ _ _ _ (mask_lane correct inside.1 inside.2.1 foundLow foundHigh foundMask)
        (base_eq correct inside.2.2 foundOffset)]
      obtain ⟨_, listed, lane, active, address, at_, eq⟩ := vload_reads member
      obtain ⟨delta, delta_mem, rfl⟩ := List.mem_map.mp listed
      rw [(Prod.mk.inj eq).2, lds_byte at_]
      dsimp only [SymOp.denote, Pending.size]
      exact mem_spread (mask := laneMask env G low high)
        (base := fun lane => (G.value env offset lane).toNat) (size := 4) delta_mem active
  | nload form dst low high address delta old =>
    cases address with
    | global | buffer => cases found; exact isGlobal_touches rfl
    | lds offset =>
      simp only [SymOp.ids, Address.ids, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp,
        forall_eq] at inside
      simp only [touched?, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
      obtain ⟨a, foundLow, b, foundHigh, mask, foundMask, packed, foundOffset, eq⟩ := found
      cases eq
      refine ⟨?_, rfl, fun _ => rfl⟩
      rintro ⟨space, address⟩ member -
      rw [spread_eq _ _ _ _ _ _ (mask_lane correct inside.1 inside.2.1 foundLow foundHigh foundMask)
        (base_eq correct inside.2.2.2 foundOffset)]
      obtain ⟨lane, active, address, at_, eq⟩ := nload_reads member
      rw [(Prod.mk.inj eq).2, lds_byte at_]
      dsimp only [SymOp.denote, Pending.size]
      exact mem_spread (mask := laneMask env G low high)
        (base := fun lane => (G.value env offset lane).toNat) (size := form.size)
        (List.mem_singleton.mpr rfl) active
  | store low high address data =>
    cases address with
    | global | buffer => cases found; exact isGlobal_touches rfl
    | lds offset =>
      simp only [SymOp.ids, Address.ids, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
        forall_eq_or_imp] at inside
      simp only [touched?, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
      obtain ⟨a, foundLow, b, foundHigh, mask, foundMask, packed, foundOffset, eq⟩ := found
      cases eq
      refine ⟨fun entry member => absurd member List.not_mem_nil, ?_, fun _ => rfl⟩
      dsimp only
      rw [spread_eq _ _ _ _ _ _ (mask_lane correct inside.1 inside.2.1 foundLow foundHigh foundMask)
        (base_eq correct inside.2.2.1 foundOffset)]
      simp only [entriesOf, SymOp.denote, Address.space, Pending.stores, ite_true, List.map_map,
        List.map_flatMap]
      refine List.flatMap_congr fun lane _ => ?_
      split
      · simp only [Address.byte?, Option.map_some, List.filterMap_eq_map', List.map_map]
        exact List.map_congr_left fun _ _ => rfl
      · rfl
  | nstore short low high address delta data =>
    cases address with
    | global | buffer => cases found; exact isGlobal_touches rfl
    | lds offset =>
      simp only [SymOp.ids, Address.ids, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp,
        forall_eq] at inside
      simp only [touched?, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
      obtain ⟨a, foundLow, b, foundHigh, mask, foundMask, packed, foundOffset, eq⟩ := found
      cases eq
      refine ⟨fun entry member => absurd member List.not_mem_nil, ?_, fun _ => rfl⟩
      dsimp only
      rw [spread_eq _ _ _ _ _ _ (mask_lane correct inside.1 inside.2.1 foundLow foundHigh foundMask)
        (base_eq correct inside.2.2.2 foundOffset)]
      simp only [entriesOf, SymOp.denote, Address.space, Pending.stores, ite_true, List.map_map,
        laneWords]
      rw [List.map_filterMap, List.filterMap_eq_flatMap_toList]
      refine List.flatMap_congr fun lane _ => ?_
      split
      · cases short <;> rfl
      · rfl
  | rmw kind low high address delta data =>
    cases address with
    | global | buffer => cases found; exact isGlobal_touches rfl
    | lds offset => cases found

end Touched

/-! ### Bitmaps -/

theorem bitsOf_testBit (entry : Nat × Nat) (bit : Nat) :
    (bitsOf entry).testBit bit = decide (entry.1 ≤ bit ∧ bit < entry.1 + entry.2) := by
  rw [bitsOf, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases low : entry.1 ≤ bit
  · simp only [low, true_and, decide_true, Bool.true_and]; congr 1; apply propext; omega
  · simp [low]

/-- The byte ranges have no byte in common. -/
def Disjoint (a b : Nat × Nat) : Prop :=
  ∀ byte, ¬((a.1 ≤ byte ∧ byte < a.1 + a.2) ∧ (b.1 ≤ byte ∧ byte < b.1 + b.2))

theorem and_free {bitmap : Nat} {entry : Nat × Nat} (free : (bitmap &&& bitsOf entry).beq 0 = true)
    {byte : Nat} (low : entry.1 ≤ byte) (high : byte < entry.1 + entry.2) :
    bitmap.testBit byte = false := by
  have := congrArg (·.testBit byte) (Nat.eq_of_beq_eq_true free)
  simp only [Nat.testBit_and, bitsOf_testBit, low, high, and_self, decide_true, Bool.and_true,
    Nat.zero_testBit] at this
  exact this

theorem mark_spec {limit others : Nat} {twice : Bool} : ∀ {writes : List (Nat × Nat)}
    {bitmap result : Nat}, mark limit twice others writes bitmap = some result →
    (∀ byte, bitmap.testBit byte = true → result.testBit byte = true) ∧
    (∀ entry ∈ writes, inside limit entry = true ∧ ∀ byte,
        entry.1 ≤ byte → byte < entry.1 + entry.2 →
      result.testBit byte = true ∧ others.testBit byte = false) ∧
    (twice = false → writes.Pairwise Disjoint ∧ ∀ entry ∈ writes, ∀ byte, entry.1 ≤ byte →
      byte < entry.1 + entry.2 → bitmap.testBit byte = false)
  | [], bitmap, result, found => by cases found; simp
  | entry :: rest, bitmap, result, found => by
    rw [mark, List.foldr_cons, ← mark, force_eq] at found
    cases ok : inside limit entry && (others &&& bitsOf entry).beq 0 &&
        (twice || (bitmap &&& bitsOf entry).beq 0) with
    | false => rw [ok] at found; cases found
    | true =>
      rw [ok, Bool.cond_true] at found
      simp only [Bool.and_eq_true, Bool.or_eq_true] at ok
      obtain ⟨grows, all, once⟩ := mark_spec found
      have bits : ∀ byte, bitmap.testBit byte = true ∨ (bitsOf entry).testBit byte = true →
          result.testBit byte = true := fun byte set => grows byte (by
        rw [Nat.testBit_or, Bool.or_eq_true]; exact set)
      refine ⟨fun byte set => bits byte (.inl set), ?_, fun single => ?_⟩
      · intro other member
        rcases List.mem_cons.mp member with rfl | member
        · refine ⟨ok.1.1, fun byte low high => ⟨bits byte (.inr ?_), and_free ok.1.2 low high⟩⟩
          rw [bitsOf_testBit]; exact decide_eq_true ⟨low, high⟩
        · exact all other member
      · obtain ⟨apart, fresh⟩ := once single
        have free := ok.2.resolve_left (by rw [single]; simp)
        refine ⟨List.pairwise_cons.mpr ⟨fun other member byte ⟨first, second⟩ => ?_, apart⟩, ?_⟩
        · have := fresh other member byte second.1 second.2
          rw [Nat.testBit_or, bitsOf_testBit, decide_eq_true first, Bool.or_true] at this
          cases this
        · intro other member byte low high
          rcases List.mem_cons.mp member with rfl | member
          · exact and_free free low high
          · have := fresh other member byte low high
            rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
            exact this.1

/-- An access covers a byte. -/
def Covers (entry : Nat × Nat) (byte : Nat) : Prop := entry.1 ≤ byte ∧ byte < entry.1 + entry.2

theorem markAll_spec {limit : Nat} {twice : Bool} : ∀ {all : List (List (Nat × Nat))}
    {others result : Nat}, markAll limit twice all others = some result →
    (∀ byte, others.testBit byte = true → result.testBit byte = true) ∧
    (∀ writes ∈ all, (∀ entry ∈ writes, inside limit entry = true ∧
        ∀ byte, Covers entry byte → result.testBit byte = true ∧ others.testBit byte = false) ∧
      (twice = false → writes.Pairwise Disjoint)) ∧
    all.Pairwise fun a b => ∀ x ∈ a, ∀ y ∈ b, Disjoint x y
  | [], _, _, found => by cases found; simp
  | writes :: rest, others, result, found => by
    rw [markAll] at found
    split at found
    · cases found
    · rename_i bitmap marked
      rw [force_eq] at found
      obtain ⟨-, here, once⟩ := mark_spec marked
      obtain ⟨grows, there, apart⟩ := markAll_spec found
      have keep (byte : Nat) (set : others.testBit byte = true ∨ bitmap.testBit byte = true) :
          result.testBit byte = true := grows byte (by
        rw [Nat.testBit_or, Bool.or_eq_true]; exact set)
      refine ⟨fun byte set => keep byte (.inl set), ?_, List.pairwise_cons.mpr ⟨?_, apart⟩⟩
      · intro other member
        rcases List.mem_cons.mp member with rfl | member
        · refine ⟨fun entry member => ⟨(here entry member).1, fun byte covers => ?_⟩,
            fun single => (once single).1⟩
          have := (here entry member).2 byte covers.1 covers.2
          exact ⟨keep byte (.inr this.1), this.2⟩
        · refine ⟨fun entry member' => ⟨((there other member).1 entry member').1,
              fun byte covers => ?_⟩,
            (there other member).2⟩
          have := ((there other member).1 entry member').2 byte covers
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
          exact ⟨this.1, this.2.1⟩
      · intro other member x mx y my byte ⟨coversX, coversY⟩
        have first := (here x mx).2 byte coversX.1 coversX.2
        have second := ((there other member).1 y my).2 byte coversY
        rw [Nat.testBit_or, first.1, Bool.or_true] at second
        cases second.2

end AMDGPU.Footprint
