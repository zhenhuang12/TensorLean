import AMDGPU.Reconstruct.SeparationSpec
import AMDGPU.Reconstruct.FootprintSound
import AMDGPU.Symbolic.MetaTheory.Linear

/-! The separation of global stores. -/

namespace AMDGPU.Separation

open Symbolic

/-! ### Tensors -/

theorem span_le (size : Nat) : ∀ axes, size ≤ span size axes
  | [] => Nat.le_refl _
  | axis :: axes => Nat.le_trans (Nat.le_add_left _ _) (span_le _ axes)

theorem offset_span : ∀ {size : Nat} {axes : List Axis} {xs : List Nat}, InRange axes xs →
    offset axes xs + size ≤ span size axes
  | size, [], [], _ => by simp [offset, span]
  | size, axis :: axes, x :: xs, inside => by
    have rest := offset_span (size := (axis.extent - 1) * axis.stride + size) inside.2
    have : axis.stride * x ≤ (axis.extent - 1) * axis.stride := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt inside.1)
    simp only [offset, span]; omega
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

/-- Two elements that share a byte are equal. -/
theorem index_unique : ∀ {size : Nat} {axes : List Axis} {xs ys : List Nat}, Nested size axes →
    InRange axes xs → InRange axes ys → offset axes xs < offset axes ys + size →
    offset axes ys < offset axes xs + size → xs = ys
  | _, [], [], [], _, _, _, _, _ => rfl
  | size, axis :: axes, x :: xs, y :: ys, nested, left, right, low, high => by
    simp only [offset] at low high
    have bound (z : Nat) (inside : z < axis.extent) : axis.stride * z ≤ (axis.extent - 1) * axis.stride := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt inside)
    have bx := bound x left.1
    have by' := bound y right.1
    obtain rfl := index_unique nested.2 left.2 right.2 (by omega) (by omega)
    rcases Nat.lt_trichotomy x y with less | rfl | less
    · have := Nat.mul_le_mul_left axis.stride (Nat.succ_le_of_lt less)
      have := nested.1
      rw [Nat.mul_succ] at *; omega
    · rfl
    · have := Nat.mul_le_mul_left axis.stride (Nat.succ_le_of_lt less)
      have := nested.1
      rw [Nat.mul_succ] at *; omega
  | _, _ :: _, [], _, _, h, _, _, _ => h.elim
  | _, _ :: _, _ :: _, [], _, _, h, _, _ => h.elim
  | _, [], _ :: _, _, _, h, _, _, _ => h.elim
  | _, [], [], _ :: _, _, _, h, _, _ => h.elim

theorem regions_expected : RegionsExpected := by
  intro ι stores regions place nested apart placed same i j a left b right byte inA inB
  obtain ⟨ra, foundA, insideA, sizeA, addressA⟩ := placed i a left
  obtain ⟨rb, foundB, insideB, sizeB, addressB⟩ := placed j b right
  have endA := offset_span (size := ra.size) insideA
  have endB := offset_span (size := rb.size) insideB
  unfold At at inA inB
  have number : (place i a).1 = (place j b).1 := by
    obtain ⟨boundA, atA⟩ := List.getElem?_eq_some_iff.mp foundA
    obtain ⟨boundB, atB⟩ := List.getElem?_eq_some_iff.mp foundB
    have ordered := List.pairwise_iff_getElem.mp apart
    rcases Nat.lt_trichotomy (place i a).1 (place j b).1 with less | equal | less
    · have := ordered _ _ boundA boundB less
      rw [atA, atB] at this
      simp only [Region.end] at this; omega
    · exact equal
    · have := ordered _ _ boundB boundA less
      rw [atA, atB] at this
      simp only [Region.end] at this; omega
  rw [number, foundB] at foundA
  cases foundA
  have digits := index_unique (nested ra (List.mem_of_getElem? foundB)) insideA insideB (by omega) (by omega)
  obtain ⟨writer, value⟩ := same i j a left b right (Prod.ext number digits)
  refine ⟨writer, ?_⟩
  simp only [byteOf, value, addressA, addressB, digits]

/-! ### Numbers of places -/

theorem fresh_sound : ∀ {keys : List Nat} {seen : Nat}, fresh keys seen = true →
    keys.Nodup ∧ ∀ key ∈ keys, seen.testBit key = false
  | [], _, _ => by simp
  | key :: keys, seen, passed => by
    unfold fresh at passed
    split at passed
    · cases passed
    · rename_i new
      obtain ⟨nodup, later⟩ := fresh_sound passed
      refine ⟨List.nodup_cons.mpr ⟨fun member => ?_, nodup⟩, fun other member => ?_⟩
      · have := later key member
        simp [Nat.testBit_or] at this
      · rcases List.mem_cons.mp member with rfl | member
        · exact new
        · have := later other member
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
          exact this.1

theorem mix_unique : ∀ {dims : List Dim} {xs ys : List Nat}, fits dims xs = true → fits dims ys = true →
    mix dims xs = mix dims ys → xs = ys
  | [], [], [], _, _, _ => rfl
  | dim :: dims, x :: xs, y :: ys, left, right, same => by
    simp only [fits, Bool.and_eq_true, Nat.blt_eq] at left right
    simp only [mix] at same
    have low := congrArg (· % dim.count) same
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt left.1, Nat.mod_eq_of_lt right.1] at low
    subst low
    have := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt left.1) (Nat.add_left_cancel same)
    rw [mix_unique left.2 right.2 this]
  | [], _ :: _, _, h, _, _ => by simp [fits] at h
  | [], [], _ :: _, _, h, _ => by simp [fits] at h
  | _ :: _, [], _, h, _, _ => by simp [fits] at h
  | _ :: _, _ :: _, [], _, h, _ => by simp [fits] at h

theorem key_unique {tensors : List Tensor} {a b : Nat × List Nat} {s t : Tensor}
    (foundA : tensors[a.1]? = some s) (foundB : tensors[b.1]? = some t)
    (fitsA : fits s.dims a.2 = true) (fitsB : fits t.dims b.2 = true)
    (same : key tensors a = key tensors b) : a = b := by
  obtain ⟨boundA, -⟩ := List.getElem?_eq_some_iff.mp foundA
  obtain ⟨boundB, -⟩ := List.getElem?_eq_some_iff.mp foundB
  simp only [key] at same
  have low := congrArg (· % tensors.length) same
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt boundA, Nat.mod_eq_of_lt boundB] at low
  rw [low] at foundA same
  rw [foundB] at foundA
  cases foundA
  have := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt boundA) (Nat.add_left_cancel same)
  simp only [foundB, Option.map_some, Option.getD_some] at this
  exact Prod.ext low (mix_unique fitsA fitsB this)

theorem mem_slots {waves count : Nat} (slot : Fin waves × Fin count × Fin 64) : slot ∈ slots waves count := by
  simp only [slots, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
  exact ⟨slot.1, slot.2.1, slot.2.2, rfl⟩

theorem fresh_complete : ∀ {keys : List Nat} {seen : Nat}, keys.Nodup →
    (∀ key ∈ keys, seen.testBit key = false) → fresh keys seen = true
  | [], _, _, _ => rfl
  | key :: keys, seen, nodup, free => by
    obtain ⟨new, nodup⟩ := List.nodup_cons.mp nodup
    rw [fresh, free key List.mem_cons_self]
    refine fresh_complete nodup fun other member => ?_
    rw [Nat.testBit_or, free other (List.mem_cons_of_mem _ member), Bool.false_or, Nat.testBit_two_pow]
    exact decide_eq_false fun same => new (same ▸ member)

theorem slots_nodup (waves count : Nat) : (slots waves count).Nodup := by
  have lanes (i : Fin waves) (n : Fin count) :
      ((List.finRange 64).map fun lane => (i, n, lane)).Nodup :=
    (List.nodup_finRange 64).map fun _ _ same => by simpa using same
  refine List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_flatMap.mpr ⟨fun n _ => lanes i n, ?_⟩, ?_⟩
  · refine (List.nodup_finRange count).imp fun {n m} different slot left right => ?_
    simp only [List.mem_map] at left right
    obtain ⟨⟨_, -, rfl⟩, ⟨_, -, same⟩⟩ := And.intro left right
    exact different (by simp_all)
  · refine (List.nodup_finRange waves).imp fun {i j} different slot left right => ?_
    simp only [List.mem_flatMap, List.mem_map] at left right
    obtain ⟨⟨_, -, _, -, rfl⟩, ⟨_, -, _, -, same⟩⟩ := And.intro left right
    exact different (by simp_all)

theorem pieceAt_fits {G : Graph} {uniform : Uniform} {depth : Nat} {tensors : List Tensor} {piece : Piece}
    {lane : Fin 64} {place : Nat × List Nat} (site : pieceAt G uniform depth tensors piece lane place = true) :
    ∃ tensor, tensors[place.1]? = some tensor ∧ fits tensor.dims place.2 = true := by
  unfold pieceAt at site
  simp only at site
  split at site
  · rename_i found
    split at site
    · simp only [Bool.and_eq_true] at site
      exact ⟨_, found, site.1.1.2⟩
    · cases site
  · cases site

theorem decision_expected : DecisionExpected := by
  intro waves G uniforms depth tensors events place mayStore
  have may (i : Fin waves) (n : Fin (globalPieces events).length) (lane : Fin 64) :
      (i, n, lane) ∈ (slots waves (globalPieces events).length).filter (fun slot =>
        !silent G (uniforms slot.1) depth (globalPieces events)[slot.2.1] slot.2.2) ↔ mayStore i n lane := by
    rw [List.mem_filter, Bool.not_eq_true']
    exact ⟨fun h => ⟨_, List.getElem?_eq_getElem n.isLt, h.2⟩, fun ⟨piece, found, loud⟩ => ⟨mem_slots _, by
      rw [List.getElem?_eq_getElem n.isLt] at found
      cases found
      exact loud⟩⟩
  have bound {i n lane} : mayStore i n lane → n < (globalPieces events).length :=
    fun ⟨_, found, _⟩ => (List.getElem?_eq_some_iff.mp found).1
  simp only [check, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨sites, passed⟩
    have unique := (fresh_sound passed).1
    refine ⟨fun i n lane stores => ?_, fun i j n m lane lane' left right same => ?_⟩
    · exact ⟨_, List.getElem?_eq_getElem (bound stores), sites _ ((may i ⟨n, bound stores⟩ lane).mpr stores)⟩
    · have equal := List.inj_on_of_nodup_map unique ((may i ⟨n, bound left⟩ lane).mpr left)
        ((may j ⟨m, bound right⟩ lane').mpr right) (congrArg (key tensors) same)
      simpa using equal
  · rintro ⟨sites, apart⟩
    have site (slot) (member : slot ∈ (slots waves (globalPieces events).length).filter (fun slot =>
        !silent G (uniforms slot.1) depth (globalPieces events)[slot.2.1] slot.2.2)) :
        pieceAt G (uniforms slot.1) depth tensors (globalPieces events)[slot.2.1] slot.2.2
          (place slot.1 slot.2.1 slot.2.2) = true := by
      obtain ⟨piece, found, passed⟩ := sites _ _ _ ((may slot.1 slot.2.1 slot.2.2).mp member)
      rw [List.getElem?_eq_getElem slot.2.1.isLt] at found
      cases found
      exact passed
    refine ⟨site, fresh_complete (List.Nodup.map_on (fun a left b right same => ?_)
      ((slots_nodup ..).filter _)) (by simp)⟩
    obtain ⟨_, foundA, fitsA⟩ := pieceAt_fits (site a left)
    obtain ⟨_, foundB, fitsB⟩ := pieceAt_fits (site b right)
    obtain ⟨wave, number, lane⟩ := apart _ _ _ _ _ _ ((may a.1 a.2.1 a.2.2).mp left) ((may b.1 b.2.1 b.2.2).mp right)
      (key_unique foundA foundB fitsA fitsB same)
    exact Prod.ext wave (Prod.ext (Fin.ext number) lane)

/-! ### Linear forms -/

/-- The indices determine the coordinates of the workgroup and the digits. -/
theorem indices_unique {f g : Nat → Word} : ∀ {dims : List Dim} {xs ys : List Nat},
    fits dims xs = true → fits dims ys = true → indices f dims xs = indices g dims ys →
    xs = ys ∧ ∀ dim ∈ dims, ∀ atom ∈ dim.group, f atom = g atom
  | [], [], [], _, _, _ => by simp
  | dim :: dims, x :: xs, y :: ys, left, right, same => by
    simp only [fits, Bool.and_eq_true, Nat.blt_eq] at left right
    simp only [indices, List.cons.injEq] at same
    obtain ⟨rfl, rest⟩ := indices_unique left.2 right.2 same.2
    cases coordinate : dim.group with
    | none =>
      have here := same.1
      simp only [coordinate, Option.elim_none, Nat.add_zero] at here
      refine ⟨by rw [here], fun other member atom found => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · rw [coordinate] at found; cases found
      · exact rest other member atom found
    | some atom =>
      have here := same.1
      simp only [coordinate, Option.elim_some] at here
      have low := congrArg (· % dim.count) here
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt left.1, Nat.mod_eq_of_lt right.1] at low
      subst low
      have equal := BitVec.eq_of_toNat_eq
        (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt left.1) (Nat.add_left_cancel here))
      refine ⟨rfl, fun other member atom' found => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · rw [coordinate] at found; cases found; exact equal
      · exact rest other member atom' found
  | [], _ :: _, _, h, _, _ => by simp [fits] at h
  | [], [], _ :: _, _, h, _ => by simp [fits] at h
  | _ :: _, [], _, h, _, _ => by simp [fits] at h
  | _ :: _, _ :: _, [], _, h, _ => by simp [fits] at h

theorem index_value (atoms : Nat → Word) (dim : Dim) (digit : Nat) : (dim.index digit).value atoms =
    BitVec.ofNat 32 (digit + dim.group.elim 0 fun atom => dim.count * (atoms atom).toNat) := by
  unfold Dim.index
  cases dim.group with
  | none => rfl
  | some atom =>
    simp only [Affine.value, List.foldr_cons, List.foldr_nil, Option.elim_some]
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]

theorem form_value {atoms : Nat → Word} {product : Nat → Nat → Option Nat}
    (products : ∀ a b c, product a b = some c → atoms a * atoms b = atoms c) :
    ∀ {dims : List Dim} {digits : List Nat} {x : Affine} {axes : List Axis},
      form product dims digits = some x →
      dims.map (fun dim => (dim.stride.value atoms).toNat) = axes.map (·.stride) →
      x.value atoms = BitVec.ofNat 32 (offset axes (indices atoms dims digits))
  | [], [], x, axes, h, strides => by cases h; cases axes <;> rfl
  | dim :: dims, digit :: digits, x, [], h, strides => by cases strides
  | dim :: dims, digit :: digits, x, axis :: axes, h, strides => by
    simp only [List.map_cons, List.cons.injEq] at strides
    obtain ⟨part, expanded, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, found, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Affine.value_add, Affine.value_expand products expanded, form_value products found strides.2,
      index_value]
    simp only [offset, indices]
    rw [BitVec.ofNat_add (axis.stride * _), BitVec.ofNat_mul axis.stride, ← strides.1, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h

theorem launch_uniform_expected : LaunchUniformExpected := by
  intro G env item scalars wf registers items
  have one (atom : Nat) : (⟨0, [(atom, 1)]⟩ : Affine).value (launchAtoms scalars env.global) =
      launchAtoms scalars env.global atom := by
    simp [Affine.value]
  have word : ∀ k < 256, launchAtoms scalars env.global k = if k < 128 then scalars k
      else env.global.read ((pair (scalars 0) (scalars 1)).toNat + 4 * (k - 128)) := fun k less => by
    unfold launchAtoms
    exact ite_eq_left (Nat.lt_trans less (by omega))
  refine ⟨items, fun id x found lane => ?_, fun a b c found => ?_⟩
  · unfold launchUniform at found
    dsimp only at found
    split at found
    · rename_i index here
      split at found
      · rename_i small
        cases found
        rw [Graph.value_of_get env wf here, one, word index (Nat.lt_trans small (by decide)), ite_eq_left small, ← registers index small]
        rfl
      · cases found
    · rename_i delta low high offset here
      split at found
      · rename_i test
        cases found
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at test
        obtain ⟨⟨⟨⟨first, second⟩, zero⟩, aligned⟩, small⟩ := test
        rw [Graph.value_of_get env wf here, one, word _ (by omega), ite_eq_right (by omega)]
        change env.global.read ((pair (G.value env low lane) (G.value env high lane)).toNat +
          (G.value env offset lane).toNat + delta) = _
        rw [Graph.isSgpr_value env wf first, Graph.isSgpr_value env wf second, (wf.consistent env).const zero,
          registers 0 (by decide), registers 1 (by decide)]
        refine congrArg env.global.read ?_
        rw [show (BitVec.ofNat 32 0).toNat = 0 from rfl]
        omega
      · cases found
    · cases found
  · simp only [launchUniform, launchProduct] at found
    split at found
    swap
    · cases found
    rename_i small
    cases found
    have order : min a b < 256 ∧ max a b < 256 := by omega
    have product : launchAtoms scalars env.global (2 ^ 16 + 256 * min a b + max a b) =
        launchAtoms scalars env.global (min a b) * launchAtoms scalars env.global (max a b) := by
      rw [word _ order.1, word _ order.2, launchAtoms, ite_eq_right (by omega),
        show (2 ^ 16 + 256 * min a b + max a b) / 256 % 256 = min a b by omega,
        show (2 ^ 16 + 256 * min a b + max a b) % 256 = max a b by omega]
    rw [product]
    rcases Nat.le_total a b with less | less
    · rw [Nat.min_eq_left less, Nat.max_eq_right less]
    · rw [Nat.min_eq_right less, Nat.max_eq_left less, BitVec.mul_comm]

/-! ### Stores of a run -/

/-- Every stored value comes from a lane and a piece. -/
theorem entry_piece {env : Env} {G : Graph} {op : SymOp} {entry : Stored}
    (member : entry ∈ entriesOf (op.denote env G) .global) : ∃ piece ∈ pieces op, ∃ lane : Fin 64,
      piece.address.space = .global ∧ (laneMask env G piece.maskLow piece.maskHigh)[lane] = true ∧
      piece.address.byte? env G piece.delta lane = some entry.address ∧
      entry = ⟨entry.address, piece.size, G.value env piece.data lane⟩ := by
  obtain ⟨⟨address, value⟩, stored, rfl⟩ := List.mem_map.mp member
  cases op with
  | store low high target data =>
    simp only [SymOp.denote, Pending.stores] at stored
    split at stored
    · rename_i space
      obtain ⟨lane, -, stored⟩ := List.mem_flatMap.mp stored
      split at stored
      · rename_i active
        obtain ⟨entry, inside, found⟩ := List.mem_filterMap.mp stored
        obtain ⟨place, here, same⟩ := Option.map_eq_some_iff.mp found
        cases same
        exact ⟨_, List.mem_map.mpr ⟨entry, inside, rfl⟩, lane, space, active, here, rfl⟩
      · cases stored
    · cases stored
  | nstore short low high target delta data =>
    simp only [SymOp.denote, Pending.stores] at stored
    split at stored
    · rename_i space
      obtain ⟨lane, -, stored⟩ := List.mem_filterMap.mp stored
      split at stored
      · rename_i active
        obtain ⟨place, here, same⟩ := Option.map_eq_some_iff.mp stored
        cases same
        exact ⟨_, List.mem_singleton.mpr rfl, lane, space, active, here, rfl⟩
      · cases stored
    · cases stored
  | _ => cases stored

theorem global_piece {Group : Type} {waves : Nat} {start : Machine Group waves} {G : Graph}
    {events : List Event} {g : Group} {i : Fin waves} {entry : Stored}
    (member : entry ∈ (Footprint.allStores start G events).global (g, i)) :
    Machine.Runs start g i ∧ ∃ (n : Fin (globalPieces events).length) (lane : Fin 64),
      let piece := (globalPieces events)[n]
      let env := storeEnv start G events g i
      (laneMask env G piece.maskLow piece.maskHigh)[lane] = true ∧
      piece.address.byte? env G piece.delta lane = some entry.address ∧
      entry = ⟨entry.address, piece.size, G.value env piece.data lane⟩ := by
  simp only [Footprint.allStores] at member
  split at member
  swap
  · cases member
  rename_i runs
  refine ⟨runs, ?_⟩
  obtain ⟨issued, inside, member⟩ := List.mem_flatMap.mp member
  obtain ⟨event, listed, found⟩ := List.mem_filterMap.mp inside
  have reached (op : SymOp) (same : issued.2 = op.denote (storeEnv start G events g i) G)
      (within : ∀ piece ∈ pieces op, piece ∈ events.flatMap fun
        | .access _ op | .update _ op | .readback _ op _ => pieces op
        | _ => []) : ∃ (n : Fin (globalPieces events).length) (lane : Fin 64),
      let piece := (globalPieces events)[n]
      let env := storeEnv start G events g i
      (laneMask env G piece.maskLow piece.maskHigh)[lane] = true ∧
      piece.address.byte? env G piece.delta lane = some entry.address ∧
      entry = ⟨entry.address, piece.size, G.value env piece.data lane⟩ := by
    rw [same] at member
    obtain ⟨piece, own, lane, space, active, address, value⟩ := entry_piece member
    have listed : piece ∈ globalPieces events := by
      refine List.mem_filter.mpr ⟨within piece own, ?_⟩
      cases here : piece.address with
      | lds => rw [here] at space; cases space
      | _ => rfl
    obtain ⟨n, bound, here⟩ := List.mem_iff_getElem.mp listed
    exact ⟨⟨n, bound⟩, lane, by simpa only [Fin.getElem_fin, here] using ⟨active, address, value⟩⟩
  cases event <;> simp only [Option.some.injEq, reduceCtorEq] at found
  all_goals
    subst found
    exact reached _ rfl fun piece own => List.mem_flatMap.mpr ⟨_, listed, own⟩

/-! ### The check -/

/-- A lane whose guard fails has no address. -/
theorem no_address {env : Env} {G : Graph} (wf : G.Wf) {piece : Piece} {lane : Fin 64} {offset : Id}
    {outside : Word} {address : Nat} (named : piece.offset? = some offset)
    (value : G.value env offset lane = outside) (absent : noAddress G piece outside = true)
    (stored : piece.address.byte? env G piece.delta lane = some address) : False := by
  unfold noAddress at absent
  split at absent
  swap
  · cases absent
  rename_i low high offset' records same
  split at absent
  swap
  · cases absent
  rename_i limit constant
  simp only [Piece.offset?, same, Option.some.injEq] at named
  subst named
  rw [same] at stored
  simp only [Address.byte?] at stored
  split at stored
  · rename_i less
    rw [value, (wf.consistent env).const constant] at less
    have := Nat.ble_eq.mp absent
    simp only [BitVec.toNat_ofNat] at less
    have := Nat.mod_le limit (2 ^ 32)
    omega
  · cases stored

theorem not_silent {env : Env} {G : Graph} (wf : G.Wf) {uniform : Uniform} {atoms : Nat → Word}
    (holds : uniform.Holds atoms G env) {depth : Nat} {piece : Piece} {lane : Fin 64} {address : Nat}
    (stored : piece.address.byte? env G piece.delta lane = some address) :
    silent G uniform depth piece lane = false := by
  cases quiet : silent G uniform depth piece lane with
  | false => rfl
  | true =>
    unfold silent at quiet
    split at quiet
    · rename_i masked found
      obtain ⟨offset, named, shape⟩ := Option.bind_eq_some_iff.mp found
      simp only [Bool.and_eq_true, beq_iff_eq] at quiet
      refine (no_address wf named ?_ quiet.2 stored).elim
      rw [G.masked_sound wf holds shape, Masked.value, quiet.1]
      rfl
    · cases quiet

/-- The address of a piece that the check accepts. -/
theorem piece_address {env : Env} {G : Graph} (wf : G.Wf) {uniform : Uniform} {atoms : Nat → Word}
    (holds : uniform.Holds atoms G env) {depth : Nat} {tensors : List Tensor} {piece : Piece} {lane : Fin 64}
    {place : Nat × List Nat} {tensor : Tensor} {region : Region} {address : Nat}
    (site : pieceAt G uniform depth tensors piece lane place = true)
    (found : tensors[place.1]? = some tensor) (size : region.size = tensor.size)
    (pointer : (pair (G.value env tensor.low lane) (G.value env tensor.high lane)).toNat = region.base)
    (strides : tensor.dims.map (fun dim => (dim.stride.value atoms).toNat) = region.axes.map (·.stride))
    (small : span region.size region.axes ≤ 2 ^ 32)
    (inside : (∀ low high offset records masked, piece.address = .buffer low high offset records →
      G.masked uniform depth lane offset = some masked → masked.guard.holds atoms = true) →
      InRange region.axes (indices atoms tensor.dims place.2))
    (stored : piece.address.byte? env G piece.delta lane = some address) :
    fits tensor.dims place.2 = true ∧ InRange region.axes (indices atoms tensor.dims place.2) ∧
      address = region.base + offset region.axes (indices atoms tensor.dims place.2) ∧
      piece.size = region.size := by
  unfold pieceAt at site
  simp only at site
  split at site
  swap
  · cases site
  rename_i low high base tensor' nodes found'
  rw [found] at found'
  cases found'
  split at site
  swap
  · cases site
  rename_i masked shape
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at site
  obtain ⟨⟨⟨⟨⟨⟨sameLow, sameHigh⟩, sameSize⟩, positive⟩, digits⟩, same⟩, guarded⟩ := site
  have offsetValue := G.masked_sound wf holds shape
  -- The guard holds, because the lane has an address.
  have enabled : masked.guard.holds atoms = true := by
    rcases guarded with always | outside
    · rw [always]; rfl
    · cases on : masked.guard.holds atoms with
      | true => rfl
      | false =>
        refine (no_address (offset := base) wf ?_ (offsetValue.trans ?_) outside stored).elim
        · unfold noAddress at outside
          split at outside
          · rename_i same'
            rw [same'] at nodes
            cases nodes
            simp only [Piece.offset?, same']
          · cases outside
        · simp only [Masked.value, on, Bool.false_eq_true, ite_false]
  have within := inside fun _ _ _ _ masked' same' shape' => by
    rw [same'] at nodes
    cases nodes
    rw [shape] at shape'
    cases shape'
    exact enabled
  refine ⟨digits, within, ?_, size ▸ sameSize⟩
  have total := offset_span (size := region.size) within
  obtain ⟨expected, formed, tidy⟩ := Option.map_eq_some_iff.mp same
  have word : masked.offset.value atoms + BitVec.ofNat 32 piece.delta = BitVec.ofNat 32
      (offset region.axes (indices atoms tensor.dims place.2)) := by
    rw [← form_value holds.product formed strides, ← Affine.value_tidy (atoms := atoms) expected, tidy,
      Affine.value_tidy, Affine.value_add]
    rfl
  rw [← sameLow, ← sameHigh] at pointer
  rw [Masked.value, enabled, ite_eq_left rfl] at offsetValue
  rw [← offsetValue] at word
  generalize offset region.axes (indices atoms tensor.dims place.2) = goal at *
  have wide : goal < 2 ^ 32 := by omega
  cases here : piece.address with
  | lds => rw [here] at nodes; cases nodes
  | buffer low' high' offset' records =>
    rw [here] at nodes stored
    cases nodes
    simp only [Address.byte?] at stored
    split at stored
    swap
    · cases stored
    rename_i less
    have below := (G.value env records lane).isLt
    have := congrArg BitVec.toNat word
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wide,
      Nat.add_mod_mod, Nat.mod_eq_of_lt (Nat.lt_trans less below)] at this
    simp only [Option.some.injEq] at stored
    omega
  | global low' high' offset' =>
    rw [here] at nodes stored
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at nodes
    obtain ⟨zero, rfl, rfl, rfl⟩ := nodes
    have := congrArg BitVec.toNat word
    rw [zero, show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wide] at this
    simp only [Address.byte?, Option.some.injEq] at stored
    omega

theorem check_expected : CheckExpected := by
  intro Group waves start G events uniforms depth tensors place atoms regions wf passed layout
  simp only [check, Bool.and_eq_true, List.all_eq_true] at passed
  obtain ⟨sites, passed⟩ := passed
  have unique := (fresh_sound passed).1
  generalize active_eq : ((slots waves (globalPieces events).length).filter fun slot =>
    !silent G (uniforms slot.1) depth (globalPieces events)[slot.2.1] slot.2.2) = active at *
  -- What the check says about one stored value.
  have located (g : Group) (i : Fin waves) (entry : Stored)
      (member : entry ∈ (Footprint.allStores start G events).global (g, i)) :
      ∃ (n : Fin (globalPieces events).length) (lane : Fin 64) (tensor : Tensor) (region : Region),
        (i, n, lane) ∈ active ∧ tensors[(place i n lane).1]? = some tensor ∧ regions[(place i n lane).1]? = some region ∧
        fits tensor.dims (place i n lane).2 = true ∧
        InRange region.axes (indices (atoms g) tensor.dims (place i n lane).2) ∧
        entry = ⟨region.base + offset region.axes (indices (atoms g) tensor.dims (place i n lane).2),
          region.size, G.value (storeEnv start G events g i) (globalPieces events)[n].data lane⟩ := by
    obtain ⟨runs, n, lane, enabled, address, value⟩ := global_piece member
    have listed : (i, n, lane) ∈ active := active_eq ▸ List.mem_filter.mpr ⟨mem_slots _, by
        rw [Bool.not_eq_true']
        exact not_silent wf (layout.uniform g i runs) address⟩
    have site := sites _ listed
    obtain ⟨tensor, found⟩ : ∃ tensor, tensors[(place i n lane).1]? = some tensor := by
      cases found : tensors[(place i n lane).1]? with
      | some tensor => exact ⟨tensor, rfl⟩
      | none =>
        unfold pieceAt at site
        simp only [found] at site
        split at site
        · rename_i same; cases same
        · cases site
    have bound := (List.getElem?_eq_some_iff.mp found).1
    have lengths := congrArg List.length layout.size
    simp only [List.length_map] at lengths
    obtain ⟨region, foundRegion⟩ : ∃ region, regions[(place i n lane).1]? = some region :=
      ⟨_, List.getElem?_eq_getElem (lengths ▸ bound)⟩
    have size : region.size = tensor.size := by
      have := congrArg (·[(place i n lane).1]?) layout.size
      simpa [foundRegion, found] using this
    obtain ⟨digits, inside, address, size⟩ := piece_address wf (layout.uniform g i runs) site found size
      (layout.base g i runs _ tensor region found foundRegion lane)
      (layout.strides g _ tensor region found foundRegion)
      (layout.nested region (List.mem_of_getElem? foundRegion)).2
      (layout.inside g i runs n _ (List.getElem?_eq_getElem n.isLt) lane tensor region found foundRegion enabled)
      address
    exact ⟨n, lane, tensor, region, listed, found, foundRegion, digits, inside, by rw [value, address, size]⟩
  classical
  -- The place of a stored value in the tensors.
  let spot (w : Group × Fin waves) (entry : Stored) : Nat × List Nat :=
    if member : entry ∈ (Footprint.allStores start G events).global w then
      let n := (located w.1 w.2 entry member).choose
      let lane := (located w.1 w.2 entry member).choose_spec.choose
      let tensor := (located w.1 w.2 entry member).choose_spec.choose_spec.choose
      ((place w.2 n lane).1, indices (atoms w.1) tensor.dims (place w.2 n lane).2)
    else (0, [])
  have spotted (w : Group × Fin waves) (entry : Stored)
      (member : entry ∈ (Footprint.allStores start G events).global w) :
      ∃ (n : Fin (globalPieces events).length) (lane : Fin 64) (tensor : Tensor) (region : Region),
        spot w entry = ((place w.2 n lane).1, indices (atoms w.1) tensor.dims (place w.2 n lane).2) ∧
        (w.2, n, lane) ∈ active ∧ tensors[(place w.2 n lane).1]? = some tensor ∧ regions[(place w.2 n lane).1]? = some region ∧
        fits tensor.dims (place w.2 n lane).2 = true ∧
        InRange region.axes (indices (atoms w.1) tensor.dims (place w.2 n lane).2) ∧
        entry = ⟨region.base + offset region.axes (indices (atoms w.1) tensor.dims (place w.2 n lane).2),
          region.size, G.value (storeEnv start G events w.1 w.2) (globalPieces events)[n].data lane⟩ := by
    have rest := (located w.1 w.2 entry member).choose_spec.choose_spec.choose_spec
    obtain ⟨region, facts⟩ := rest
    exact ⟨_, _, _, region, dite_eq_left member, facts⟩
  refine regions_expected _ _ regions spot (fun region member => (layout.nested region member).1) layout.apart ?_ ?_
  · intro w entry member
    obtain ⟨n, lane, tensor, region, equal, -, -, found, -, inside, value⟩ := spotted w entry member
    rw [equal]
    exact ⟨region, found, inside, by rw [value], by rw [value]⟩
  · intro v w a left b right same
    obtain ⟨n, lane, tensor, region, equalA, listedA, foundA, -, fitsA, -, valueA⟩ := spotted v a left
    obtain ⟨n', lane', tensor', region', equalB, listedB, foundB, -, fitsB, -, valueB⟩ := spotted w b right
    rw [equalA, equalB, Prod.mk.injEq] at same
    obtain ⟨number, digits⟩ := same
    have tensorsEqual : tensor = tensor' := by
      rw [number, foundB] at foundA; exact (Option.some.inj foundA).symm
    subst tensorsEqual
    obtain ⟨equal, coordinates⟩ := indices_unique fitsA fitsB digits
    have groups := layout.group v.1 w.1 tensor (List.mem_of_getElem? foundA) coordinates
    have slot := List.inj_on_of_nodup_map unique listedA listedB
      (congrArg (key tensors) (Prod.ext number equal))
    simp only [Prod.mk.injEq] at slot
    obtain ⟨wave, rfl, rfl⟩ := slot
    have writer : v = w := Prod.ext groups wave
    subst writer
    exact ⟨rfl, by rw [valueA, valueB]⟩

end AMDGPU.Separation
