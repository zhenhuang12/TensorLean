import AMDGPU.Reconstruct.SeparationSpec
import AMDGPU.Reconstruct.FootprintSound
import AMDGPU.Symbolic.MetaTheory.Linear
import AMDGPU.Symbolic.MetaTheory.WideGuard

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

/-- What `pieceAt` finds. -/
theorem pieceAt_elim {G : Graph} {product : Nat → Nat → Option Nat} {forms : Log (Option Wide)} {fuel : Nat}
    {tensors : List Tensor} {piece : Piece} {lane : Fin 64} {place : Nat × List Nat}
    (site : pieceAt G product forms fuel tensors piece lane place = true) :
    ∃ low high offset tensor element offsets, tensors[place.1]? = some tensor ∧
      (piece.address = .global low high offset ∧ piece.delta = 0 ∨
        ∃ records, piece.address = .buffer low high offset records) ∧
      (low, high) ∈ tensor.pointers ∧ piece.size = tensor.size ∧ 0 < piece.size ∧
      fits tensor.dims place.2 = true ∧ form product tensor.dims place.2 = some element ∧
      candidates G forms fuel lane offset = some offsets ∧
      ∀ x ∈ offsets, beyond G piece x = true ∨ element.tidy = (x.add ⟨piece.delta, []⟩).tidy := by
  unfold pieceAt at site
  simp only at site
  split at site
  swap
  · cases site
  rename_i low high offset tensor nodes found
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, List.contains_iff_mem] at site
  obtain ⟨⟨⟨⟨pointer, size⟩, positive⟩, digits⟩, values⟩ := site
  split at values
  swap
  · cases values
  rename_i tidied offsets formed listed
  obtain ⟨element, shaped, rfl⟩ := Option.map_eq_some_iff.mp formed
  refine ⟨low, high, offset, tensor, element, offsets, found, ?_, pointer, size, positive, digits, shaped, listed,
    fun x member => ?_⟩
  · cases here : piece.address with
    | lds => rw [here] at nodes; cases nodes
    | buffer low' high' offset' records => rw [here] at nodes; cases nodes; exact .inr ⟨_, rfl⟩
    | global low' high' offset' =>
      rw [here] at nodes
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at nodes
      obtain ⟨zero, rfl, rfl, rfl⟩ := nodes
      exact .inl ⟨rfl, zero⟩
  · simpa using List.all_eq_true.mp values x member

theorem pieceAt_fits {G : Graph} {product : Nat → Nat → Option Nat} {forms : Log (Option Wide)} {fuel : Nat}
    {tensors : List Tensor} {piece : Piece} {lane : Fin 64} {place : Nat × List Nat}
    (site : pieceAt G product forms fuel tensors piece lane place = true) :
    ∃ tensor, tensors[place.1]? = some tensor ∧ fits tensor.dims place.2 = true := by
  obtain ⟨_, _, _, tensor, _, _, found, -, -, -, -, digits, -⟩ := pieceAt_elim site
  exact ⟨tensor, found, digits⟩

theorem decision_expected : DecisionExpected := by
  intro waves G uniforms forms fuel tensors events place mayStore
  have may (i : Fin waves) (n : Fin (globalPieces events).length) (lane : Fin 64) :
      (i, n, lane) ∈ (slots waves (globalPieces events).length).filter (fun slot =>
        !silent G (forms slot.1) fuel (globalPieces events)[slot.2.1] slot.2.2) ↔ mayStore i n lane := by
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
        !silent G (forms slot.1) fuel (globalPieces events)[slot.2.1] slot.2.2)) :
        pieceAt G (uniforms slot.1).product (forms slot.1) fuel tensors (globalPieces events)[slot.2.1] slot.2.2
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
  intro G env item fixed names scalars named wf values registers calculated items
  generalize atoms_eq : launchAtoms scalars env.global named = atoms
  have single (atom : Nat) : (⟨0, [(atom, 1)]⟩ : Affine).value atoms = atoms atom := by
    simp [Affine.value]
  have word : ∀ k < 256, atoms k = if k < 128 then scalars k
      else if k < 240 then env.global.read ((pair (scalars 0) (scalars 1)).toNat + 4 * (k - 128))
      else named (k - 240) := fun k less => by
    rw [← atoms_eq]
    unfold launchAtoms
    exact ite_eq_left (Nat.lt_trans less (by omega))
  refine ⟨items, fun id x found lane => ?_, fun a b c found => ?_⟩
  · unfold launchUniform at found
    dsimp only at found
    split at found
    · rename_i index position
      split at found
      · rename_i small
        cases found
        obtain ⟨bound, same, -⟩ := List.findIdx?_eq_some_iff_getElem.mp position
        rw [single, word _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
        exact calculated index id (by rw [List.getElem?_eq_getElem bound, Nat.eq_of_beq_eq_true same]) lane
      · cases found
    split at found
    · rename_i index here
      split at found
      · rename_i known listed
        cases found
        have member : (index, known) ∈ fixed := by
          obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.mp listed
          simp
        rw [Graph.value_of_get env wf here]
        refine (values _ member).trans ?_
        simp [Affine.value]
      split at found
      · rename_i small
        cases found
        rw [Graph.value_of_get env wf here, single, word index (Nat.lt_trans small (by decide)), ite_eq_left small,
          ← registers index small]
        rfl
      · cases found
    · rename_i delta low high offset here
      split at found
      · rename_i test
        cases found
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at test
        obtain ⟨⟨⟨⟨first, second⟩, zero⟩, aligned⟩, small⟩ := test
        rw [Graph.value_of_get env wf here, single, word _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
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
    have product : atoms (2 ^ 16 + 256 * min a b + max a b) = atoms (min a b) * atoms (max a b) := by
      rw [word _ order.1, word _ order.2, ← atoms_eq, launchAtoms, ite_eq_right (by omega),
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

theorem run_piece {env : Env} {G : Graph} {events : List Event} {entry : Stored}
    (member : entry ∈ (operations env G events).flatMap fun issued => entriesOf issued.2 .global) :
    ∃ (n : Fin (globalPieces events).length) (lane : Fin 64),
      let piece := (globalPieces events)[n]
      (laneMask env G piece.maskLow piece.maskHigh)[lane] = true ∧
      piece.address.byte? env G piece.delta lane = some entry.address ∧
      entry = ⟨entry.address, piece.size, G.value env piece.data lane⟩ := by
  obtain ⟨issued, inside, member⟩ := List.mem_flatMap.mp member
  obtain ⟨event, listed, found⟩ := List.mem_filterMap.mp inside
  have reached (op : SymOp) (same : issued.2 = op.denote env G)
      (within : ∀ piece ∈ pieces op, piece ∈ events.flatMap fun
        | .access _ op | .update _ op | .readback _ op _ => pieces op
        | _ => []) : ∃ (n : Fin (globalPieces events).length) (lane : Fin 64),
      let piece := (globalPieces events)[n]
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
  exact ⟨runs, run_piece member⟩

/-! ### The check -/

section Candidates

attribute [local irreducible] Lanes.ones Lanes.full Lanes.ofWords Lanes.pack

/-- The form of a lane has the value of the lane. -/
theorem lane_form_value {atoms : Nat → Word} {x : Wide} {value : LaneWord} (stands : Wide.Stands atoms x value)
    (lane : Fin 64) : value lane = (laneForm x lane).value atoms := by
  obtain ⟨⟨words, terms⟩, constant, packed, each⟩ := stands
  rw [each]
  obtain ⟨c, t⟩ := x
  dsimp only at constant packed
  subst constant packed
  simp only [laneForm, Wide.Form.packed, List.map_map]
  clear each
  induction terms with
  | nil => simp [Wide.Form.sum, Affine.value, Lanes.read_expected words lane]
  | cons head rest ih =>
    rw [List.map_cons, Affine.value_cons, ← ih]
    simp only [Wide.Form.sum, List.foldr_cons, Function.comp, Lanes.read_expected head.2 lane, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [BitVec.add_assoc]

theorem truth_sound {G : Graph} {env : Env} {forms : Log (Option Wide)} {atoms : Nat → Word} (wf : G.Wf)
    (known : Wide.Known? atoms env G forms) : ∀ (fuel : Nat) (lane : Fin 64) (id : Id) (holds : Bool),
      truth G forms fuel lane id = some holds → (G.value env id lane != 0) = holds := by
  intro fuel
  induction fuel with
  | zero => intro lane id holds h; cases h
  | succ fuel ih =>
  intro lane id holds h
  unfold truth at h
  split at h
  · rename_i constant found
    cases h
    rw [Wide.constant_of_stands (known _ _ found), Lanes.read_expected]
    generalize G.value env id lane = word
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, ← BitVec.toNat_inj]
    exact Iff.rfl
  split at h
  · rename_i a found
    rw [Graph.value_of_get env wf found]
    have := ih _ _ _ h
    change (flag (G.value env a lane != 0) != 0) = _
    rw [this]
    cases holds <;> rfl
  · rename_i a b old found
    rw [Graph.value_of_get env wf found]
    have := ih _ _ _ h
    change (flag (G.value env old lane != 0) != 0) = _
    rw [this]
    cases holds <;> rfl
  · rename_i a b found
    rw [Graph.value_of_get env wf found]
    change ((G.value env a lane &&& G.value env b lane) != 0) = _
    split at h
    · rename_i first
      cases h
      rw [show G.value env a lane = 0 by simpa using ih _ _ _ first]; simp
    · rename_i second _
      cases h
      rw [show G.value env b lane = 0 by simpa using ih _ _ _ second]; simp
    · cases h
  · rename_i a b found
    rw [Graph.value_of_get env wf found]
    change ((G.value env a lane ||| G.value env b lane) != 0) = _
    split at h
    · rename_i first
      cases h
      have := ih _ _ _ first
      rw [bne_iff_ne] at this ⊢
      exact fun both => this (BitVec.or_eq_zero_iff.mp both).1
    · rename_i second _
      cases h
      have := ih _ _ _ second
      rw [bne_iff_ne] at this ⊢
      exact fun both => this (BitVec.or_eq_zero_iff.mp both).2
    · rename_i first second
      cases h
      rw [show G.value env a lane = 0 by simpa using ih _ _ _ first,
        show G.value env b lane = 0 by simpa using ih _ _ _ second]; rfl
    · cases h
  · rename_i low high found
    obtain ⟨⟨source, condition⟩, halved, h⟩ := Option.bind_eq_some_iff.mp h
    have inner := ih _ _ _ h
    have words := Graph.guardWord_sound (env := env) wf halved lane
    rw [Graph.value_of_get env wf found]
    change (flag (maskOf (G.value env low lane) (G.value env high lane))[lane] != 0) = _
    rw [laneBit_of_spread (holds := holds) (by
      rw [show (if lane.val < 32 then G.value env low lane else G.value env high lane) =
        G.value env (if lane.val < 32 then low else high) lane by split <;> rfl, words]
      cases holds
      · rw [ite_eq_left (by simpa using inner)]; rfl
      · rw [ite_eq_right (by simpa using inner)]; rfl)]
    cases holds <;> rfl
  · cases h

theorem candidates_sound {G : Graph} {env : Env} {forms : Log (Option Wide)} {atoms : Nat → Word} (wf : G.Wf)
    (known : Wide.Known? atoms env G forms) : ∀ (fuel : Nat) (lane : Fin 64) (id : Id) (list : List Affine),
      candidates G forms fuel lane id = some list → ∃ x ∈ list, G.value env id lane = x.value atoms := by
  intro fuel
  induction fuel with
  | zero => intro lane id list h; cases h
  | succ fuel ih =>
  intro lane id list h
  unfold candidates at h
  split at h
  · rename_i form found
    cases h
    exact ⟨_, List.mem_singleton.mpr rfl, lane_form_value (known _ _ found) lane⟩
  split at h
  swap
  · cases h
  rename_i condition a b found
  have value : G.value env id lane =
      if G.value env condition lane = 0 then G.value env b lane else G.value env a lane := by
    rw [Graph.value_of_get env wf found]; rfl
  rw [value]
  split at h
  · rename_i holds
    rw [ite_eq_right (by simpa using truth_sound wf known _ _ _ _ holds)]
    exact ih _ _ _ h
  · rename_i holds
    rw [ite_eq_left (by simpa using truth_sound wf known _ _ _ _ holds)]
    exact ih _ _ _ h
  · obtain ⟨first, left, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨second, right, rfl⟩ := Option.map_eq_some_iff.mp h
    split
    · obtain ⟨x, member, same⟩ := ih _ _ _ right
      exact ⟨x, List.mem_append_right _ member, same⟩
    · obtain ⟨x, member, same⟩ := ih _ _ _ left
      exact ⟨x, List.mem_append_left _ member, same⟩

theorem candidates_expected : CandidatesExpected := fun _ _ _ _ wf holds fuel lane id =>
  have known := Wide.wides_known wf holds
  ⟨truth_sound wf known fuel lane id, candidates_sound wf known fuel lane id⟩

/-- A lane whose offset is beyond the records has no address. -/
theorem no_address {env : Env} {G : Graph} (wf : G.Wf) {atoms : Nat → Word} {piece : Piece} {lane : Fin 64}
    {offset : Id} {x : Affine} {address : Nat}
    (named : ∀ low high target records, piece.address = .buffer low high target records → target = offset)
    (value : G.value env offset lane = x.value atoms) (absent : beyond G piece x = true)
    (stored : piece.address.byte? env G piece.delta lane = some address) : False := by
  unfold beyond at absent
  split at absent
  swap
  · cases absent
  rename_i low high target records constant same tidied
  split at absent
  swap
  · cases absent
  rename_i limit records'
  obtain rfl := named _ _ _ _ same
  rw [same] at stored
  simp only [Address.byte?] at stored
  split at stored
  · rename_i less
    rw [value, ← Affine.value_tidy, tidied, (wf.consistent env).const records'] at less
    have small : constant < 2 ^ 32 := by
      have same : x.tidy.constant = constant := congrArg Affine.constant tidied
      rw [← same]
      exact Nat.mod_lt _ (by decide)
    have := Nat.ble_eq.mp absent
    simp only [Affine.value, List.foldr_nil, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at less
    have := Nat.mod_le limit (2 ^ 32)
    omega
  · cases stored

theorem not_silent {env : Env} {G : Graph} (wf : G.Wf) {forms : Log (Option Wide)} {atoms : Nat → Word}
    (known : Wide.Known? atoms env G forms) {fuel : Nat} {piece : Piece} {lane : Fin 64} {address : Nat}
    (active : (laneMask env G piece.maskLow piece.maskHigh)[lane] = true)
    (stored : piece.address.byte? env G piece.delta lane = some address) :
    silent G forms fuel piece lane = false := by
  unfold silent
  rw [Bool.or_eq_false_iff]
  constructor
  · unfold disabled
    split
    · rename_i constant found
      rw [Bool.not_eq_false', Wide.constant_of_stands (known _ _ found), ]
      have bit : (G.value env (if lane.val < 32 then piece.maskLow else piece.maskHigh) 0).getLsbD (lane.val % 32) =
          true := by
        have := lane.isLt
        simp only [laneMask, maskOf, pair, Fin.getElem_fin, Vector.getElem_ofFn, BitVec.getLsbD_append] at active
        split at active
        · rename_i low
          rw [ite_eq_left low, Nat.mod_eq_of_lt low]; exact active
        · rename_i high
          rw [ite_eq_right high, show lane.val % 32 = lane.val - 32 by omega]; exact active
      have := Lanes.read_expected (G.value env (if lane.val < 32 then piece.maskLow else piece.maskHigh)) 0
      rw [show ((0 : Fin 64) : Nat) = 0 from rfl] at this
      rw [this]
      exact bit
    · rfl
  · split
    · rename_i offsets found
      obtain ⟨offset, named, listed⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨x, member, value⟩ := candidates_sound wf known _ _ _ _ listed
      cases all : offsets.all (beyond G piece) with
      | false => rfl
      | true =>
        refine (no_address wf (fun _ _ _ _ same => ?_) value (List.all_eq_true.mp all x member) stored).elim
        simpa only [Piece.offset?, same, Option.some.injEq] using named
    · rfl

/-- If one side of a selected offset is beyond the records, a lane that has an address took the other side. -/
theorem selected {G : Graph} {env : Env} {forms : Log (Option Wide)} {atoms : Nat → Word} (wf : G.Wf)
    (known : Wide.Known? atoms env G forms) {piece : Piece} {lane : Fin 64} {low high target records condition a b : Id}
    (named : piece.address = .buffer low high target records)
    (found : G.get target = some ⟨.lanes .select, [condition, a, b]⟩) {form : Wide}
    (other : (forms.get b).join = some form) (absent : beyond G piece (laneForm form lane) = true) {address : Nat}
    (stored : piece.address.byte? env G piece.delta lane = some address) : G.value env condition lane ≠ 0 := by
  intro zero
  refine no_address (offset := target) (atoms := atoms) wf (fun _ _ _ _ same => ?_) ?_ absent stored
  · rw [named] at same; cases same; rfl
  · rw [Graph.value_of_get env wf found]
    change (if G.value env condition lane = 0 then G.value env b lane else G.value env a lane) = _
    rw [ite_eq_left zero, lane_form_value (known _ _ other) lane]

/-- A guard with a comparison that holds in a lane. -/
theorem guard_less {atoms : Nat → Word} {on : Nat} {x y : Wide} {holds : Fin 64 → Bool}
    (stands : WideGuard.Stands atoms ⟨on, some (x, y)⟩ holds) {lane : Fin 64} (here : holds lane = true) :
    ((laneForm x lane).value atoms).slt ((laneForm y lane).value atoms) = true := by
  obtain ⟨_, -, a, b, left, right, each⟩ := stands
  rw [each, Bool.and_eq_true] at here
  rw [← lane_form_value left lane, ← lane_form_value right lane]
  exact here.2

end Candidates

/-- The address of a piece that the check accepts. -/
theorem piece_address {env : Env} {G : Graph} (wf : G.Wf) {forms : Log (Option Wide)} {atoms : Nat → Word}
    (known : Wide.Known? atoms env G forms) {product : Nat → Nat → Option Nat}
    (products : ∀ a b c, product a b = some c → atoms a * atoms b = atoms c)
    {fuel : Nat} {tensors : List Tensor} {piece : Piece} {lane : Fin 64}
    {place : Nat × List Nat} {tensor : Tensor} {region : Region} {address : Nat}
    (site : pieceAt G product forms fuel tensors piece lane place = true)
    (found : tensors[place.1]? = some tensor) (size : region.size = tensor.size)
    (pointers : ∀ pointer ∈ tensor.pointers,
      (pair (G.value env pointer.1 lane) (G.value env pointer.2 lane)).toNat = region.base)
    (strides : tensor.dims.map (fun dim => (dim.stride.value atoms).toNat) = region.axes.map (·.stride))
    (small : span region.size region.axes ≤ 2 ^ 32)
    (inside : InRange region.axes (indices atoms tensor.dims place.2))
    (stored : piece.address.byte? env G piece.delta lane = some address) :
    fits tensor.dims place.2 = true ∧
      address = region.base + offset region.axes (indices atoms tensor.dims place.2) ∧
      piece.size = region.size := by
  obtain ⟨low, high, target, tensor', element, offsets, found', shape, member, sameSize, positive, digits, formed,
    listed, each⟩ := pieceAt_elim site
  rw [found] at found'
  cases found'
  obtain ⟨x, chosen, offsetValue⟩ := candidates_sound wf known _ _ _ _ listed
  have pointer : (pair (G.value env low lane) (G.value env high lane)).toNat = region.base :=
    pointers (low, high) member
  have same : element.tidy = (x.add ⟨piece.delta, []⟩).tidy := by
    rcases each x chosen with absent | same
    · refine (no_address wf (fun _ _ _ _ here => ?_) offsetValue absent stored).elim
      rcases shape with ⟨global, -⟩ | ⟨records, buffer⟩
      · rw [global] at here; cases here
      · rw [buffer] at here; cases here; rfl
    · exact same
  refine ⟨digits, ?_, size ▸ sameSize⟩
  have total := offset_span (size := region.size) inside
  have word : x.value atoms + BitVec.ofNat 32 piece.delta = BitVec.ofNat 32
      (offset region.axes (indices atoms tensor.dims place.2)) := by
    rw [← form_value products formed strides, ← Affine.value_tidy (atoms := atoms) element, same,
      Affine.value_tidy, Affine.value_add]
    rfl
  rw [← offsetValue] at word
  generalize offset region.axes (indices atoms tensor.dims place.2) = goal at *
  have wide : goal < 2 ^ 32 := by omega
  rcases shape with ⟨global, zero⟩ | ⟨records, buffer⟩
  · rw [global] at stored
    have := congrArg BitVec.toNat word
    rw [zero, show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wide] at this
    simp only [Address.byte?, Option.some.injEq] at stored
    omega
  · rw [buffer] at stored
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

theorem offset_append : ∀ {axes outer : List Axis} {xs ys : List Nat}, xs.length = axes.length →
    offset (axes ++ outer) (xs ++ ys) = offset axes xs + offset outer ys
  | [], _, [], _, _ => by simp [offset]
  | axis :: axes, outer, x :: xs, ys, same => by
    simp only [List.cons_append, offset, offset_append (Nat.succ.inj same), Nat.add_assoc]
  | [], _, _ :: _, _, same => by cases same
  | _ :: _, _, [], _, same => by cases same

theorem inRange_left : ∀ {axes outer : List Axis} {xs ys : List Nat}, xs.length = axes.length →
    InRange (axes ++ outer) (xs ++ ys) → InRange axes xs
  | [], _, [], _, _, _ => trivial
  | _ :: _, _, _ :: _, _, same, inside => ⟨inside.1, inRange_left (Nat.succ.inj same) inside.2⟩
  | [], _, _ :: _, _, same, _ => by cases same
  | _ :: _, _, [], _, same, _ => by cases same

theorem indices_length {atoms : Nat → Word} : ∀ {dims : List Dim} {digits : List Nat}, fits dims digits = true →
    (indices atoms dims digits).length = dims.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, inside => by
    simp only [fits, Bool.and_eq_true] at inside
    simp only [indices, List.length_cons, indices_length inside.2]
  | [], _ :: _, h => by simp [fits] at h
  | _ :: _, [], h => by simp [fits] at h

/-- Every lane of a piece that stores gives a stored value. -/
theorem piece_entry {env : Env} {G : Graph} {op : SymOp} {piece : Piece} (own : piece ∈ pieces op) {lane : Fin 64} {address : Nat}
    (space : piece.address.space = .global) (active : (laneMask env G piece.maskLow piece.maskHigh)[lane] = true)
    (here : piece.address.byte? env G piece.delta lane = some address) :
    ⟨address, piece.size, G.value env piece.data lane⟩ ∈ entriesOf (op.denote env G) .global := by
  cases op with
  | store low high target data =>
    obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp own
    refine List.mem_map.mpr ⟨(address, G.value env entry.2 lane), ?_, rfl⟩
    simp only [SymOp.denote, Pending.stores]
    rw [ite_eq_left space]
    refine List.mem_flatMap.mpr ⟨lane, List.mem_finRange _, ?_⟩
    rw [ite_eq_left active]
    exact List.mem_filterMap.mpr ⟨entry, inside, by simp only at here; rw [here]; rfl⟩
  | nstore short low high target delta data =>
    obtain rfl := List.mem_singleton.mp own
    refine List.mem_map.mpr ⟨(address, G.value env data lane), ?_, rfl⟩
    simp only [SymOp.denote, Pending.stores]
    rw [ite_eq_left space]
    refine List.mem_filterMap.mpr ⟨lane, List.mem_finRange _, ?_⟩
    rw [ite_eq_left active]
    simp only at here
    rw [here]; rfl
  | _ => cases own

/-- The element that an enabled lane of a piece stores. -/
theorem run_address {waves : Nat} {runs : Fin waves → Prop} {env : Fin waves → Env} {G : Graph} {events : List Event}
    {sites : Sites waves} {atoms : Nat → Word} {outer : Nat → List Nat} {regions : List Region} (wf : G.Wf)
    (computed : ∀ i, G.wides (sites.uniforms i) = sites.forms i)
    (passed : check G sites.uniforms sites.forms sites.fuel sites.tensors events sites.place = true)
    (layout : RunLayout runs env G events sites.uniforms sites.tensors sites.place atoms outer regions) {i : Fin waves}
    (on : runs i) {n : Nat} {piece : Piece} {lane : Fin 64} {address : Nat} (listed : (globalPieces events)[n]? = some piece)
    (enabled : (laneMask (env i) G piece.maskLow piece.maskHigh)[lane] = true)
    (here : piece.address.byte? (env i) G piece.delta lane = some address) :
    ∃ tensor region, silent G (sites.forms i) sites.fuel piece lane = false ∧
      sites.tensors[(sites.place i n lane).1]? = some tensor ∧ regions[(sites.place i n lane).1]? = some region ∧
      fits tensor.dims (sites.place i n lane).2 = true ∧
      let element := indices atoms tensor.dims (sites.place i n lane).2 ++ outer (sites.place i n lane).1
      InRange region.axes element ∧ address = region.base + offset region.axes element ∧ piece.size = region.size := by
  have known : Wide.Known? atoms (env i) G (sites.forms i) := computed i ▸ Wide.wides_known wf (layout.uniform i on)
  have loud := not_silent (fuel := sites.fuel) wf known enabled here
  obtain ⟨_, found', site⟩ := ((decision_expected _ _ _ _ _ _ _ _).mp passed).1 i n lane ⟨_, listed, loud⟩
  cases listed.symm.trans found'
  obtain ⟨tensor, found, digits⟩ := pieceAt_fits site
  have lengths := congrArg List.length layout.size
  simp only [List.length_map] at lengths
  obtain ⟨region, foundRegion⟩ : ∃ region, regions[(sites.place i n lane).1]? = some region :=
    ⟨_, List.getElem?_eq_getElem (lengths ▸ (List.getElem?_eq_some_iff.mp found).1)⟩
  have size : region.size = tensor.size := by
    have := congrArg (·[(sites.place i n lane).1]?) layout.size
    simpa [foundRegion, found] using this
  have inside := layout.inside i on n _ listed lane tensor region found foundRegion enabled ⟨_, here⟩
  obtain ⟨strides, small⟩ := layout.strides _ tensor region found foundRegion
  have long : (indices atoms tensor.dims (sites.place i n lane).2).length = (region.axes.take tensor.dims.length).length := by
    rw [indices_length digits]; simpa using congrArg List.length strides
  have split : region.axes = region.axes.take tensor.dims.length ++ region.axes.drop tensor.dims.length :=
    (List.take_append_drop _ _).symm
  have inner := inside
  rw [split] at inner
  -- The part of the tensor to which the pointer leads.
  obtain ⟨-, address, size⟩ := piece_address
    (region := ⟨region.base + offset (region.axes.drop tensor.dims.length) (outer (sites.place i n lane).1),
      region.size, region.axes.take tensor.dims.length⟩)
    wf known (layout.uniform i on).product site found size
    (fun pointer member => layout.base i on _ tensor region found foundRegion pointer member lane)
    strides small (inRange_left long inner) here
  refine ⟨tensor, region, loud, found, foundRegion, digits, inside, ?_, size⟩
  have whole := offset_append (outer := region.axes.drop tensor.dims.length) (ys := outer (sites.place i n lane).1) long
  rw [← split] at whole
  rw [address, whole]
  dsimp only
  omega

theorem mem_piece {env : Env} {G : Graph} {events : List Event} {piece : Piece} (listed : piece ∈ globalPieces events)
    {lane : Fin 64} {address : Nat} (active : (laneMask env G piece.maskLow piece.maskHigh)[lane] = true)
    (here : piece.address.byte? env G piece.delta lane = some address) :
    ⟨address, piece.size, G.value env piece.data lane⟩ ∈ (operations env G events).flatMap fun entry =>
      entriesOf entry.2 .global := by
  obtain ⟨listed, space⟩ := List.mem_filter.mp listed
  have space : piece.address.space = .global := by
    cases here : piece.address with
    | lds => rw [here] at space; cases space
    | _ => rfl
  obtain ⟨event, member, own⟩ := List.mem_flatMap.mp listed
  refine List.mem_flatMap.mpr ?_
  cases event with
  | access interval op | update interval op | readback interval op =>
    refine ⟨(env.start + interval, op.denote env G), ?_, piece_entry own space active here⟩
    unfold operations
    exact List.mem_filterMap.mpr ⟨_, member, rfl⟩
  | _ => cases own

theorem run_element_expected : RunElementExpected := by
  intro waves runs env G events sites atoms outer regions wf computed passed layout i on entry
  rw [runStores, ite_eq_left on]
  constructor
  · intro member
    obtain ⟨n, lane, enabled, address, value⟩ := run_piece member
    have listed : (globalPieces events)[n.val]? = some (globalPieces events)[n] := List.getElem?_eq_getElem n.isLt
    obtain ⟨tensor, region, -, found, foundRegion, -, inside, same, size⟩ :=
      run_address wf computed passed layout on listed enabled address
    exact ⟨n, _, lane, tensor, region, listed, enabled, by rw [address]; rfl, found, foundRegion, inside,
      value.trans (by rw [same, size])⟩
  · rintro ⟨n, piece, lane, tensor, region, listed, enabled, some, found, foundRegion, inside, rfl⟩
    obtain ⟨address, here⟩ := Option.isSome_iff_exists.mp some
    obtain ⟨_, _, -, found', foundRegion', -, -, same, size⟩ := run_address wf computed passed layout on listed enabled here
    cases found.symm.trans found'
    cases foundRegion.symm.trans foundRegion'
    have := mem_piece (List.mem_of_getElem? listed) enabled here
    rw [same, size] at this
    exact this

theorem runs_expected : RunsExpected := by
  intro Key waves runs env G events sites atoms outer regions wf computed passed layout nested apart distinct
  have parts (k : Key) := (decision_expected _ _ _ _ _ _ _ _).mp (passed k)
  let stored (k : Key) (i : Fin waves) (entry : Stored) (n : Nat) (lane : Fin 64) (tensor : Tensor) (region : Region) :
      Prop :=
    let index := indices (atoms k) tensor.dims ((sites k).place i n lane).2 ++ outer k ((sites k).place i n lane).1
    (∃ piece, (globalPieces (events k))[n]? = some piece ∧
      silent (G k) ((sites k).forms i) (sites k).fuel piece lane = false ∧
      entry = ⟨region.base + offset region.axes index, region.size, (G k).value (env k i) piece.data lane⟩) ∧
    (sites k).tensors[((sites k).place i n lane).1]? = some tensor ∧
    regions[((sites k).place i n lane).1]? = some region ∧ fits tensor.dims ((sites k).place i n lane).2 = true ∧
    InRange region.axes index
  -- What the check says about one stored value.
  have located (w : Key × Fin waves) (entry : Stored)
      (member : entry ∈ runStores (runs w.1 w.2) (env w.1 w.2) (G w.1) (events w.1)) :
      ∃ n lane tensor region, stored w.1 w.2 entry n lane tensor region := by
    obtain ⟨k, i⟩ := w
    simp only [runStores] at member
    split at member
    swap
    · cases member
    rename_i on
    obtain ⟨n, lane, enabled, address, value⟩ := run_piece member
    have listed : (globalPieces (events k))[n.val]? = some (globalPieces (events k))[n] := List.getElem?_eq_getElem n.isLt
    obtain ⟨tensor, region, loud, found, foundRegion, digits, inside, same, size⟩ :=
      run_address (wf k i on) (computed k) (passed k) (layout k) on listed enabled address
    exact ⟨n, lane, tensor, region, ⟨_, listed, loud, value.trans (by rw [same, size])⟩, found, foundRegion, digits, inside⟩
  constructor
  swap
  · intro k i entry member
    obtain ⟨n, lane, tensor, region, ⟨_, -, -, rfl⟩, -, found, -, inside⟩ := located (k, i) entry member
    have := offset_span (size := region.size) inside
    refine ⟨region, List.mem_of_getElem? found, Nat.le_add_right _ _, ?_⟩
    dsimp only [Region.end] at this ⊢
    omega
  classical
  -- The place of a stored value in the tensors.
  let spot (w : Key × Fin waves) (entry : Stored) : Nat × List Nat :=
    if member : entry ∈ runStores (runs w.1 w.2) (env w.1 w.2) (G w.1) (events w.1) then
      let n := (located w entry member).choose
      let lane := (located w entry member).choose_spec.choose
      let tensor := (located w entry member).choose_spec.choose_spec.choose
      (((sites w.1).place w.2 n lane).1, indices (atoms w.1) tensor.dims ((sites w.1).place w.2 n lane).2 ++
        outer w.1 ((sites w.1).place w.2 n lane).1)
    else (0, [])
  have spotted (w : Key × Fin waves) (entry : Stored)
      (member : entry ∈ runStores (runs w.1 w.2) (env w.1 w.2) (G w.1) (events w.1)) :
      ∃ n lane tensor region, stored w.1 w.2 entry n lane tensor region ∧
        spot w entry = (((sites w.1).place w.2 n lane).1,
          indices (atoms w.1) tensor.dims ((sites w.1).place w.2 n lane).2 ++
            outer w.1 ((sites w.1).place w.2 n lane).1) := by
    obtain ⟨region, facts⟩ := (located w entry member).choose_spec.choose_spec.choose_spec
    exact ⟨_, _, _, region, facts, dite_eq_left member⟩
  refine regions_expected _ _ regions spot nested apart ?_ ?_
  · intro w entry member
    obtain ⟨n, lane, tensor, region, ⟨⟨_, -, -, value⟩, -, found, -, inside⟩, equal⟩ := spotted w entry member
    rw [equal]
    exact ⟨region, found, inside, by rw [value], by rw [value]⟩
  · intro v w a left b right same
    obtain ⟨n, lane, tensor, region, ⟨⟨piece, pieceA, loudA, valueA⟩, foundA, regionA, fitsA, -⟩, equalA⟩ :=
      spotted v a left
    obtain ⟨n', lane', tensor', region', ⟨⟨piece', pieceB, loudB, valueB⟩, foundB, regionB, fitsB, -⟩, equalB⟩ :=
      spotted w b right
    rw [equalA, equalB, Prod.mk.injEq] at same
    obtain ⟨number, digits⟩ := same
    obtain ⟨shape, coordinates⟩ := distinct v.1 w.1 _ tensor tensor' ⟨v.2, n, lane, piece, pieceA, loudA, rfl⟩
      ⟨w.2, n', lane', piece', pieceB, loudB, number.symm⟩ foundA (number ▸ foundB)
    rw [shape] at fitsA digits
    obtain ⟨digits, outside⟩ := List.append_inj digits ((indices_length fitsA).trans (indices_length fitsB).symm)
    obtain ⟨equal, same⟩ := indices_unique fitsA fitsB digits
    have together : v.1 = w.1 := coordinates (shape ▸ same) (number ▸ outside)
    obtain ⟨g, i⟩ := v
    obtain ⟨h, j⟩ := w
    dsimp only at together
    subst together
    obtain ⟨rfl, rfl, rfl⟩ := (parts g).2 i j n n' lane lane' ⟨_, pieceA, loudA⟩ ⟨_, pieceB, loudB⟩
      (Prod.ext number equal)
    cases pieceA.symm.trans pieceB
    cases foundA.symm.trans foundB
    cases regionA.symm.trans regionB
    exact ⟨rfl, by rw [valueA, valueB]⟩

theorem routes_expected : RoutesExpected := by
  intro Group waves start take sites atoms regions G wf computed passed layout placed dims groups
  have all := (runs_expected Group waves (Machine.Runs start)
    (fun g => storeEnv start (G g) (take g).events g) G (fun g => (take g).events) sites atoms (fun _ _ => []) regions
    wf computed passed (fun g => ?_) (fun region member => (placed.nested region member).1) placed.apart ?_).1
  · exact all
  · have whole (n : Nat) (tensor : Tensor) (region : Region) (found : (sites g).tensors[n]? = some tensor)
        (foundRegion : regions[n]? = some region) : region.axes.length = tensor.dims.length := by
      simpa using (congrArg List.length ((layout g).strides n tensor region found foundRegion)).symm
    refine ⟨(layout g).uniform, (layout g).size, ?_, ?_, ?_⟩
    · intro i on n tensor region found foundRegion pointer member lane
      rw [(layout g).base i on n tensor region found foundRegion pointer member lane,
        List.drop_eq_nil_of_le (Nat.le_of_eq (whole n tensor region found foundRegion))]
      rfl
    · intro n tensor region found foundRegion
      rw [List.take_of_length_le (Nat.le_of_eq (whole n tensor region found foundRegion))]
      exact ⟨(layout g).strides n tensor region found foundRegion,
        (placed.nested region (List.mem_of_getElem? foundRegion)).2⟩
    · intro i on n piece listed lane tensor region found foundRegion enabled address
      rw [List.append_nil]
      exact (layout g).inside i on n piece listed lane tensor region found foundRegion enabled address
  · intro g h number tensor tensor' _ _ found found'
    refine ⟨?_, fun same _ => groups g h tensor (List.mem_of_getElem? found) same⟩
    have := congrArg (·[number]?) (dims g h)
    rw [List.getElem?_map, List.getElem?_map, found, found'] at this
    exact Option.some.inj this

theorem check_expected : CheckExpected := by
  intro Group waves start G events uniforms forms fuel tensors place atoms regions wf computed passed layout
  exact routes_expected Group waves start
    (fun _ => ⟨[], [], [], { regs := { SymRegs.launch [] with graph := G }, pc := 0 }, events, fun _ => [], []⟩)
    (fun _ => ⟨uniforms, forms, fuel, tensors, place⟩) atoms regions (fun _ _ _ => wf) (fun _ => computed)
    (fun _ => passed) layout.each layout.placed (fun _ _ => rfl) layout.group

end AMDGPU.Separation
