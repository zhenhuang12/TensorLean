import AMDGPU.AITER.AttnFwdShared.Addresses

/-! Which bytes of global memory the run reads and writes. -/

namespace AMDGPU.AITER.AttnFwdShared

open Symbolic Lowering AMDGPU.AITER.AttnFwd Run

/-- One of the four bf16 tensors: the offsets of its pointer and strides in the kernarg segment, and the
atoms of its forms. -/
structure Tensor (L : Dispatch) (heads B limit z base oz oh om head rows batch : ℕ) : Prop where
  headAtom : atoms L z head = L.kernarg.read oh
  rowAtom : atoms L z rows = L.kernarg.read om
  batchAtom : atoms L z batch = BitVec.ofNat 32 z * L.kernarg.read oz
  nonneg : 0 ≤ stride L oz ∧ 0 ≤ stride L oh ∧ 0 ≤ stride L om
  small : Small L heads B limit oz oh om
  low : pointer L base < 2 ^ 48
  divides : 16 ∣ pointer L base ∧ 16 ∣ stride L oz ∧ 16 ∣ stride L oh ∧ 16 ∣ stride L om

variable {share : Sharing} {L : Dispatch} {before : Memory} {heads B x y z i limit queries keys : ℕ} {divide : Bool} {env : Env}
  {input : Input share queries keys B} {G : Graph}

theorem isMasked_value (wf : G.Wf) {index id : ℕ} (ok : isMasked G index id = true) (lane : Fin 64) :
    G.value env id lane = env.regs.sgpr index &&& 65535 := by
  unfold isMasked at ok
  split at ok
  · rename_i a mask found
    rw [Bool.and_eq_true] at ok
    obtain ⟨first, second⟩ := ok
    split at second
    · rename_i value constant
      rw [Graph.value_of_get env wf found]
      change G.value env a lane &&& G.value env mask lane = _
      rw [Graph.isSgpr_value env wf first, (wf.consistent env).const constant, Nat.eq_of_beq_eq_true second]
      rfl
    · cases second
  · cases ok

theorem isRecords_value (wf : G.Wf) {id : ℕ} (ok : isRecords G id = true) (lane : Fin 64) :
    (G.value env id lane).toNat = 2147483646 := by
  unfold isRecords at ok
  split at ok
  · rename_i value constant
    rw [(wf.consistent env).const constant, Nat.eq_of_beq_eq_true ok]
    rfl
  · cases ok

/-- The base address of a buffer. -/
theorem base_value (wf : G.Wf) (ready : Ready L before x y z i env) {k low high : ℕ} (inside : k + 1 < 14)
    (small : pointer L (4 * k) < 2 ^ 48) (first : G.isSgpr (2 + k) low = true)
    (second : isMasked G (2 + k + 1) high = true) (lane : Fin 64) :
    (pair (G.value env low lane) (G.value env high lane)).toNat = pointer L (4 * k) := by
  have upper : env.regs.sgpr (2 + k + 1) = L.kernarg.read (4 * k + 4) := ready.args (k + 1) inside
  rw [Graph.isSgpr_value env wf first, isMasked_value wf second, ready.args k (Nat.lt_of_succ_lt inside), upper]
  exact pointer_pair small

/-- The address of word `j` of a lane whose offset is a row form, as an element of the tensor. -/
theorem Tensor.byte {base oz oh om head rows batch : ℕ} (t : Tensor L heads B limit z base oz oh om head rows batch)
    (wf : G.Wf) (inside : z < B) (zSmall : z < 2 ^ 32) (among : x < heads) {low high offset records row column j : ℕ}
    {lane : Fin 64} (rowSmall : row < limit) (columnSmall : column + 2 * j + 2 ≤ 128) (even : column % 2 = 0)
    (based : (pair (G.value env low lane) (G.value env high lane)).toNat = pointer L base)
    (limited : isRecords G records = true)
    (form : G.value env offset lane = (rowForm 2 head rows batch x row column).value (atoms L z)) :
    ∃ byte, (Symbolic.Address.buffer low high offset records).byte? env G (4 * j) lane = some byte ∧
      (byte : ℤ) = cell L base oz oh om z row x (column + 2 * j : ℕ) ∧ byte % 4 = 0 := by
  obtain ⟨value, bound⟩ := rowForm_value (column := column) t.headAtom t.rowAtom t.batchAtom t.nonneg.1
    t.nonneg.2.1 t.nonneg.2.2 t.small inside zSmall among rowSmall (by omega)
  have below : (G.value env offset lane).toNat + 4 * j < (G.value env records lane).toNat := by
    rw [isRecords_value wf limited, form]
    zify
    rw [value]
    push_cast
    have : (column : ℤ) + 2 * j + 2 ≤ 128 := by exact_mod_cast columnSmall
    linarith
  refine ⟨_, by rw [Symbolic.Address.byte?, ite_eq_left below], ?_, ?_⟩
  · push_cast
    rw [based, form, value, cell]
    push_cast
    ring
  · obtain ⟨d0, d1, d2, d3⟩ := t.divides
    obtain ⟨a, ha⟩ := d1.mul_left (z : ℤ)
    obtain ⟨b, hb⟩ := d2.mul_left (x : ℤ)
    obtain ⟨c, hc⟩ := d3.mul_left (row : ℤ)
    rw [based, form]
    have : (((rowForm 2 head rows batch x row column).value (atoms L z)).toNat : ℤ) =
        (16 * a + 16 * b + 16 * c + column) * 2 := by rw [value, ha, hb, hc]
    omega

theorem cell_next (base oz oh om : ℕ) (b r h : ℤ) (d : ℕ) :
    cell L base oz oh om b r h (d + 1 : ℕ) = cell L base oz oh om b r h d + 2 := by
  simp only [cell]
  push_cast
  ring

theorem atoms_eq (L : Dispatch) (z : ℕ) :
    atoms L z 3 = L.kernarg.read 44 ∧ atoms L z 4 = L.kernarg.read 48 ∧
    atoms L z 22 = BitVec.ofNat 32 z * L.kernarg.read 40 ∧
    atoms L z 6 = L.kernarg.read 56 ∧ atoms L z 7 = L.kernarg.read 60 ∧
    atoms L z 25 = BitVec.ofNat 32 z * L.kernarg.read 52 ∧
    atoms L z 9 = L.kernarg.read 68 ∧ atoms L z 10 = L.kernarg.read 72 ∧
    atoms L z 28 = BitVec.ofNat 32 z * L.kernarg.read 64 ∧
    atoms L z 12 = L.kernarg.read 80 ∧ atoms L z 13 = L.kernarg.read 84 ∧
    atoms L z 31 = BitVec.ofNat 32 z * L.kernarg.read 76 := by
  simp [atoms, atomBase, strides]

section

variable (launch : Launched L before queries keys B input) (place : Placement L before share queries keys divide B)

include launch place

theorem tensorQ : Tensor L 2 B queries z 0 40 44 48 3 4 22 :=
  ⟨(atoms_eq L z).1, (atoms_eq L z).2.1, (atoms_eq L z).2.2.1,
    ⟨launch.nonneg _ (by decide), launch.nonneg _ (by decide), launch.nonneg _ (by decide)⟩, launch.smallQ,
    launch.pointers _ (by decide), place.pointers _ (by decide), place.strides _ (by decide),
    place.strides _ (by decide), place.strides _ (by decide)⟩

theorem tensorK : Tensor L share.keyHeads B keys z 8 52 56 60 6 7 25 :=
  ⟨(atoms_eq L z).2.2.2.1, (atoms_eq L z).2.2.2.2.1, (atoms_eq L z).2.2.2.2.2.1,
    ⟨launch.nonneg _ (by decide), launch.nonneg _ (by decide), launch.nonneg _ (by decide)⟩, launch.smallK,
    launch.pointers _ (by decide), place.pointers _ (by decide), place.strides _ (by decide),
    place.strides _ (by decide), place.strides _ (by decide)⟩

theorem tensorV : Tensor L share.keyHeads B keys z 16 64 68 72 9 10 28 :=
  ⟨(atoms_eq L z).2.2.2.2.2.2.1, (atoms_eq L z).2.2.2.2.2.2.2.1, (atoms_eq L z).2.2.2.2.2.2.2.2.1,
    ⟨launch.nonneg _ (by decide), launch.nonneg _ (by decide), launch.nonneg _ (by decide)⟩, launch.smallV,
    launch.pointers _ (by decide), place.pointers _ (by decide), place.strides _ (by decide),
    place.strides _ (by decide), place.strides _ (by decide)⟩

theorem tensorO : Tensor L 2 B queries z 32 76 80 84 12 13 31 :=
  ⟨(atoms_eq L z).2.2.2.2.2.2.2.2.2.1, (atoms_eq L z).2.2.2.2.2.2.2.2.2.2.1, (atoms_eq L z).2.2.2.2.2.2.2.2.2.2.2,
    ⟨launch.nonneg _ (by decide), launch.nonneg _ (by decide), launch.nonneg _ (by decide)⟩, launch.smallO,
    launch.pointers _ (by decide), place.pointers _ (by decide), place.strides _ (by decide),
    place.strides _ (by decide), place.strides _ (by decide)⟩

end

/-- The forms hold for both heads. -/
theorem forms_value {waves : ℕ} {run : Run} {code : Code} (facts : run.Facts code share.group queries keys y)
    (kernarg : L.KernargIn abi before) (two : x < 2) (four : waves = 4) {i : Fin waves}
    (ready : Ready L before x y z i env) {id : ℕ} {form : ℕ → ℕ → Affine}
    (listed : (id, form) ∈ run.forms share.group queries keys y x) (lane : Fin 64) :
    run.graph.value env id lane = (form i lane).value (atoms L z) := by
  subst four
  exact Forms.value facts.ends.wf (facts.forms x two) (known_holds kernarg ready) listed lane

theorem mem_offsets {α : Type} {list : List α} {f : α → ℕ} {offset : ℕ} (listed : (list.any fun a => offset.beq (f a)) = true) :
    ∃ (k : ℕ) (a : α), list[k]? = some a ∧ offset = f a := by
  obtain ⟨a, member, same⟩ := List.any_eq_true.mp listed
  obtain ⟨k, inside, rfl⟩ := List.mem_iff_getElem.mp member
  exact ⟨k, _, List.getElem?_eq_getElem inside, Nat.eq_of_beq_eq_true same⟩

theorem mem_zipIdx {α : Type} {list : List α} {k : ℕ} {a : α} (found : list[k]? = some a) : (a, k) ∈ list.zipIdx := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp found
  exact List.mem_iff_getElem.mpr ⟨k, by simpa using inside, by simp⟩

/-! ### Loads -/

theorem mem_deltas {deltas : List ℕ}
    (listed : (deltas.all fun delta => (List.range 4).any fun j => delta.beq (4 * j)) = true) {delta : ℕ}
    (member : delta ∈ deltas) : ∃ j < 4, delta = 4 * j := by
  obtain ⟨j, small, same⟩ := List.any_eq_true.mp (List.all_eq_true.mp listed delta member)
  exact ⟨j, List.mem_range.mp small, Nat.eq_of_beq_eq_true same⟩

/-- A checked tensor load is safe where its cells may be read and are not stored. A lane whose row the tensor
does not have loads nothing. -/
theorem tensor_load_safe (wf : G.Wf) {Group : Type} {stores : Stores Group 4} {access : Access} {g : Group} {i : Fin 4}
    {k0 oz oh om head rows batch first : ℕ} {offsets : List Id} {place : ℕ → ℕ → ℕ → ℕ}
    (t : Tensor L heads B limit z (4 * k0) oz oh om head rows batch)
    {group : ℕ} (ready : Ready L before group y z i env) (inside : z < B) (zSmall : z < 2 ^ 32) (among : x < heads)
    (kSmall : k0 + 1 < 14)
    (form : ∀ k id, offsets[k]? = some id → ∀ lane : Fin 64,
      G.value env id lane = (loadForm place limit first head rows batch x k i lane).value (atoms L z))
    (free : ∀ (row column byte : ℕ) (_ : row < limit) (_ : column + 1 < 128),
      (byte : ℤ) = cell L (4 * k0) oz oh om z row x column →
      (∀ k < 4, access.readable (byte + k)) ∧ ∀ w, ∀ entry ∈ stores.global w, ∀ k < 4, ¬At entry (byte + k))
    {event : Event} (ok : loadOk G (2 + k0) offsets event = true) : event.Safe stores access g env G := by
  unfold loadOk at ok
  split at ok
  · rename_i interval dst mask mask' low high offset records deltas
    simp only [Bool.and_eq_true] at ok
    obtain ⟨low', high', limited, chosen, spaced⟩ := ok
    obtain ⟨k, _, found, rfl⟩ := mem_offsets chosen
    refine vload_safe fun lane delta member byte at_ => ?_
    obtain ⟨j, jSmall, rfl⟩ := mem_deltas spaced member
    have value := form k _ found lane
    unfold loadForm at value
    dsimp only at value
    split at value
    · rename_i row
      obtain ⟨byte', here, address, aligned⟩ := t.byte (j := j) (column := 8 * (lane.val % 16)) wf inside zSmall among (blt_iff.mp row) (by omega) (by omega)
        (base_value wf ready kSmall t.low low' high' lane) limited value
      rw [here] at at_
      cases at_
      exact ⟨aligned, free _ _ byte (blt_iff.mp row) (by omega) address⟩
    · have away : ¬(G.value env offset lane).toNat + 4 * j < (G.value env records lane).toNat := by
        rw [isRecords_value wf limited, value, outside_value]
        omega
      rw [Symbolic.Address.byte?, ite_eq_right away] at at_
      cases at_
  · cases ok

theorem argument_safe {Group : Type} {stores : Stores Group 4} {access : Access} {g : Group} {G : Graph}
    (wf : G.Wf) (based : (pair (env.regs.sgpr 0) (env.regs.sgpr 1)).toNat = L.kernargBase)
    (aligned : L.kernargBase % 4 = 0)
    (free : ∀ byte < 168, access.readable (L.kernargBase + byte) ∧
      ∀ w, ∀ entry ∈ stores.global w, ¬At entry (L.kernargBase + byte))
    {event : Event} (ok : argumentOk G event = true) : event.Safe stores access g env G := by
  unfold argumentOk at ok
  split at ok
  · rename_i interval dst low high delta count
    simp only [Bool.and_eq_true] at ok
    obtain ⟨first, second, multiple, below⟩ := ok
    have multiple := Nat.eq_of_beq_eq_true multiple
    have below := Nat.ble_eq.mp below
    have each : ∀ entry ∈ ((SymOp.sload dst low high delta count).denote env G).reads,
        ∃ k < count, entry = (.global, L.kernargBase + (delta + 4 * k)) := by
      intro entry member
      simp only [SymOp.denote, Pending.reads, List.map_map, List.mem_map, List.mem_range] at member
      obtain ⟨k, small, rfl⟩ := member
      refine ⟨k, small, ?_⟩
      simp only [Function.comp, Graph.isSgpr_value env wf first, Graph.isSgpr_value env wf second, based]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro entry member
      obtain ⟨k, small, rfl⟩ := each entry member
      refine ⟨show (L.kernargBase + (delta + 4 * k)) % 4 = 0 by omega, fun n less => ?_⟩
      have less : n < 4 := less
      rw [Nat.add_assoc]
      exact (free _ (by omega)).1
    · intro entry member
      cases member
    · intro entry member
      cases member
    · intro entry member
      obtain ⟨k, small, rfl⟩ := each entry member
      intro w stored listed n less
      have less : n < 4 := less
      rw [Nat.add_assoc]
      exact (free _ (by omega)).2 w stored listed
  · cases ok

end AMDGPU.AITER.AttnFwdShared
