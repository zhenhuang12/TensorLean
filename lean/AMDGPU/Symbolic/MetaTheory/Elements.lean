import AMDGPU.Symbolic.Elements
import AMDGPU.Symbolic.MetaTheory.Heads
import AMDGPU.Symbolic.MetaTheory.RowAccess

/-! The places that `Graph.locate` finds are the addresses of the elements. -/

namespace AMDGPU.Symbolic

open Lanes Separation Wide

attribute [local irreducible] ones full ofWords pack

variable {scalars : SReg → Word} {global : Memory} {named : Nat → Word} {atoms : Nat → Word} {G : Graph} {env : Env}
  {forms : Log (Option Wide)} {at_ : Coordinates} {place : Elements} {buffers : List RowTensor}

namespace Elements

def digitAt (place : Elements) (lane : Fin 64) : Nat := Lanes.lane place.digit lane
def columnAt (place : Elements) (lane : Fin 64) : Nat := Lanes.lane place.column lane

/-- The number of the row that decides about an access. -/
def rowAt (place : Elements) (atoms : Nat → Word) (lane : Fin 64) : Nat :=
  64 * (atoms place.block).toNat + place.digitAt lane

/-- The offset of a lane in bytes. -/
def total (place : Elements) (at_ : Coordinates) (atoms : Nat → Word) (lane : Fin 64) : Nat :=
  place.buffer.unit * ((atoms at_.batch).toNat * (atoms place.buffer.batch).toNat +
    (atoms at_.head).toNat * (atoms place.buffer.head).toNat +
    match place.buffer.row with
      | some stride => place.rowAt atoms lane * (atoms stride).toNat
      | none => 64 * (atoms place.block).toNat) + place.columnAt lane

theorem packed_words {number : Nat} (h : (⟨number, []⟩ : Wide).packed = true) :
    ∃ words : LaneWord, number = ofWords words ∧ ∀ lane : Fin 64, Lanes.lane number lane = (words lane).toNat := by
  obtain ⟨form, same, -⟩ := packed_form h
  exact ⟨form.constant, same, fun lane => by rw [show number = _ from same]; exact read_expected form.constant lane⟩

theorem termOf_stands {x : Wide} {value coefficient : LaneWord} (atom : Nat) (stands : Stands atoms x value) :
    Stands atoms (termOf atom (ofWords coefficient) x) fun lane => value lane + coefficient lane * atoms atom := by
  obtain ⟨terms, inserted, sums⟩ := insert_form (atoms := atoms) atom coefficient []
  refine add_stands stands ⟨⟨fun _ => 0, terms⟩, zero_words, inserted, fun lane => ?_⟩
  rw [sums]
  simp [Form.sum]

theorem small_words {number : Nat} (small : number < 2 ^ 32) :
    number * ones = ofWords fun _ => BitVec.ofNat 32 number := by
  rw [← each_words, Nat.mod_eq_of_lt small]

theorem product_value (eq : launchAtoms scalars global named = atoms) {a b : Nat} (first : a < 256) (second : b < 256) :
    atoms (product a b) = atoms a * atoms b := by
  subst eq
  have found : launchProduct a b = some (product a b) := by
    unfold product launchProduct
    rw [ite_eq_left ⟨first, second⟩]; rfl
  exact (launch_product a b _ found).symm

theorem offset_stands (eq : launchAtoms scalars global named = atoms) (valid : place.valid at_ = true) :
    Stands atoms (place.offset at_) fun lane => BitVec.ofNat 32 (place.total at_ atoms lane) := by
  unfold Elements.valid at valid
  simp only [Bool.and_eq_true, Nat.blt_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨batch, head⟩, block⟩, batchStride⟩, headStride⟩, unit⟩, row⟩, digits⟩, columns⟩ := valid
  obtain ⟨digit, digitWords, digitAt⟩ := packed_words digits
  obtain ⟨column, columnWords, columnAt⟩ := packed_words columns
  have number (value : Word) : BitVec.ofNat 32 value.toNat = value := by simp
  have start : Stands atoms ⟨place.column, []⟩ column := columnWords ▸ constant_stands column
  have unitWords := small_words (number := place.buffer.unit) (by omega)
  have blockWords := small_words (number := 64 * place.buffer.unit) (by omega)
  have first := termOf_stands (atoms := atoms) (product at_.batch place.buffer.batch)
    (coefficient := fun _ => BitVec.ofNat 32 place.buffer.unit)
      (termOf_stands (product at_.head place.buffer.head) (coefficient := fun _ => BitVec.ofNat 32 place.buffer.unit) start)
  rw [product_value eq batch batchStride, product_value eq head headStride] at first
  unfold Elements.offset total rowAt Elements.digitAt Elements.columnAt
  dsimp only
  rw [unitWords, blockWords]
  cases stride : place.buffer.row with
  | none =>
    refine (termOf_stands place.block first).congr fun lane => ?_
    dsimp only
    rw [columnAt lane]
    simp only [BitVec.ofNat_add, BitVec.ofNat_mul, number]
    ring
  | some stride' =>
    rw [stride] at row
    have row : stride' < 256 := Nat.blt_eq.mp row
    dsimp only
    rw [digitWords, mul_words]
    have all := termOf_stands (product place.block stride')
      (coefficient := fun _ => BitVec.ofNat 32 (64 * place.buffer.unit)) (termOf_stands stride'
        (coefficient := fun lane => digit lane * BitVec.ofNat 32 place.buffer.unit) first)
    rw [product_value eq block row] at all
    refine all.congr fun lane => ?_
    rw [← digitWords, digitAt lane, columnAt lane]
    simp only [BitVec.ofNat_add, BitVec.ofNat_mul, number]
    ring

end Elements

/-- What a place says about an access, in words. -/
theorem Graph.locate_sound (wf : G.Wf) (known : Known? atoms env G forms)
    (eq : launchAtoms scalars global named = atoms) {address : Address} {deltas : List Nat}
    (h : G.locate forms at_ buffers address deltas = some place) :
    place.buffer ∈ buffers ∧ place.inside deltas = true ∧ address.space = .global ∧
      ∀ lane delta, address.byte? env G delta lane =
        if (BitVec.ofNat 32 (place.rowAt atoms lane)).slt (atoms place.buffer.rows) = true ∧
            (BitVec.ofNat 32 (place.total at_ atoms lane)).toNat + delta < 2147483646 then
          some ((pair (atoms place.buffer.low) (atoms place.buffer.high)).toNat +
            (BitVec.ofNat 32 (place.total at_ atoms lane)).toNat + delta)
        else none := by
  unfold Graph.locate at h
  obtain ⟨access, found, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨buffer, chosen, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨row, limit, offset, rowStands, limitStands, offsetStands, space, byte⟩ := G.rowAccess_sound wf known found
  have member := List.mem_of_find?_eq_some chosen
  have pointers := List.find?_some chosen
  simp only [Bool.and_eq_true, beq_iff_eq] at pointers
  split at h
  swap
  · cases h
  rename_i digit block rows rowForm
  dsimp only at h
  generalize placed : (⟨buffer, block, digit, access.offset.constant⟩ : Elements) = candidate at h
  cases test : (rows.beq (64 * ones) && (access.limit == Wide.same ⟨0, [(buffer.rows, 1)]⟩ &&
      ((2147483646).beq access.records && (access.offset == candidate.offset at_ &&
        (candidate.valid at_ && candidate.inside deltas))))) with
  | false => rw [test] at h; cases h
  | true =>
  rw [test] at h
  cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  obtain ⟨rowsOk, limitOk, records, offsetOk, valid, inside⟩ := test
  have rowsOk := Nat.eq_of_beq_eq_true rowsOk
  have records := Nat.eq_of_beq_eq_true records
  subst placed
  refine ⟨member, inside, space, fun lane delta => ?_⟩
  have digits : (⟨digit, []⟩ : Wide).packed = true := by
    unfold Elements.valid at valid
    simp only [Bool.and_eq_true] at valid
    exact valid.1.2
  obtain ⟨words, digitWords, digitAt⟩ := Elements.packed_words digits
  have rowValue : row lane = BitVec.ofNat 32 ((⟨buffer, block, digit, access.offset.constant⟩ : Elements).rowAt atoms lane) := by
    have known : Stands atoms access.row fun lane => BitVec.ofNat 32 64 * atoms block + words lane := by
      rw [rowForm, rowsOk, digitWords, Elements.small_words (by decide)]
      exact ⟨⟨words, [(block, fun _ => BitVec.ofNat 32 64)]⟩, rfl, rfl, fun lane => by simp [Form.sum]⟩
    rw [rowStands.unique known]
    unfold Elements.rowAt Elements.digitAt
    dsimp only
    rw [digitAt lane, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_eq]
  have limitValue : limit lane = atoms buffer.rows := by
    rw [limitStands.unique (limitOk ▸ same_stands _)]
    exact Heads.atom_value _
  have placed := Elements.offset_stands eq valid
  rw [← offsetOk] at placed
  have offsetValue := congrFun (offsetStands.unique placed) lane
  have pointer {id : Id} {atom : Nat} (form : (forms.get id).join = some (Wide.same ⟨0, [(atom, 1)]⟩)) :
      G.value env id lane = atoms atom := by
    rw [(known _ _ form).unique (same_stands _)]
    exact Heads.atom_value _
  rw [byte lane delta, ← records, rowValue, limitValue, offsetValue, pointer pointers.1, pointer pointers.2]

/-- What is known of a tensor in one workgroup. The compiler assumes that strides and lengths are multiples of 16,
and the storage of a tensor has at most `extent` bytes. -/
structure RowTensor.Holds (tensor : RowTensor) (at_ : Coordinates) (atoms : Nat → Word) (extent : Nat) : Prop where
  small : extent < 2 ^ 31
  rows : (atoms tensor.rows).toNat < 2 ^ 31 ∧ (atoms tensor.rows).toNat % 16 = 0
  batch : (atoms tensor.batch).toNat % 16 = 0
  head : (atoms tensor.head).toNat % 16 = 0
  row : ∀ stride ∈ tensor.row, (atoms stride).toNat % 16 = 0
  fits : 0 < (atoms tensor.rows).toNat →
    tensor.unit * ((atoms at_.batch).toNat * (atoms tensor.batch).toNat +
      (atoms at_.head).toNat * (atoms tensor.head).toNat +
      match tensor.row with
        | some stride => ((atoms tensor.rows).toNat - 1) * (atoms stride).toNat
        | none => (atoms tensor.rows).toNat) + (if tensor.row.isSome then tensor.width else 0) ≤ extent

theorem word_slt {a b : Nat} {word : Word} (first : a < 2 ^ 31) (second : word.toNat = b) (small : b < 2 ^ 31) :
    (BitVec.ofNat 32 a).slt word = true ↔ a < b := by
  rw [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega),
    BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), second]
  omega

/-- An access reads or writes elements of its tensor in the lanes whose row the tensor has, and nothing elsewhere. -/
theorem Graph.locate_element (wf : G.Wf) (known : Known? atoms env G forms)
    (eq : launchAtoms scalars global named = atoms) {address : Address} {deltas : List Nat}
    (h : G.locate forms at_ buffers address deltas = some place) {extent : Nat}
    (tensor : place.buffer.Holds at_ atoms extent) (lane : Fin 64) (few : place.rowAt atoms lane < 2 ^ 31)
    {delta : Nat} (member : delta ∈ deltas) :
    (place.rowAt atoms lane < (atoms place.buffer.rows).toNat → address.byte? env G delta lane =
        some ((pair (atoms place.buffer.low) (atoms place.buffer.high)).toNat + place.total at_ atoms lane + delta) ∧
      place.total at_ atoms lane + delta + 4 ≤ extent ∧ (place.total at_ atoms lane + delta) % 4 = 0) ∧
    ((atoms place.buffer.rows).toNat ≤ place.rowAt atoms lane → address.byte? env G delta lane = none) := by
  obtain ⟨-, inside, -, byte⟩ := G.locate_sound wf known eq h
  have here := List.all_eq_true.mp inside lane (List.mem_range.mpr lane.isLt)
  simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at here
  obtain ⟨digit, here⟩ := here
  obtain ⟨multiple, column⟩ := here delta member
  have multiple := Nat.eq_of_beq_eq_true multiple
  have compare := word_slt few rfl tensor.rows.1
  rw [byte lane delta]
  simp only [compare]
  constructor
  · intro below
    have fits := tensor.fits (by omega)
    have bounds : place.total at_ atoms lane + delta + 4 ≤ extent ∧ (place.total at_ atoms lane + delta) % 4 = 0 := by
      obtain ⟨batch, batchEq⟩ := Nat.dvd_of_mod_eq_zero tensor.batch
      obtain ⟨head, headEq⟩ := Nat.dvd_of_mod_eq_zero tensor.head
      have rowsMultiple := tensor.rows.2
      have rowMultiple := tensor.row
      unfold Elements.total Elements.rowAt Elements.digitAt Elements.columnAt at *
      generalize Lanes.lane place.digit lane = digits at *
      generalize Lanes.lane place.column lane = columns at *
      generalize (atoms place.buffer.rows).toNat = rows at *
      generalize (atoms place.block).toNat = block at *
      cases stride : place.buffer.row with
      | none =>
        rw [stride] at column fits
        simp only [Bool.and_eq_true, Nat.ble_eq, Option.isSome_none, Bool.false_eq_true, ite_false] at column fits ⊢
        have last : 64 * block + (digits / 16 + 1) * 16 ≤ rows := by omega
        have scaled := Nat.mul_le_mul_left place.buffer.unit last
        constructor
        · have order : (digits / 16 + 1) * 16 * place.buffer.unit = place.buffer.unit * ((digits / 16 + 1) * 16) :=
            Nat.mul_comm _ _
          rw [order] at column
          rw [Nat.mul_add] at fits scaled ⊢
          omega
        · rw [batchEq, headEq, Nat.add_assoc, Nat.add_mod, multiple]
          have : place.buffer.unit * ((atoms at_.batch).toNat * (16 * batch) + (atoms at_.head).toNat * (16 * head) +
              64 * block) = 4 * (place.buffer.unit * ((atoms at_.batch).toNat * (4 * batch) +
                (atoms at_.head).toNat * (4 * head) + 16 * block)) := by ring
          rw [this, Nat.mul_mod_right]
      | some step =>
        rw [stride] at column fits
        simp only [Nat.ble_eq, Option.isSome_some, ite_true] at column fits ⊢
        obtain ⟨steps, stepEq⟩ := Nat.dvd_of_mod_eq_zero (rowMultiple step stride)
        have last := Nat.mul_le_mul_right (atoms step).toNat (show 64 * block + digits ≤ rows - 1 by omega)
        have scaled := Nat.mul_le_mul_left place.buffer.unit last
        constructor
        · rw [Nat.mul_add] at fits ⊢
          omega
        · rw [batchEq, headEq, stepEq, Nat.add_assoc, Nat.add_mod, multiple]
          have : place.buffer.unit * ((atoms at_.batch).toNat * (16 * batch) + (atoms at_.head).toNat * (16 * head) +
              (64 * block + digits) * (16 * steps)) = 4 * (place.buffer.unit * ((atoms at_.batch).toNat * (4 * batch) +
                (atoms at_.head).toNat * (4 * head) + (64 * block + digits) * (4 * steps))) := by ring
          rw [this, Nat.mul_mod_right]
    refine ⟨?_, bounds⟩
    have small := tensor.small
    have same : (BitVec.ofNat 32 (place.total at_ atoms lane)).toNat = place.total at_ atoms lane := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [same, ite_eq_left ⟨below, by omega⟩]
  · intro above
    exact ite_eq_right fun both => absurd both.1 (Nat.not_lt.mpr above)

end AMDGPU.Symbolic
