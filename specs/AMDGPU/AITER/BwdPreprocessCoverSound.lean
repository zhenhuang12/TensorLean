import AMDGPU.AITER.BwdPreprocessAddressesSound
import AMDGPU.AITER.BwdPreprocessCover
import AMDGPU.Symbolic.MetaTheory.Checked
import AMDGPU.Symbolic.MetaTheory.WideGuard

/-!
What an accepted wave of `BwdPreprocessCover` says about a launch: each lane loads the elements of the
row and stores the `Delta` entry that `lanePlace` names if that row is active, and lies outside the
buffers otherwise.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses.Shape

open Symbolic Symbolic.Checked Shared Lanes Wide

attribute [local irreducible] ones full ofWords pack

variable {s : Shape} {l : Launch} {g : Ids}

/-! ### The forms of the source -/

theorem pairAtom_value {a b : Nat} (first : a < 200) (second : b < 200) :
    s.atoms l g (pairAtom a b) = s.atoms l g a * s.atoms l g b :=
  (atoms_product a b _ (by unfold product; rw [ite_eq_left ⟨first, second⟩]; rfl)).symm

/-- A form whose numbers are given has the value of its sum. -/
theorem explicit_stands {atoms : Nat → Word} (constant : LaneWord) (terms : List (Nat × LaneWord))
    {x : Wide} (first : x.constant = ofWords constant) (second : x.terms = Form.packed terms)
    {value : LaneWord} (same : ∀ lane, value lane = Form.sum atoms terms lane + constant lane) :
    Wide.Stands atoms x value := ⟨⟨constant, terms⟩, first, second, same⟩

theorem each_eq (value : Nat) : each value = ofWords fun _ => BitVec.ofNat 32 value := each_words value

theorem twice_eq (words : LaneWord) : twice (ofWords words) = ofWords fun lane => words lane + words lane :=
  add_words words words

theorem word_number (word : Word) : BitVec.ofNat 32 word.toNat = word := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The number of row `m` of the workgroup within the sequence. -/
theorem row_number (m : Word) : BitVec.ofNat 32 (g.x * s.preBlock + m.toNat) =
    BitVec.ofNat 32 g.x * BitVec.ofNat 32 s.preBlock + m := by
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, word_number]

theorem group_value (axis : Nat) (small : axis < 10) :
    s.atoms l g (group axis) = BitVec.ofNat 32 (g.get axis) := by
  unfold atoms base group
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem wideRow_stands (m : LaneWord) : Wide.Stands (s.atoms l g) (s.wideRow (ofWords m)) fun lane =>
    BitVec.ofNat 32 (g.x * s.preBlock + (m lane).toNat) := by
  refine explicit_stands m [(group 0, fun _ => BitVec.ofNat 32 s.preBlock)] rfl ?_ fun lane => ?_
  · unfold wideRow Form.packed; rw [each_eq]; rfl
  · rw [row_number]
    change _ = BitVec.ofNat 32 s.preBlock * s.atoms l g (group 0) + 0 + m lane
    rw [group_value 0 (by omega)]
    change _ = BitVec.ofNat 32 s.preBlock * BitVec.ofNat 32 g.x + 0 + m lane
    ring

theorem wideCount_stands (small : s.longest < 100) :
    Wide.Stands (s.atoms l g) s.wideCount fun _ => s.rowCount l g := by
  have minus : (0xffffffff : Word) = -1 := by decide
  unfold wideCount rowCount
  split
  · refine explicit_stands (fun _ => 0) [(qStart, fun _ => 0xffffffff), (qEnd, fun _ => 1)]
      zero_words ?_ fun lane => ?_
    · unfold Form.packed; rw [List.map_cons, List.map_cons, ← full_words, ← ones_words]; rfl
    · change _ = 0xffffffff * _ + (1 * _ + 0) + 0
      rw [minus]; ring
  · unfold given
    split
    · exact explicit_stands (fun _ => 1) [] ones_words rfl fun lane => (BitVec.zero_add _).symm
    · refine explicit_stands (fun _ => 0) [(s.longest, fun _ => 1)] zero_words ?_ fun lane => ?_
      · unfold Form.packed; rw [List.map_cons, ← ones_words]; rfl
      · change _ = 1 * s.atoms l g s.longest + 0 + 0
        rw [argument_atom small]; ring

theorem wideInput_stands {first : Nat} (small : first + 2 < 100) (m d : LaneWord) :
    Wide.Stands (s.atoms l g) (s.wideInput first (ofWords m) (ofWords d)) fun lane =>
      2 * s.inputIndex l g first (m lane).toNat (d lane).toNat := by
  have two : BitVec.ofNat 32 2 = (2 : Word) := rfl
  have products : ∀ axis delta : Nat, axis < 10 → delta < 3 →
      s.atoms l g (pairAtom (group axis) (first + delta)) =
        BitVec.ofNat 32 (g.get axis) * s.word l (first + delta) := by
    intro axis delta smallAxis smallDelta
    rw [pairAtom_value (by unfold group; omega) (by omega), group_value axis smallAxis,
      argument_atom (by omega)]
  let rest : List (Nat × LaneWord) := [(pairAtom (group 1) first, fun _ => BitVec.ofNat 32 2),
    (pairAtom (group 2) (first + 1), fun _ => BitVec.ofNat 32 2),
    (pairAtom (group 0) (first + 2), fun _ => BitVec.ofNat 32 (2 * s.preBlock))]
  refine explicit_stands (fun lane => d lane + d lane) ((first + 2, fun lane => m lane + m lane) ::
    if s.varlen then rest ++ [(pairAtom qStart (first + 2), fun _ => BitVec.ofNat 32 2)] else rest)
    (twice_eq d) ?_ fun lane => ?_
  · unfold wideInput Form.packed
    dsimp only
    rw [List.map_cons, ← twice_eq, each_eq, each_eq]
    congr 1
    split <;> rfl
  · unfold inputIndex startWord
    rw [row_number, word_number]
    split
    · change _ = (m lane + m lane) * s.atoms l g (first + 2) +
        (BitVec.ofNat 32 2 * s.atoms l g (pairAtom (group 1) (first + 0)) +
        (BitVec.ofNat 32 2 * s.atoms l g (pairAtom (group 2) (first + 1)) +
        (BitVec.ofNat 32 (2 * s.preBlock) * s.atoms l g (pairAtom (group 0) (first + 2)) +
        (BitVec.ofNat 32 2 * s.atoms l g (pairAtom qStart (first + 2)) + 0)))) + (d lane + d lane)
      rw [products 1 0 (by omega) (by omega), products 2 1 (by omega) (by omega),
        products 0 2 (by omega) (by omega), pairAtom_value (by decide) (by omega), argument_atom small,
        BitVec.ofNat_mul, two]
      change 2 * (BitVec.ofNat 32 g.batch * s.word l (first + 0) + _ + _ + _) = _
      change _ = _ + (2 * (BitVec.ofNat 32 g.batch * _) + (2 * (BitVec.ofNat 32 g.head * _) +
        (_ * (BitVec.ofNat 32 g.x * _) + _))) + _
      ring
    · change _ = (m lane + m lane) * s.atoms l g (first + 2) +
        (BitVec.ofNat 32 2 * s.atoms l g (pairAtom (group 1) (first + 0)) +
        (BitVec.ofNat 32 2 * s.atoms l g (pairAtom (group 2) (first + 1)) +
        (BitVec.ofNat 32 (2 * s.preBlock) * s.atoms l g (pairAtom (group 0) (first + 2)) + 0))) +
        (d lane + d lane)
      rw [products 1 0 (by omega) (by omega), products 2 1 (by omega) (by omega),
        products 0 2 (by omega) (by omega), argument_atom small, BitVec.ofNat_mul, two]
      change 2 * (BitVec.ofNat 32 g.batch * s.word l (first + 0) + _ + _ + _) = _
      change _ = _ + (2 * (BitVec.ofNat 32 g.batch * _) + (2 * (BitVec.ofNat 32 g.head * _) +
        (_ * (BitVec.ofNat 32 g.x * _) + _))) + _
      ring

theorem wideDelta_stands (small : s.afterH < 100) (m : LaneWord) :
    Wide.Stands (s.atoms l g) (s.wideDelta (ofWords m)) fun lane =>
      4 * s.deltaIndex l g (m lane).toNat := by
  have four : BitVec.ofNat 32 4 = (4 : Word) := rfl
  have afterB : s.afterB < 100 := by unfold Shape.afterB; split <;> omega
  have product : ∀ (axis index : Nat) (one : Bool), axis < 10 → index < 100 →
      s.atoms l g (if one then group axis else pairAtom (group axis) index) =
        BitVec.ofNat 32 (g.get axis) * s.given l one index := by
    intro axis index one smallAxis smallIndex
    unfold given
    cases one
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), pairAtom_value (by unfold group; omega) (by omega),
        group_value axis smallAxis, argument_atom smallIndex]
    · rw [ite_eq_left rfl, ite_eq_left rfl, group_value axis smallAxis]; exact (mul_one _).symm
  let rest : List (Nat × LaneWord) :=
    [(if s.oneB then group 1 else pairAtom (group 1) 12, fun _ => BitVec.ofNat 32 4),
      (if s.oneH then group 2 else pairAtom (group 2) s.afterB, fun _ => BitVec.ofNat 32 4),
      (group 0, fun _ => BitVec.ofNat 32 (4 * s.preBlock))]
  refine explicit_stands (fun lane => m lane + m lane + (m lane + m lane))
    (if s.varlen then rest ++ [(qStart, fun _ => BitVec.ofNat 32 4)] else rest) ?_ ?_ fun lane => ?_
  · unfold wideDelta; dsimp only; rw [twice_eq, twice_eq]
  · unfold wideDelta Form.packed
    dsimp only
    rw [each_eq, each_eq]
    split <;> rfl
  · unfold deltaIndex startWord
    rw [row_number]
    split
    · change _ = (BitVec.ofNat 32 4 * s.atoms l g (if s.oneB then group 1 else pairAtom (group 1) 12) +
        (BitVec.ofNat 32 4 * s.atoms l g (if s.oneH then group 2 else pairAtom (group 2) s.afterB) +
        (BitVec.ofNat 32 (4 * s.preBlock) * s.atoms l g (group 0) +
        (BitVec.ofNat 32 4 * s.atoms l g qStart + 0)))) + _
      rw [product 1 12 _ (by omega) (by omega), product 2 _ _ (by omega) afterB,
        group_value 0 (by omega), BitVec.ofNat_mul, four]
      change _ = 4 * (BitVec.ofNat 32 g.batch * _) + (4 * (BitVec.ofNat 32 g.head * _) +
        (_ * BitVec.ofNat 32 g.x + _)) + _
      ring
    · change _ = (BitVec.ofNat 32 4 * s.atoms l g (if s.oneB then group 1 else pairAtom (group 1) 12) +
        (BitVec.ofNat 32 4 * s.atoms l g (if s.oneH then group 2 else pairAtom (group 2) s.afterB) +
        (BitVec.ofNat 32 (4 * s.preBlock) * s.atoms l g (group 0) + 0))) + _
      rw [product 1 12 _ (by omega) (by omega), product 2 _ _ (by omega) afterB,
        group_value 0 (by omega), BitVec.ofNat_mul, four]
      change _ = 4 * (BitVec.ofNat 32 g.batch * _) + (4 * (BitVec.ofNat 32 g.head * _) +
        (_ * BitVec.ofNat 32 g.x + _)) + _
      ring

/-! ### What an accepted access does -/

/-- The place of a lane, or `none` where the lane never accesses memory. -/
def lanePlace (on m d : Nat) (lane : Fin 64) : Option (Nat × Nat) :=
  if Lanes.lane on lane = 0 then none else some (Lanes.lane m lane, Lanes.lane d lane)

/-- A lane with a place accesses `address row d` if the row is active, and otherwise lies outside. -/
def At (s : Shape) (l : Launch) (g : Ids) (address : Nat → Nat → Word) (offset : Word) :
    Option (Nat × Nat) → Prop
  | none => records ≤ offset.toNat
  | some (m, d) => m < s.preBlock → (Active s l g m → offset = address m d) ∧
      (¬Active s l g m → records ≤ offset.toNat)

theorem shr_words (a b : LaneWord) :
    Lanes.shr (ofWords a) (ofWords b) = ofWords fun lane => BinOp.shr.eval (a lane) (b lane) :=
  shift_expected.2 a b

/-- Rows behind the first one of their workgroup are not active if the sequences have length 1. -/
theorem beyondOne_sound (rows : Rows s l g) {on : Fin 64 → Bool} {row count : Wide} {a b m : LaneWord}
    (standsA : Wide.Stands (s.atoms l g) row a) (standsB : Wide.Stands (s.atoms l g) count b)
    (h : s.beyondOne (ofWords fun lane => flag (on lane)) row count (ofWords m) = true) {lane : Fin 64}
    (active : on lane = true) (inside : (m lane).toNat < s.preBlock) :
    (a lane).slt (b lane) = true ↔ Active s l g (m lane).toNat := by
  unfold beyondOne at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨one, dense⟩, counts, numbers, behind⟩ := h
  have dense : s.varlen = false := by simpa using dense
  have countValue := agree_sound standsB
    (explicit_stands (fun _ => 0) [] zero_words rfl fun lane => (BitVec.zero_add _).symm) counts active
  rw [show s.wideRow 0 = s.wideRow (ofWords fun _ => 0) from congrArg _ zero_words] at numbers
  have rowValue := agree_sound standsA (wideRow_stands fun _ => 0) numbers active
  have behind := List.all_eq_true.mp behind lane.val (List.mem_range.mpr lane.isLt)
  rw [read_expected, read_expected, active] at behind
  have positive : (m lane).toNat ≠ 0 := by
    intro zero
    rw [zero] at behind
    exact absurd behind (by decide)
  have numbered := rows.numbered
  unfold Active rowCount given
  rw [rowValue, countValue, dense, one, if_neg (by decide), if_pos rfl]
  rw [slt_row (by change g.x * s.preBlock + 0 < _; omega), slt_row (by omega), decide_eq_true_iff, decide_eq_true_iff]
  have zero : (0 : Word).toInt = 0 := by decide
  have unit : (1 : Word).toInt = 1 := by decide
  rw [zero, unit]
  omega

theorem guarded_sound (rows : Rows s l g) {masked : WideMasked} {value : LaneWord}
    {holds : Fin 64 → Bool} {offset outside : LaneWord}
    (stands : masked.Stands (s.atoms l g) value holds offset outside) {m : LaneWord}
    (h : s.guarded masked (ofWords m) = true) (lane : Fin 64) :
    records ≤ (outside lane).toNat ∧ ∃ on : Fin 64 → Bool,
      masked.guard.on = ofWords (fun lane => flag (on lane)) ∧ (on lane = false → holds lane = false) ∧
      (on lane = true → (m lane).toNat < s.preBlock →
        (holds lane = true ↔ Active s l g (m lane).toNat)) := by
  unfold guarded at h
  rw [Bool.and_eq_true] at h
  obtain ⟨far, h⟩ := h
  constructor
  · split at far
    · rename_i number same
      rw [stands.constant] at same
      rw [(uniform_sound same).2]
      exact Nat.le_of_ble_eq_true far
    · cases far
  obtain ⟨on, sameOn, test⟩ := stands.guarded
  refine ⟨on, sameOn, ?_⟩
  split at h
  · rename_i none
    rw [none] at test
    have off : on lane = false := by
      have zero := Nat.eq_of_beq_eq_true h
      rw [sameOn, zero_words] at zero
      have zero : flag (on lane) = 0 := congrFun (ofWords_inj zero) lane
      cases value : on lane
      · rfl
      · rw [value] at zero; exact absurd zero (by decide)
    refine ⟨fun _ => by rw [test, off], fun active => ?_⟩
    rw [off] at active; cases active
  · rename_i row count some
    rw [some] at test
    obtain ⟨a, b, standsA, standsB, test⟩ := test
    refine ⟨fun off => by rw [test, off]; rfl, fun active inside => ?_⟩
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    swap
    · rw [sameOn] at h
      rw [test, active, Bool.true_and]
      exact beyondOne_sound rows standsA standsB h active inside
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨counts, numbers⟩, near⟩ := h
    obtain ⟨⟨r, terms⟩, sameR, -, -⟩ := id standsA
    dsimp only at sameR
    rw [sameOn] at counts numbers near
    have countValue := agree_sound standsB (wideCount_stands rows.longest) counts active
    rw [sameR] at numbers near
    have rowValue := agree_sound standsA (wideRow_stands r) numbers active
    rw [test, active, Bool.true_and, rowValue, countValue]
    -- Both rows are in the same block.
    have near : (r lane).toNat / 2 ^ (if s.blocks then 4 else 0) =
        (m lane).toNat / 2 ^ (if s.blocks then 4 else 0) := by
      have zero := Nat.eq_of_beq_eq_true near
      rw [each_eq, shr_words, shr_words, xor_eq, chosen_words, and_eq] at zero
      have zero := congrFun (ofWords_inj (zero.trans zero_words)) lane
      rw [ite_eq_left active] at zero
      have whole : (0xffffffff : Word) = BitVec.allOnes 32 := rfl
      rw [whole, BitVec.and_allOnes] at zero
      have zero := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.mp zero)
      have shifted (word : Word) :
          (BinOp.shr.eval word (BitVec.ofNat 32 (if s.blocks then 4 else 0))).toNat =
            word.toNat / 2 ^ (if s.blocks then 4 else 0) := by
        change (word >>> ((BitVec.ofNat 32 (if s.blocks then 4 else 0)).toNat % 32)).toNat = _
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        cases s.blocks <;> rfl
      rwa [shifted, shifted] at zero
    have numbered := rows.numbered
    unfold Active
    cases blocks : s.blocks with
    | false =>
      rw [blocks] at near
      simp only [Bool.false_eq_true, ite_false, Nat.pow_zero, Nat.div_one] at near
      rw [near]
    | true =>
      rw [blocks] at near
      simp only [ite_true] at near
      obtain ⟨whole, multiple⟩ := rows.blocks blocks
      have aligned : g.x * s.preBlock % 16 = 0 := by rw [Nat.mul_mod, whole]; simp
      rw [slt_row (by omega), slt_row (by omega), decide_eq_true_iff, decide_eq_true_iff]
      omega

theorem on_lane {on : Fin 64 → Bool} {packed : Nat} (same : packed = ofWords fun lane => flag (on lane))
    (lane : Fin 64) : Lanes.lane packed lane = 0 ↔ on lane = false := by
  rw [same, read_expected]
  cases on lane <;> decide

theorem place_sound (rows : Rows s l g) {masked : WideMasked} {value : LaneWord}
    {holds : Fin 64 → Bool} {offset outside : LaneWord}
    (stands : masked.Stands (s.atoms l g) value holds offset outside) {form : Nat → Nat → Wide}
    {address : Nat → Nat → Word}
    (forms : ∀ m d : LaneWord, Wide.Stands (s.atoms l g) (form (ofWords m) (ofWords d)) fun lane =>
      address (m lane).toNat (d lane).toNat) {m d : LaneWord} {m' d' : Nat}
    (h : (bif s.guarded masked (ofWords m) &&
      agree masked.guard.on masked.offset (form (ofWords m) (ofWords d)) then
        some (ofWords m, ofWords d) else none) = some (m', d')) (lane : Fin 64) :
    s.At l g address (value lane) (lanePlace masked.guard.on m' d' lane) := by
  cases checks : s.guarded masked (ofWords m) &&
      agree masked.guard.on masked.offset (form (ofWords m) (ofWords d)) with
  | false => rw [checks] at h; cases h
  | true =>
  rw [checks] at h
  cases h
  rw [Bool.and_eq_true] at checks
  obtain ⟨far, on, sameOn, off, active⟩ := guarded_sound rows stands checks.1 lane
  unfold lanePlace
  rw [stands.value]
  by_cases nonzero : Lanes.lane masked.guard.on lane = 0
  · rw [ite_eq_left nonzero, off ((on_lane sameOn lane).mp nonzero)]
    exact far
  · rw [ite_eq_right nonzero]
    have holding : on lane = true := by
      rw [on_lane sameOn] at nonzero; simpa using nonzero
    rw [read_expected, read_expected]
    intro inside
    have active := active holding inside
    refine ⟨fun row => ?_, fun row => ?_⟩
    · rw [ite_eq_left (active.mpr row)]
      have agrees := checks.2
      rw [sameOn] at agrees
      exact agree_sound stands.linear (forms m d) agrees holding
    · rw [ite_eq_right fun yes => row (active.mp yes)]; exact far

/-- **Loads.** An accepted load of an input reads the row and the element that `lanePlace` names. -/
theorem inputPlace_sound (rows : Rows s l g) {first : Nat} (small : first + 2 < 100) {masked : WideMasked}
    {value : LaneWord} {holds : Fin 64 → Bool} {offset outside : LaneWord}
    (stands : masked.Stands (s.atoms l g) value holds offset outside) {m d : Nat}
    (h : s.wideInputPlace first masked = some (m, d)) (lane : Fin 64) :
    s.At l g (fun m d => 2 * s.inputIndex l g first m d) (value lane)
      (lanePlace masked.guard.on m d lane) := by
  unfold wideInputPlace at h
  dsimp only at h
  rw [force_eq, force_eq] at h
  obtain ⟨⟨c, terms⟩, sameC, sameT, -⟩ := id stands.linear
  dsimp only at sameC sameT
  have found : ∃ words : LaneWord, ((masked.offset.terms.find? (·.1.beq (first + 2))).map (·.2)).getD 0 =
      ofWords words := by
    rw [sameT]
    unfold Form.packed
    rw [List.find?_map]
    cases terms.find? _ with
    | none => exact ⟨fun _ => 0, zero_words⟩
    | some term => exact ⟨term.2, rfl⟩
  obtain ⟨words, found⟩ := found
  rw [found, sameC, ones_words, shr_words, shr_words] at h
  exact place_sound rows stands (wideInput_stands small) h lane

/-- **Stores.** An accepted store of `Delta` writes the entry of the row that `lanePlace` names. -/
theorem deltaPlace_sound (rows : Rows s l g) (small : s.afterH < 100) {masked : WideMasked}
    {value : LaneWord} {holds : Fin 64 → Bool} {offset outside : LaneWord}
    (stands : masked.Stands (s.atoms l g) value holds offset outside) {m : Nat}
    (h : s.wideDeltaPlace masked = some m) (lane : Fin 64) :
    s.At l g (fun m _ => 4 * s.deltaIndex l g m) (value lane) (lanePlace masked.guard.on m 0 lane) := by
  unfold wideDeltaPlace at h
  rw [force_eq] at h
  obtain ⟨⟨c, terms⟩, sameC, -, -⟩ := id stands.linear
  dsimp only at sameC
  rw [sameC, each_eq, shr_words] at h
  refine place_sound (form := fun m _ => s.wideDelta m) (d := fun _ => 0) rows stands
    (fun m _ => wideDelta_stands small m) (m := fun lane => BinOp.shr.eval (c lane) (BitVec.ofNat 32 2)) ?_ lane
  revert h
  cases s.guarded masked _ && agree _ _ _ with
  | false => intro h; cases h
  | true => intro h; cases h; rw [Bool.cond_true, ← zero_words]

/-! ### Which elements and entries the masks count -/

/-- The bytes at `extra` of a load from element `d` of a row lie in the row and are whole elements. -/
def InRow (s : Shape) (size d extra : Nat) : Prop :=
  extra % 2 = 0 ∧ size % 2 = 0 ∧ (2 * d + extra) % size = 0 ∧ 2 * d + extra + size ≤ 2 * s.headDim

theorem elements_bit {size m d k : Nat} (h : (s.elements size m d).testBit k = true) :
    s.headDim * m + d ≤ k ∧ k < s.headDim * m + d + size / 2 := by
  unfold elements at h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq,
    decide_eq_true_eq] at h
  omega

theorem laneCover_sound {size m d : Nat} : ∀ {deltas : List Nat} {cover : Nat},
    s.laneCover size m d deltas = some cover → (∀ extra ∈ deltas, s.InRow size d extra) ∧
      ∀ k, cover.testBit k = true → ∃ extra ∈ deltas,
        s.headDim * m + (d + extra / 2) ≤ k ∧ k < s.headDim * m + (d + extra / 2) + size / 2
  | [], cover, h => by cases h; exact ⟨by simp, fun k bit => by simp at bit⟩
  | extra :: rest, cover, h => by
    unfold laneCover at h
    cases checks : (extra % 2).beq 0 && ((size % 2).beq 0 && (((2 * d + extra) % size).beq 0 &&
        (2 * d + extra + size).ble (2 * s.headDim))) with
    | false => rw [checks] at h; cases h
    | true =>
      rw [checks] at h
      obtain ⟨others, found, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨inside, bits⟩ := laneCover_sound found
      simp only [Bool.and_eq_true] at checks
      refine ⟨fun extra' member => ?_, fun k bit => ?_⟩
      · rcases List.mem_cons.mp member with rfl | member
        · exact ⟨Nat.eq_of_beq_eq_true checks.1, Nat.eq_of_beq_eq_true checks.2.1,
            Nat.eq_of_beq_eq_true checks.2.2.1, Nat.le_of_ble_eq_true checks.2.2.2⟩
        · exact inside _ member
      · rw [Nat.testBit_or, Bool.or_eq_true] at bit
        rcases bit with bit | bit
        · exact ⟨extra, List.mem_cons_self, elements_bit bit⟩
        · obtain ⟨extra', member, bounds⟩ := bits k bit
          exact ⟨extra', List.mem_cons_of_mem _ member, bounds⟩

theorem loadCover_sound {on m d size : Nat} {deltas : List Nat} : ∀ {lanes : List Nat} {cover : Nat},
    s.loadCover on m d deltas size lanes = some cover →
      (∀ lane ∈ lanes, Lanes.lane on lane ≠ 0 → Lanes.lane m lane < s.preBlock ∧
        ∀ extra ∈ deltas, s.InRow size (Lanes.lane d lane) extra) ∧
      ∀ k, cover.testBit k = true → ∃ lane ∈ lanes, Lanes.lane on lane ≠ 0 ∧ ∃ extra ∈ deltas,
        s.headDim * Lanes.lane m lane + (Lanes.lane d lane + extra / 2) ≤ k ∧
          k < s.headDim * Lanes.lane m lane + (Lanes.lane d lane + extra / 2) + size / 2
  | [], cover, h => by cases h; exact ⟨by simp, fun k bit => by simp at bit⟩
  | lane :: rest, cover, h => by
    unfold loadCover at h
    obtain ⟨others, found, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨inside, bits⟩ := loadCover_sound found
    have more : ∀ k, others.testBit k = true → ∃ lane' ∈ lane :: rest, Lanes.lane on lane' ≠ 0 ∧
        ∃ extra ∈ deltas, s.headDim * Lanes.lane m lane' + (Lanes.lane d lane' + extra / 2) ≤ k ∧
          k < s.headDim * Lanes.lane m lane' + (Lanes.lane d lane' + extra / 2) + size / 2 := by
      intro k bit
      obtain ⟨lane', member, rest⟩ := bits k bit
      exact ⟨lane', List.mem_cons_of_mem _ member, rest⟩
    cases off : (Lanes.lane on lane).beq 0 with
    | true =>
      rw [off] at h
      cases h
      refine ⟨fun lane' member holds => ?_, more⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact absurd (Nat.eq_of_beq_eq_true off) holds
      · exact inside _ member holds
    | false =>
      rw [off, Bool.cond_false, force_eq, force_eq] at h
      cases small : (Lanes.lane m lane).blt s.preBlock with
      | false => rw [small] at h; cases h
      | true =>
        rw [small] at h
        obtain ⟨mine, covers, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨within, reach⟩ := laneCover_sound covers
        have holds : Lanes.lane on lane ≠ 0 := fun zero => by rw [zero] at off; cases off
        refine ⟨fun lane' member holds' => ?_, fun k bit => ?_⟩
        · rcases List.mem_cons.mp member with rfl | member
          · exact ⟨blt_iff.mp small, within⟩
          · exact inside _ member holds'
        · rw [Nat.testBit_or, Bool.or_eq_true] at bit
          rcases bit with bit | bit
          · exact ⟨lane, List.mem_cons_self, holds, reach k bit⟩
          · exact more k bit

theorem storeCover_sound {on m : Nat} : ∀ {lanes : List Nat} {cover : Nat}, lanes.Nodup →
    s.storeCover on m lanes = some cover →
      (∀ lane ∈ lanes, Lanes.lane on lane ≠ 0 → Lanes.lane m lane < s.preBlock) ∧
      (∀ k, cover.testBit k = true ↔ ∃ lane ∈ lanes, Lanes.lane on lane ≠ 0 ∧ Lanes.lane m lane = k) ∧
      ∀ a ∈ lanes, ∀ b ∈ lanes, Lanes.lane on a ≠ 0 → Lanes.lane on b ≠ 0 →
        Lanes.lane m a = Lanes.lane m b → a = b
  | [], cover, _, h => by cases h; simp
  | lane :: rest, cover, distinct, h => by
    unfold storeCover at h
    obtain ⟨others, found, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨inside, bits, once⟩ := storeCover_sound (List.nodup_cons.mp distinct).2 found
    cases off : (Lanes.lane on lane).beq 0 with
    | true =>
      rw [off] at h
      cases h
      have off := Nat.eq_of_beq_eq_true off
      refine ⟨fun a member holds => ?_, fun k => ?_, fun a memberA b memberB holdsA holdsB same => ?_⟩
      · rcases List.mem_cons.mp member with rfl | member
        · exact absurd off holds
        · exact inside _ member holds
      · rw [bits]
        constructor
        · rintro ⟨a, member, rest⟩; exact ⟨a, List.mem_cons_of_mem _ member, rest⟩
        · rintro ⟨a, member, holds, same⟩
          rcases List.mem_cons.mp member with rfl | member
          · exact absurd off holds
          · exact ⟨a, member, holds, same⟩
      · rcases List.mem_cons.mp memberA with rfl | memberA
        · exact absurd off holdsA
        rcases List.mem_cons.mp memberB with rfl | memberB
        · exact absurd off holdsB
        exact once a memberA b memberB holdsA holdsB same
    | false =>
      have live : Lanes.lane on lane ≠ 0 := fun zero => by rw [zero] at off; cases off
      rw [off, Bool.cond_false, force_eq] at h
      cases checks : (Lanes.lane m lane).blt s.preBlock && !others.testBit (Lanes.lane m lane) with
      | false => rw [checks] at h; cases h
      | true =>
        rw [checks] at h
        cases h
        rw [Bool.and_eq_true, Bool.not_eq_true'] at checks
        have fresh : ∀ a ∈ rest, Lanes.lane on a ≠ 0 → Lanes.lane m a ≠ Lanes.lane m lane := by
          intro a member holds same
          have := (bits (Lanes.lane m lane)).mpr ⟨a, member, holds, same⟩
          rw [checks.2] at this; cases this
        refine ⟨fun a member holds => ?_, fun k => ?_, fun a memberA b memberB holdsA holdsB same => ?_⟩
        · rcases List.mem_cons.mp member with rfl | member
          · exact blt_iff.mp checks.1
          · exact inside _ member holds
        · rw [Nat.testBit_or, Bool.or_eq_true, bits, Nat.testBit_two_pow, decide_eq_true_eq]
          constructor
          · rintro (same | ⟨a, member, rest⟩)
            · exact ⟨lane, List.mem_cons_self, live, same⟩
            · exact ⟨a, List.mem_cons_of_mem _ member, rest⟩
          · rintro ⟨a, member, holds, same⟩
            rcases List.mem_cons.mp member with rfl | member
            · exact .inl same
            · exact .inr ⟨a, member, holds, same⟩
        · rcases List.mem_cons.mp memberA with first | first <;>
            rcases List.mem_cons.mp memberB with second | second
          · rw [first, second]
          · exact absurd (first ▸ same.symm) (fresh b second holdsB)
          · exact absurd (second ▸ same) (fresh a first holdsA)
          · exact once a first b second holdsA holdsB same

/-! ### The accesses of a wave -/

/-- A load from a raw buffer: its words, the byte distances of the loaded registers and their size. -/
structure Load where
  low : Id
  high : Id
  offset : Id
  records : Id
  deltas : List Nat
  size : Nat

def load? : Event → Option Load
  | .access _ (.vload _ _ _ (.buffer low high offset records') deltas) =>
    some ⟨low, high, offset, records', deltas, 4⟩
  | .access _ (.nload _ _ _ _ (.buffer low high offset records') delta _) =>
    some ⟨low, high, offset, records', [delta], 2⟩
  | _ => none

/-- The pointer argument, the row and the first element of a load, by lane. -/
def loadPlace (s : Shape) (G : Graph) (log : Log (Option Wide)) (load : Load) (lane : Fin 64) :
    Option (Nat × Nat × Nat) :=
  (s.pointer G load.low load.high).bind fun pointer =>
    (G.wideMasked log guardDepth load.offset).bind fun masked =>
      (s.wideInputPlace (strides pointer) masked).bind fun place =>
        (lanePlace masked.guard.on place.1 place.2 lane).map (pointer, ·)

def store? : Event → Option Load
  | .access _ (.store _ _ (.buffer low high offset records') [(0, _)]) =>
    some ⟨low, high, offset, records', [0], 4⟩
  | _ => none

/-- The row whose `Delta` entry each lane stores. -/
def storePlace (s : Shape) (G : Graph) (log : Log (Option Wide)) (store : Load) (lane : Fin 64) :
    Option Nat :=
  (G.wideMasked log guardDepth store.offset).bind fun masked => (s.wideDeltaPlace masked).bind fun m =>
    (lanePlace masked.guard.on m 0 lane).map (·.1)

/-- The buffer starts at an argument pointer and has the number of records of the source. -/
structure Buffer (s : Shape) (l : Launch) (G : Graph) (env : Env) (load : Load) (pointer : Nat) : Prop where
  records : ∀ lane, G.value env load.records lane = BitVec.ofNat 32 records
  low : ∀ lane, G.value env load.low lane = s.word l pointer
  high : ∀ lane, G.value env load.high lane = s.word l (pointer + 1) &&& 0xffff

/-- An event is an access of the source in every lane, or no access of global memory by offset. -/
def EventOk (s : Shape) (l : Launch) (g : Ids) (G : Graph) (env : Env) (log : Log (Option Wide))
    (event : Event) : Prop :=
  match load? event, store? event with
  | some load, _ => ∃ pointer, (pointer = 0 ∨ pointer = 2) ∧ Buffer s l G env load pointer ∧
      ∀ lane, match s.loadPlace G log load lane with
        | none => records ≤ (G.value env load.offset lane).toNat
        | some (pointer', m, d) => pointer' = pointer ∧ m < s.preBlock ∧
          (∀ extra ∈ load.deltas, s.InRow load.size d extra) ∧
          (Active s l g m → G.value env load.offset lane = 2 * s.inputIndex l g (strides pointer) m d) ∧
          (¬Active s l g m → records ≤ (G.value env load.offset lane).toNat)
  | none, some store => Buffer s l G env store 4 ∧
      ∀ lane, match s.storePlace G log store lane with
        | none => records ≤ (G.value env store.offset lane).toNat
        | some m => m < s.preBlock ∧
          (Active s l g m → G.value env store.offset lane = 4 * s.deltaIndex l g m) ∧
          (¬Active s l g m → records ≤ (G.value env store.offset lane).toNat)
  | none, none => match event with
    | .access _ (.vload _ _ _ (.lds _) _) | .access _ (.store _ _ (.lds _) _ _) | .check _
    | .access _ (.sload ..) => True
    | _ => False

/-- A lane loads element `d` of row `m` of an input with this event. -/
def Loaded (s : Shape) (G : Graph) (log : Log (Option Wide)) (event : Event) (pointer m d : Nat) : Prop :=
  ∃ load, load? event = some load ∧ ∃ lane first, s.loadPlace G log load lane = some (pointer, m, first) ∧
    ∃ extra ∈ load.deltas, first + extra / 2 ≤ d ∧ d < first + extra / 2 + load.size / 2

/-- Lane `lane` stores the entry of row `m` with this event. -/
def Stored (s : Shape) (G : Graph) (log : Log (Option Wide)) (event : Event) (lane : Fin 64) (m : Nat) :
    Prop :=
  ∃ store, store? event = some store ∧ s.storePlace G log store lane = some m

/-- What the masks say about loads and stores numbered by `ι`. -/
structure Counts {ι : Type} (s : Shape) (cover : Cover) (loaded : Nat → Nat → Nat → Prop)
    (stored : ι → Nat → Prop) : Prop where
  out : ∀ m d, d < s.headDim → cover.out.testBit (s.headDim * m + d) = true → loaded 0 m d
  dOut : ∀ m d, d < s.headDim → cover.dOut.testBit (s.headDim * m + d) = true → loaded 2 m d
  delta : ∀ m, cover.delta.testBit m = true ↔ ∃ i, stored i m
  once : ∀ i j m, stored i m → stored j m → i = j

theorem records_value {G : Graph} (wf : G.Wf) {env : Env} {id : Id}
    (h : (G.const? id == some records) = true) (lane : Fin 64) :
    G.value env id lane = BitVec.ofNat 32 records := const_value wf h lane

theorem input_event {G : Graph} (wf : G.Wf) (small : s.preloaded ≤ 16) {env : Env} {wave : Nat}
    (entry : s.AtEntry l g env wave) (rows : Rows s l g) {log : Log (Option Wide)}
    (known : Known? (s.atoms l g) env G log) {event : Event} {load : Load}
    (isLoad : load? event = some load) (noStore : store? event = none) {cover : Cover}
    (h : s.inputCover G log load.low load.high load.offset load.records load.deltas load.size =
      some cover) :
    s.EventOk l g G env log event ∧
      s.Counts cover (s.Loaded G log event) (s.Stored G log event) := by
  unfold inputCover at h
  cases size : G.const? load.records == some records with
  | false => rw [size] at h; cases h
  | true =>
  rw [size, Bool.cond_true] at h
  -- Both inputs differ in the pointer and in the first stride.
  have one : ∀ (pointer bits : Nat), pointer = 0 ∨ pointer = 2 →
      s.pointer G load.low load.high = some pointer →
      inputCover.cover s G log load.offset load.deltas load.size (strides pointer) = some bits →
      s.EventOk l g G env log event ∧ ∀ m d, d < s.headDim →
        bits.testBit (s.headDim * m + d) = true → s.Loaded G log event pointer m d := by
    intro pointer bits which found h
    unfold inputCover.cover at h
    obtain ⟨masked, form, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨m, d⟩, placed, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨holds, offset, outside, stands⟩ := G.wideMasked_sound wf known form
    dsimp only at h
    obtain ⟨inside, bits⟩ := loadCover_sound h
    have places : ∀ lane, s.loadPlace G log load lane =
        (lanePlace masked.guard.on m d lane).map (pointer, ·) := fun lane => by
      unfold loadPlace
      rw [found, Option.bind_some, form, Option.bind_some, placed, Option.bind_some]
    have stride : strides pointer + 2 < 100 := by unfold strides; split <;> omega
    constructor
    · unfold EventOk
      rw [isLoad]
      refine ⟨pointer, which, ⟨records_value wf size, fun lane => (pointer_value wf entry small found lane).1,
        fun lane => (pointer_value wf entry small found lane).2⟩, fun lane => ?_⟩
      have place := inputPlace_sound rows stride stands placed lane
      rw [places]
      unfold lanePlace at place ⊢
      by_cases off : Lanes.lane masked.guard.on lane = 0
      · rw [ite_eq_left off] at place ⊢; exact place
      · rw [ite_eq_right off] at place ⊢
        obtain ⟨row, within⟩ := inside lane (List.mem_range.mpr lane.isLt) off
        exact ⟨rfl, row, within, place row⟩
    · intro row element small bit
      obtain ⟨lane, member, holds, extra, member', low, high⟩ := bits _ bit
      have lane_lt := List.mem_range.mp member
      obtain ⟨-, within⟩ := inside lane member holds
      obtain ⟨-, -, -, fits⟩ := within extra member'
      have same : Lanes.lane m lane = row := by
        have first : s.headDim * Lanes.lane m lane < s.headDim * (row + 1) := by
          rw [Nat.mul_add]; omega
        have second : s.headDim * row < s.headDim * (Lanes.lane m lane + 1) := by
          rw [Nat.mul_add]; omega
        have := Nat.lt_of_mul_lt_mul_left first
        have := Nat.lt_of_mul_lt_mul_left second
        omega
      refine ⟨load, isLoad, ⟨lane, lane_lt⟩, Lanes.lane d lane, ?_, extra, member', ?_, ?_⟩
      · rw [places]
        unfold lanePlace
        rw [ite_eq_right holds, same]; rfl
      · rw [same] at low; omega
      · rw [same] at high; omega
  have none : ∀ i m, ¬s.Stored G log event i m := by
    rintro i m ⟨store, found, -⟩
    rw [noStore] at found; cases found
  have zero : ∀ m, (0 : Nat).testBit m = true ↔ ∃ i, s.Stored G log event i m := fun m =>
    ⟨fun bit => by simp at bit, fun ⟨i, stored⟩ => absurd stored (none i m)⟩
  split at h
  · rename_i found
    obtain ⟨bits, covers, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ok, reach⟩ := one 0 bits (.inl rfl) found covers
    exact ⟨ok, reach, fun m d _ bit => by simp at bit, zero, fun i j m stored => absurd stored (none i m)⟩
  · rename_i found
    obtain ⟨bits, covers, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ok, reach⟩ := one 2 bits (.inr rfl) found covers
    exact ⟨ok, fun m d _ bit => by simp at bit, reach, zero, fun i j m stored => absurd stored (none i m)⟩
  · cases h

/-- What an accepted event does. -/
theorem eventCover_sound {G : Graph} (wf : G.Wf) (small : s.preloaded ≤ 16) {env : Env} {wave : Nat}
    (entry : s.AtEntry l g env wave) (rows : Rows s l g) (after : s.afterH < 100)
    {log : Log (Option Wide)} (known : Known? (s.atoms l g) env G log) {event : Event} {cover : Cover}
    (h : s.eventCover G log event = some cover) :
    s.EventOk l g G env log event ∧
      s.Counts cover (s.Loaded G log event) (s.Stored G log event) := by
  have silent : ∀ event : Event, load? event = none → store? event = none →
      s.Counts {} (s.Loaded G log event) (s.Stored G log event) := by
    intro event noLoad noStore
    have none : ∀ i m, ¬s.Stored G log event i m := by
      rintro i m ⟨store, found, -⟩
      rw [noStore] at found; cases found
    exact ⟨fun m d _ bit => by simp at bit, fun m d _ bit => by simp at bit, fun m =>
      ⟨fun bit => by simp at bit, fun ⟨i, stored⟩ => absurd stored (none i m)⟩,
      fun i j m stored => absurd stored (none i m)⟩
  unfold eventCover at h
  split at h
  · cases h; exact ⟨trivial, silent _ rfl rfl⟩
  · cases h; exact ⟨trivial, silent _ rfl rfl⟩
  · cases h; exact ⟨trivial, silent _ rfl rfl⟩
  · cases h; exact ⟨trivial, silent _ rfl rfl⟩
  · exact input_event wf small entry rows known rfl rfl h
  · exact input_event wf small entry rows known rfl rfl h
  · rename_i interval word1 word3 low high offset records' data
    cases checks : G.const? records' == some records && s.pointer G low high == some 4 with
    | false => rw [checks] at h; cases h
    | true =>
    rw [checks, Bool.cond_true] at h
    rw [Bool.and_eq_true] at checks
    obtain ⟨masked, form, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m, placed, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bits, covers, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨holds, value, outside, stands⟩ := G.wideMasked_sound wf known form
    obtain ⟨inside, bits, once⟩ := storeCover_sound List.nodup_range covers
    have found := eq_of_beq checks.2
    have places : ∀ (store : Load), store.offset = offset → ∀ lane, s.storePlace G log store lane =
        if Lanes.lane masked.guard.on lane = 0 then none else some (Lanes.lane m lane) := by
      rintro store rfl lane
      unfold storePlace
      rw [form, Option.bind_some, placed, Option.bind_some]
      unfold lanePlace
      split <;> rfl
    have stored : ∀ (lane : Fin 64) (row : Nat), s.Stored G log (.access interval
        (.store word1 word3 (.buffer low high offset records') [(0, data)])) lane row ↔
        Lanes.lane masked.guard.on lane ≠ 0 ∧ Lanes.lane m lane = row := by
      intro lane row
      constructor
      · rintro ⟨store, same, place⟩
        cases same
        rw [places _ rfl] at place
        split at place
        · cases place
        · rename_i on; cases place; exact ⟨on, rfl⟩
      · rintro ⟨on, rfl⟩
        exact ⟨_, rfl, by rw [places _ rfl, ite_eq_right on]⟩
    refine ⟨⟨⟨records_value wf checks.1, fun lane => (pointer_value wf entry small found lane).1,
      fun lane => (pointer_value wf entry small found lane).2⟩, fun lane => ?_⟩,
      fun m d _ bit => by simp at bit, fun m d _ bit => by simp at bit, fun row => ?_, ?_⟩
    · have place := deltaPlace_sound rows after stands placed lane
      rw [places _ rfl]
      unfold lanePlace at place
      by_cases off : Lanes.lane masked.guard.on lane = 0
      · rw [ite_eq_left off] at place ⊢; exact place
      · rw [ite_eq_right off] at place ⊢
        have row := inside lane (List.mem_range.mpr lane.isLt) off
        exact ⟨row, place row⟩
    · rw [bits]
      constructor
      · rintro ⟨lane, member, on, same⟩
        exact ⟨⟨lane, List.mem_range.mp member⟩, (stored _ _).mpr ⟨on, same⟩⟩
      · rintro ⟨lane, place⟩
        obtain ⟨on, same⟩ := (stored _ _).mp place
        exact ⟨lane, List.mem_range.mpr lane.isLt, on, same⟩
    · intro a b row first second
      obtain ⟨onA, sameA⟩ := (stored _ _).mp first
      obtain ⟨onB, sameB⟩ := (stored _ _).mp second
      exact Fin.ext (once a (List.mem_range.mpr a.isLt) b (List.mem_range.mpr b.isLt) onA onB
        (sameA.trans sameB.symm))
  · cases h

/-! ### All waves -/

/-- The masks of two parts together. -/
theorem Counts.join {ι κ : Type} {x y z : Cover} {loaded loaded' : Nat → Nat → Nat → Prop}
    {stored : ι → Nat → Prop} {stored' : κ → Nat → Prop} (first : s.Counts x loaded stored)
    (second : s.Counts y loaded' stored') (h : x.join y = some z) :
    s.Counts z (fun pointer m d => loaded pointer m d ∨ loaded' pointer m d)
      (Sum.elim stored stored') := by
  unfold Cover.join at h
  cases apart : (x.delta &&& y.delta).beq 0 with
  | false => rw [apart] at h; cases h
  | true =>
  rw [apart] at h
  cases h
  have apart : ∀ m, x.delta.testBit m = true → y.delta.testBit m = true → False := fun m a b => by
    have both := congrArg (·.testBit m) (Nat.eq_of_beq_eq_true apart)
    simp [Nat.testBit_and, a, b] at both
  refine ⟨fun m d small bit => ?_, fun m d small bit => ?_, fun m => ?_, fun i j m a b => ?_⟩
  · rw [Nat.testBit_or, Bool.or_eq_true] at bit
    exact bit.imp (first.out m d small) (second.out m d small)
  · rw [Nat.testBit_or, Bool.or_eq_true] at bit
    exact bit.imp (first.dOut m d small) (second.dOut m d small)
  · rw [Nat.testBit_or, Bool.or_eq_true, first.delta, second.delta]
    exact ⟨fun h => h.elim (fun ⟨i, h⟩ => ⟨.inl i, h⟩) fun ⟨i, h⟩ => ⟨.inr i, h⟩, fun ⟨i, h⟩ =>
      match i with
      | .inl i => .inl ⟨i, h⟩
      | .inr i => .inr ⟨i, h⟩⟩
  · match i, j with
    | .inl i, .inl j => rw [first.once i j m a b]
    | .inr i, .inr j => rw [second.once i j m a b]
    | .inl i, .inr j => exact (apart m ((first.delta m).mpr ⟨i, a⟩) ((second.delta m).mpr ⟨j, b⟩)).elim
    | .inr i, .inl j => exact (apart m ((first.delta m).mpr ⟨j, b⟩) ((second.delta m).mpr ⟨i, a⟩)).elim

/-- The same accesses under other numbers. -/
theorem Counts.map {ι κ : Type} {x : Cover} {loaded loaded' : Nat → Nat → Nat → Prop}
    {stored : ι → Nat → Prop} {stored' : κ → Nat → Prop} (counts : s.Counts x loaded stored)
    (loads : ∀ pointer m d, loaded pointer m d → loaded' pointer m d) (name : κ → ι)
    (injective : ∀ a b, name a = name b → a = b) (same : ∀ k m, stored' k m ↔ stored (name k) m)
    (onto : ∀ i m, stored i m → ∃ k, name k = i) : s.Counts x loaded' stored' where
  out m d small bit := loads _ _ _ (counts.out m d small bit)
  dOut m d small bit := loads _ _ _ (counts.dOut m d small bit)
  delta m := (counts.delta m).trans
    ⟨fun ⟨i, h⟩ => by
      obtain ⟨k, rfl⟩ := onto i m h
      exact ⟨k, (same k m).mpr h⟩, fun ⟨k, h⟩ => ⟨name k, (same k m).mp h⟩⟩
  once a b m first second := injective a b (counts.once _ _ m ((same a m).mp first) ((same b m).mp second))

theorem Counts.none {ι : Type} {loaded : Nat → Nat → Nat → Prop} {stored : ι → Nat → Prop}
    (never : ∀ i m, ¬stored i m) : s.Counts {} loaded stored where
  out _ _ _ bit := by simp at bit
  dOut _ _ _ bit := by simp at bit
  delta m := ⟨fun bit => by simp at bit, fun ⟨i, h⟩ => absurd h (never i m)⟩
  once i _ m h := absurd h (never i m)

/-- A part of a list of parts, where the first part is numbered 0. -/
theorem Counts.cons {α κ : Type} {x y z : Cover} (loaded : α → Nat → Nat → Nat → Prop)
    (stored : α → κ → Nat → Prop) {a : α} {rest : List α} (first : s.Counts x (loaded a) (stored a))
    (second : s.Counts y (fun pointer m d => ∃ b ∈ rest, loaded b pointer m d)
      fun (i : Nat × κ) m => ∃ b, rest[i.1]? = some b ∧ stored b i.2 m) (h : x.join y = some z) :
    s.Counts z (fun pointer m d => ∃ b ∈ a :: rest, loaded b pointer m d)
      fun (i : Nat × κ) m => ∃ b, (a :: rest)[i.1]? = some b ∧ stored b i.2 m := by
  refine (first.join second h).map (fun pointer m d => ?_)
    (fun i => match i with
      | (0, k) => .inl k
      | (n + 1, k) => .inr (n, k)) ?_ ?_ ?_
  · rintro (h | ⟨b, member, h⟩)
    · exact ⟨a, List.mem_cons_self, h⟩
    · exact ⟨b, List.mem_cons_of_mem _ member, h⟩
  · rintro ⟨_ | n, k⟩ ⟨_ | n', k'⟩ h <;> cases h <;> rfl
  · rintro ⟨_ | n, k⟩ m
    · exact ⟨fun ⟨b, same, h⟩ => by cases same; exact h, fun h => ⟨a, rfl, h⟩⟩
    · exact Iff.rfl
  · rintro (k | ⟨n, k⟩) m _
    · exact ⟨(0, k), rfl⟩
    · exact ⟨(n + 1, k), rfl⟩

theorem eventsCover_sound {G : Graph} (wf : G.Wf) (small : s.preloaded ≤ 16) {env : Env} {wave : Nat}
    (entry : s.AtEntry l g env wave) (rows : Rows s l g) (after : s.afterH < 100)
    {log : Log (Option Wide)} (known : Known? (s.atoms l g) env G log) :
    ∀ {events : List Event} {cover : Cover}, s.eventsCover G log events = some cover →
      (∀ event ∈ events, s.EventOk l g G env log event) ∧
        s.Counts cover (fun pointer m d => ∃ event ∈ events, s.Loaded G log event pointer m d)
          fun (i : Nat × Fin 64) m => ∃ event, events[i.1]? = some event ∧ s.Stored G log event i.2 m
  | [], cover, h => by
    cases h
    exact ⟨by simp, Counts.none fun i m ⟨event, found, _⟩ => by simp at found⟩
  | event :: rest, cover, h => by
    unfold eventsCover at h
    obtain ⟨others, found, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨mine, covers, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ok, counts⟩ := eventCover_sound wf small entry rows after known covers
    obtain ⟨oks, all⟩ := eventsCover_sound wf small entry rows after known found
    exact ⟨List.forall_mem_cons.mpr ⟨ok, oks⟩, Counts.cons _ _ counts all h⟩

theorem waves_sound {G : Graph} (events : List Event) (waves : List Nat) {covers : List Cover}
    (each : List.Forall₂ (fun wave cover =>
      s.Counts cover (fun pointer m d => ∃ event ∈ events,
          s.Loaded G (G.wides (s.uniform G wave)) event pointer m d)
        fun (i : Nat × Fin 64) m => ∃ event, events[i.1]? = some event ∧
          s.Stored G (G.wides (s.uniform G wave)) event i.2 m) waves covers) :
    ∀ {cover : Cover}, joinAll covers = some cover →
      s.Counts cover (fun pointer m d => ∃ wave ∈ waves, ∃ event ∈ events,
          s.Loaded G (G.wides (s.uniform G wave)) event pointer m d)
        fun (i : Nat × Nat × Fin 64) m => ∃ wave, waves[i.1]? = some wave ∧
          ∃ event, events[i.2.1]? = some event ∧
            s.Stored G (G.wides (s.uniform G wave)) event i.2.2 m := by
  induction each with
  | nil =>
    intro cover h
    cases h
    exact Counts.none fun i m ⟨wave, found, _⟩ => by simp at found
  | cons first _ ih =>
    intro cover h
    unfold joinAll at h
    obtain ⟨others, found, h⟩ := Option.bind_eq_some_iff.mp h
    exact Counts.cons (fun wave pointer m d => ∃ event ∈ events,
        s.Loaded G (G.wides (s.uniform G wave)) event pointer m d)
      (fun wave (i : Nat × Fin 64) m => ∃ event, events[i.1]? = some event ∧
        s.Stored G (G.wides (s.uniform G wave)) event i.2 m) first (ih found) h

/-- What the waves of a workgroup do with global memory by offset. -/
structure Accesses (s : Shape) (l : Launch) (g : Ids) (G : Graph) (events : List Event)
    (env : Nat → Env) : Prop where
  /-- Every access is one of the source. -/
  each : ∀ wave < s.waves, ∀ event ∈ events,
    s.EventOk l g G (env wave) (G.wides (s.uniform G wave)) event
  /-- Every element of `out` (argument 0) and `d_out` (argument 2) is loaded. -/
  loaded : ∀ pointer, pointer = 0 ∨ pointer = 2 → ∀ m < s.preBlock, ∀ d < s.headDim,
    ∃ wave < s.waves, ∃ event ∈ events, s.Loaded G (G.wides (s.uniform G wave)) event pointer m d
  /-- Every entry of `Delta` is stored by exactly one wave, event and lane. -/
  stored : ∀ m < s.preBlock, ∃! i : Nat × Nat × Fin 64, i.1 < s.waves ∧
    ∃ event, events[i.2.1]? = some event ∧
      s.Stored G (G.wides (s.uniform G i.1)) event i.2.2 m

/-- **The check in parts.** If each wave has its cover and the covers together are full, the accesses of
every workgroup of every launch are those of the source. -/
theorem covers_sound {G : Graph} (ordered : Checked.ordered G = true) (small : s.preloaded ≤ 16)
    {events : List Event} {covers : List Cover} {cover : Cover}
    (each : List.Forall₂ (fun wave cover => s.waveCover G events wave = some cover)
      (List.range s.waves) covers)
    (joined : joinAll covers = some cover) (full : s.full cover = true) {env : Nat → Env}
    (entry : ∀ wave < s.waves, s.AtEntry l g (env wave) wave) (rows : Rows s l g)
    (after : s.afterH < 100) : s.Accesses l g G events env := by
  have wf := wf_of_ordered ordered
  have parts : ∀ wave < s.waves, ∀ {cover}, s.waveCover G events wave = some cover →
      (∀ event ∈ events, s.EventOk l g G (env wave) (G.wides (s.uniform G wave)) event) ∧
        s.Counts cover (fun pointer m d => ∃ event ∈ events,
            s.Loaded G (G.wides (s.uniform G wave)) event pointer m d)
          fun (i : Nat × Fin 64) m => ∃ event, events[i.1]? = some event ∧
            s.Stored G (G.wides (s.uniform G wave)) event i.2 m :=
    fun wave less cover h => eventsCover_sound wf small (entry wave less) rows after
      (wides_known wf (uniform_holds wf small (entry wave less))) h
  have counts := waves_sound (s := s) (G := G) events (List.range s.waves) (covers := covers) (by
    have all : ∀ (waves : List Nat) (covers : List Cover), (∀ wave ∈ waves, wave < s.waves) →
        List.Forall₂ (fun wave cover => s.waveCover G events wave = some cover) waves covers →
        List.Forall₂ (fun wave cover =>
          s.Counts cover (fun pointer m d => ∃ event ∈ events,
              s.Loaded G (G.wides (s.uniform G wave)) event pointer m d)
            fun (i : Nat × Fin 64) m => ∃ event, events[i.1]? = some event ∧
              s.Stored G (G.wides (s.uniform G wave)) event i.2 m) waves covers := by
      intro waves covers inside each
      induction each with
      | nil => exact .nil
      | cons first _ ih =>
        have rest := ih fun wave member => inside wave (List.mem_cons_of_mem _ member)
        exact .cons (parts _ (inside _ List.mem_cons_self) first).2 rest
    exact all _ _ (fun wave member => List.mem_range.mp member) each) joined
  unfold Shape.full at full
  simp only [Bool.and_eq_true] at full
  obtain ⟨out, dOut, delta⟩ := full
  have number : ∀ m < s.preBlock, ∀ d < s.headDim, s.headDim * m + d < s.preBlock * s.headDim := by
    intro m row d element
    calc s.headDim * m + d < s.headDim * m + s.headDim := by omega
      _ = s.headDim * (m + 1) := by ring
      _ ≤ s.headDim * s.preBlock := Nat.mul_le_mul_left _ row
      _ = _ := Nat.mul_comm _ _
  refine ⟨fun wave less event member => ?_, fun pointer which m row d element => ?_, fun m row => ?_⟩
  · obtain ⟨cover, found⟩ : ∃ cover, s.waveCover G events wave = some cover := by
      obtain ⟨i, at_, same⟩ := List.getElem_of_mem (List.mem_range.mpr less)
      have := each.get (i := i) at_ (by rw [← each.length_eq]; exact at_)
      exact ⟨_, by rw [← same]; exact this⟩
    exact (parts wave less found).1 event member
  · have reached : ∃ wave ∈ List.range s.waves, ∃ event ∈ events,
        s.Loaded G (G.wides (s.uniform G wave)) event pointer m d := by
      rcases which with rfl | rfl
      · refine counts.out m d element ?_
        rw [Nat.eq_of_beq_eq_true out, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (number m row d element)
      · refine counts.dOut m d element ?_
        rw [Nat.eq_of_beq_eq_true dOut, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (number m row d element)
    obtain ⟨wave, member, rest⟩ := reached
    exact ⟨wave, List.mem_range.mp member, rest⟩
  · have index : ∀ (n wave : Nat), (List.range s.waves)[n]? = some wave ↔ n < s.waves ∧ wave = n := by
      intro n wave
      rw [List.getElem?_eq_some_iff]
      constructor
      · rintro ⟨less, same⟩
        rw [List.length_range] at less
        rw [List.getElem_range] at same
        exact ⟨less, same.symm⟩
      · rintro ⟨less, rfl⟩
        exact ⟨by rwa [List.length_range], List.getElem_range _⟩
    obtain ⟨i, wave, found, rest⟩ := (counts.delta m).mp (by
      rw [Nat.eq_of_beq_eq_true delta, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true row)
    obtain ⟨less, rfl⟩ := (index _ _).mp found
    refine ⟨i, ⟨less, rest⟩, fun j h => ?_⟩
    obtain ⟨less', rest'⟩ := h
    exact counts.once j i m ⟨j.1, (index _ _).mpr ⟨less', rfl⟩, rest'⟩
      ⟨i.1, (index _ _).mpr ⟨less, rfl⟩, rest⟩

/-- The check of a program, wave by wave. -/
structure Covered (s : Shape) (target : Target) (words : List Nat) (last : SymPoint)
    (events : List Event) : Prop where
  traced : trace target .standard words 64 = some (last, events)
  preloaded : s.preloaded.ble 16 = true
  ordered : Checked.ordered last.regs.graph = true
  waves : ∃ covers cover, List.Forall₂ (fun wave cover =>
      s.waveCover last.regs.graph events wave = some cover) (List.range s.waves) covers ∧
    (joinAll covers = some cover ∧ s.full cover = true)

theorem Covered.sound {target : Target} {words : List Nat} {last : SymPoint} {events : List Event}
    (covered : s.Covered target words last events) {env : Nat → Env}
    (entry : ∀ wave < s.waves, s.AtEntry l g (env wave) wave) (rows : Rows s l g)
    (after : s.afterH < 100) : s.Accesses l g last.regs.graph events env := by
  obtain ⟨covers, cover, each, joined, full⟩ := covered.waves
  exact covers_sound covered.ordered (Nat.le_of_ble_eq_true covered.preloaded) each joined full entry rows after

end AMDGPU.AITER.BwdPreprocess.Addresses.Shape
