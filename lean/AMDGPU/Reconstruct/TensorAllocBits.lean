import AMDGPU.Reconstruct.TensorAllocSpec

/-! The word of the allocator: its bits, and what the tests of the code say about them. -/

namespace AMDGPU.Lowering.Rows

/-- The bits of `units` units from unit 0 on. -/
def shapeWord (which : Option Bool) (units : Nat) : Word :=
  let low : Word := (1#32 <<< units) - 1#32
  match which with
  | some rank => low <<< (if rank then 16 else 0)
  | none => low ||| (low <<< 16)

abbrev unitCounts : List Nat := [1, 2, 4, 8, 16]

theorem shape_bits : ∀ which : Option Bool, ∀ units ∈ unitCounts, ∀ p < 16, p % units = 0 → ∀ rank : Bool, ∀ u < 16,
    (shapeWord which units <<< p).getLsbD (unitBit rank u) = decide (rank ∈ ranksOf which ∧ p ≤ u ∧ u < p + units) := by
  decide +kernel

theorem low_aligned : ∀ units ∈ unitCounts, ∀ p < 16, (BitVec.ofNat 32 (units - 1) &&& BitVec.ofNat 32 p = 0#32) ↔ p % units = 0 := by
  decide +kernel

theorem aligned_fits : ∀ units ∈ unitCounts, ∀ p < 16, p % units = 0 → p + units ≤ 16 := by decide +kernel

theorem every_bit {k : Nat} (small : k < 32) : ∃ rank : Bool, ∃ u < 16, unitBit rank u = k := by
  by_cases low : k < 16
  · exact ⟨false, k, low, rfl⟩
  · exact ⟨true, k - 16, by omega, by simp only [unitBit, ite_true]; omega⟩

theorem and_zero (a b : Word) : a &&& b = 0#32 ↔ ∀ k < 32, ¬(a.getLsbD k = true ∧ b.getLsbD k = true) := by
  constructor
  · intro zero k _ both
    have := congrArg (fun word : Word => word.getLsbD k) zero
    simp [both.1, both.2] at this
  · intro apart
    apply BitVec.eq_of_getLsbD_eq
    intro k small
    have := apart k small
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases h : a.getLsbD k <;> cases h' : b.getLsbD k <;> simp_all

theorem ValidColumns.units {n : Nat} (valid : ValidColumns n) : ∃ units ∈ unitCounts, n = 32 * units := by
  simp only [ValidColumns, List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩
  · exact ⟨16, by decide, rfl⟩

theorem unit_positive {units : Nat} (member : units ∈ unitCounts) : 0 < units ∧ units ≤ 16 := by
  simp only [unitCounts, List.mem_cons, List.not_mem_nil, or_false] at member
  omega

theorem Columns.entry {live : Live} {word : Word} (columns : Columns live word) {rank : Bool} {entry : Nat × Nat} (member : entry ∈ live rank) :
    ∃ first units, 0 < units ∧ entry.1 = 32 * first ∧ entry.2 = 32 * units ∧ first + units ≤ 16 := by
  obtain ⟨valid, divides, inside⟩ := columns.valid rank entry member
  obtain ⟨units, known, size⟩ := valid.units
  obtain ⟨q, first⟩ := divides
  refine ⟨units * q, units, (unit_positive known).1, by rw [first, size, Nat.mul_assoc], size, ?_⟩
  have same : entry.1 = 32 * (units * q) := by rw [first, size, Nat.mul_assoc]
  omega

/-- The test for `units` units from unit `p` on. -/
theorem free_iff {live : Live} {word : Word} (columns : Columns live word) (which : Option Bool) {units p : Nat} (known : units ∈ unitCounts)
    (small : p < 16) (aligned : p % units = 0) :
    shapeWord which units <<< p &&& word = 0#32 ↔ ∀ rank ∈ ranksOf which, FreeColumns (live rank) (32 * p) (32 * units) := by
  rw [and_zero]
  have positive := (unit_positive known).1
  constructor
  · intro apart rank member entry live'
    obtain ⟨first, count, some_, start, size, inside⟩ := columns.entry live'
    by_contra overlap
    have fits := aligned_fits units known p small aligned
    refine apart (unitBit rank (max p first)) (by unfold unitBit; split_ifs <;> omega) ⟨?_, ?_⟩
    · rw [shape_bits which units known p small aligned rank _ (by omega), decide_eq_true_eq]
      exact ⟨member, by omega, by omega⟩
    · rw [columns.bits rank _ (by omega)]
      exact ⟨entry, live', by omega, by omega⟩
  · intro free k inside both
    obtain ⟨rank, u, less, rfl⟩ := every_bit inside
    rw [shape_bits which units known p small aligned rank u less, decide_eq_true_eq, columns.bits rank u less] at both
    obtain ⟨⟨member, low, high⟩, entry, live', from', to'⟩ := both
    rcases free rank member entry live' with before | after <;> omega

/-- The places that the code tries. -/
def Fits (which : Option Bool) (units : Nat) (word : Word) (p : Nat) : Prop :=
  shapeWord which units <<< p &&& word ||| BitVec.ofNat 32 (units - 1) &&& BitVec.ofNat 32 p = 0#32

instance (which : Option Bool) (units : Nat) (word : Word) (p : Nat) : Decidable (Fits which units word p) := inferInstanceAs (Decidable (_ = _))

theorem or_zero (a b : Word) : a ||| b = 0#32 ↔ a = 0#32 ∧ b = 0#32 := by
  constructor
  · intro zero
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro k small <;>
      have := congrArg (fun word : Word => word.getLsbD k) zero <;> simp at this <;> simp [this]
  · rintro ⟨rfl, rfl⟩
    rfl

theorem fits_iff {live : Live} {word : Word} (columns : Columns live word) (which : Option Bool) {units p : Nat} (known : units ∈ unitCounts)
    (small : p < 16) : Fits which units word p ↔ p % units = 0 ∧ ∀ rank ∈ ranksOf which, FreeColumns (live rank) (32 * p) (32 * units) := by
  rw [Fits, or_zero, low_aligned units known p small, and_comm]
  exact and_congr_right fun aligned => free_iff columns which known small aligned

theorem column_unit {units c : Nat} (known : units ∈ unitCounts) (divides : 32 * units ∣ c) (inside : c + 32 * units ≤ 512) :
    ∃ p < 16, c = 32 * p ∧ p % units = 0 := by
  obtain ⟨q, rfl⟩ := divides
  have positive := (unit_positive known).1
  refine ⟨units * q, ?_, by rw [Nat.mul_assoc], Nat.mul_mod_right ..⟩
  rw [Nat.mul_assoc] at inside
  omega

/-- The lowest place that fits is the lowest free run of PTX. -/
theorem lowest_of {live : Live} {word : Word} (columns : Columns live word) {which : Option Bool} {units p : Nat} (known : units ∈ unitCounts)
    (small : p < 16) (fits : Fits which units word p) (least : ∀ p' < p, ¬Fits which units word p') :
    Lowest live (ranksOf which) (32 * units) (32 * p) := by
  obtain ⟨aligned, free⟩ := (fits_iff columns which known small).mp fits
  refine ⟨Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero aligned), by have := aligned_fits units known p small aligned; omega, free, ?_⟩
  intro c' less divides free'
  obtain ⟨p', small', rfl, aligned'⟩ := column_unit known divides (by have := aligned_fits units known p small aligned; omega)
  exact least p' (by omega) ((fits_iff columns which known small').mpr ⟨aligned', free'⟩)

theorem no_lowest {live : Live} {word : Word} (columns : Columns live word) {which : Option Bool} {units : Nat} (known : units ∈ unitCounts)
    (none_ : ∀ p < 16, ¬Fits which units word p) : ¬∃ c, Lowest live (ranksOf which) (32 * units) c := by
  rintro ⟨c, lowest⟩
  obtain ⟨p, small, rfl, aligned⟩ := column_unit known lowest.aligned lowest.inside
  exact none_ p small ((fits_iff columns which known small).mpr ⟨aligned, lowest.free⟩)

theorem valid_units {units : Nat} (known : units ∈ unitCounts) : ValidColumns (32 * units) := by
  simp only [unitCounts, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl <;> simp [ValidColumns]

theorem Columns.alloc {live : Live} {word : Word} (columns : Columns live word) {which : Option Bool} {units p : Nat} (known : units ∈ unitCounts)
    (small : p < 16) (fits : Fits which units word p) :
    Columns (live.alloc (ranksOf which) (32 * p) (32 * units)) (shapeWord which units <<< p ||| word) := by
  obtain ⟨aligned, free⟩ := (fits_iff columns which known small).mp fits
  have room := aligned_fits units known p small aligned
  refine ⟨fun rank u less => ?_, fun rank entry member => ?_, fun rank => ?_⟩
  · rw [BitVec.getLsbD_or, Bool.or_eq_true, shape_bits which units known p small aligned rank u less, decide_eq_true_eq, columns.bits rank u less]
    unfold Live.alloc
    split_ifs with member
    · simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
      rw [or_comm]
      refine or_congr_right ?_
      constructor
      · rintro ⟨-, low, high⟩
        constructor <;> omega
      · rintro ⟨low, high⟩
        exact ⟨member, by omega, by omega⟩
    · simp [member]
  · unfold Live.alloc at member
    split_ifs at member
    · rcases List.mem_append.mp member with old | new
      · exact columns.valid rank entry old
      · cases List.mem_singleton.mp new
        exact ⟨valid_units known, Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero aligned), by simp only; omega⟩
    · exact columns.valid rank entry member
  · unfold Live.alloc
    split_ifs with member
    · refine List.pairwise_append.mpr ⟨columns.apart rank, List.pairwise_singleton _ _, fun a old b new => ?_⟩
      cases List.mem_singleton.mp new
      exact (free rank member a old).symm
    · exact columns.apart rank

theorem Columns.nodup {live : Live} {word : Word} (columns : Columns live word) (rank : Bool) : (live rank).Nodup := by
  refine List.Pairwise.imp_of_mem (fun {a b} first _ apart same => ?_) (columns.apart rank)
  obtain ⟨_, _, some_, _, size, _⟩ := columns.entry first
  subst same
  omega

theorem Columns.only {live : Live} {word : Word} (columns : Columns live word) {rank : Bool} {column : Nat} {a b : Nat × Nat}
    (first : a ∈ live rank) (second : b ∈ live rank) (low : a.1 ≤ column) (high : column < a.1 + a.2) (low' : b.1 ≤ column)
    (high' : column < b.1 + b.2) : a = b := by
  by_contra different
  have symmetric : Std.Symm fun a b : Nat × Nat => a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1 := ⟨fun _ _ => Or.symm⟩
  have := (columns.apart rank).forall first second different
  omega

theorem Columns.dealloc {live : Live} {word : Word} (columns : Columns live word) {which : Option Bool} {units p : Nat} (known : units ∈ unitCounts)
    (small : p < 16) (aligned : p % units = 0) (held : ∀ rank ∈ ranksOf which, (32 * p, 32 * units) ∈ live rank) :
    Columns (live.dealloc (ranksOf which) (32 * p) (32 * units)) (word &&& ~~~(shapeWord which units <<< p)) := by
  refine ⟨fun rank u less => ?_, fun rank entry member => ?_, fun rank => ?_⟩
  · have inside : unitBit rank u < 32 := by unfold unitBit; split_ifs <;> omega
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true inside, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      shape_bits which units known p small aligned rank u less, decide_eq_false_iff_not, columns.bits rank u less]
    unfold Live.dealloc
    split_ifs with member
    · simp only [(columns.nodup rank).mem_erase_iff, member, true_and]
      constructor
      · rintro ⟨⟨entry, live', low, high⟩, away⟩
        refine ⟨entry, ⟨fun same => away ?_, live'⟩, low, high⟩
        rw [same] at low high
        simp only at low high
        omega
      · rintro ⟨entry, ⟨other, live'⟩, low, high⟩
        refine ⟨⟨entry, live', low, high⟩, fun both => other ?_⟩
        exact columns.only live' (held rank member) low high (by simp only; omega) (by simp only; omega)
    · simp [member]
  · unfold Live.dealloc at member
    split_ifs at member
    · exact columns.valid rank entry (List.mem_of_mem_erase member)
    · exact columns.valid rank entry member
  · unfold Live.dealloc
    split_ifs
    · exact (columns.apart rank).sublist List.erase_sublist
    · exact columns.apart rank

theorem columns_expected : ColumnsExpected :=
  ⟨⟨fun _ _ _ => by simp, fun _ _ member => by simp at member, fun _ => List.Pairwise.nil⟩,
    fun _ _ columns _ _ _ first _ second low high low' high' => columns.only first second low high low' high'⟩

end AMDGPU.Lowering.Rows
