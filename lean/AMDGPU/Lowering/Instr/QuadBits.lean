import AMDGPU.Lowering.Instr.FieldRows
import AMDGPU.Lowering.Instr.Quad
import AMDGPU.Lowering.Instr.QuadBitsSpec

/-! Proofs for the shifts, bit fields and bit counts on 128 bits. -/

namespace AMDGPU.Lowering.Rows

/-- The value of four words, the low one first. -/
def fourWords (a b c d : Word) : BitVec 128 := (d ++ c) ++ (b ++ a)

theorem fourWords_nat (a b c d : Word) : (fourWords a b c d).toNat = joined [a.toNat, b.toNat, c.toNat, d.toNat] := by
  have := a.isLt
  have := b.isLt
  have append : ∀ high low : BitVec 64, (high ++ low : BitVec 128).toNat = low.toNat + 2 ^ 64 * high.toNat := by
    intro high low
    rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt low.isLt, Nat.add_comm]
  rw [fourWords, append, wide_append, wide_append]
  simp only [joined]
  ring

/-- The words of a 128-bit value. -/
def wordsOf (value : BitVec 128) : List Word :=
  let (low, high) := (value.extractLsb' 0 64, value.extractLsb' 64 64)
  [low.extractLsb' 0 32, low.extractLsb' 32 32, high.extractLsb' 0 32, high.extractLsb' 32 32]

theorem fourWords_wordsOf (value : BitVec 128) :
    fourWords ((wordsOf value).getD 0 0) ((wordsOf value).getD 1 0) ((wordsOf value).getD 2 0)
      ((wordsOf value).getD 3 0) = value := by
  change ((value.extractLsb' 64 64).extractLsb' 32 32 ++ (value.extractLsb' 64 64).extractLsb' 0 32) ++
    ((value.extractLsb' 0 64).extractLsb' 32 32 ++ (value.extractLsb' 0 64).extractLsb' 0 32) = value
  rw [join_words, join_words]
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rw [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  by_cases low : i < 64
  · simp [low]
  · simp [low, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

/-- The registers of a result whose words are those of `value`. -/
theorem values_wordsOf (value : BitVec 128) : values quad (wordsOf value) = quadWords value.toNat := by
  refine words_of_value ?_
  rw [← fourWords_nat]
  exact congrArg BitVec.toNat (fourWords_wordsOf value)

/-! ### Shifts -/

/-- `VShift64` on an amount below 64. -/
theorem not_amount (n : Word) (small : n.toNat < 64) : (VOp1.not.eval n).toNat % 64 = 63 - n.toNat := by
  change (~~~n).toNat % 64 = _
  rw [BitVec.toNat_not]
  omega

theorem left_halves (low high : BitVec 64) (n : Nat) :
    ((high ++ low : BitVec 128) <<< n).extractLsb' 0 64 = (if n < 64 then low <<< (n % 64) else 0) ∧
    ((high ++ low : BitVec 128) <<< n).extractLsb' 64 64 =
      if n < 128 then (if n < 64 then high <<< (n % 64) ||| (low >>> 1) >>> (63 - n) else low <<< (n % 64)) else 0 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i bound
  · rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
    by_cases less : n < 64
    · simp only [less, ite_true, BitVec.getLsbD_shiftLeft, Nat.mod_eq_of_lt less]
      by_cases below : i < n
      · simp [below]
      · simp [below, bound, show i - n < 64 by omega, show i < 128 by omega]
    · simp [less, show i < n by omega]
  · rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
    by_cases inside : n < 128
    · by_cases less : n < 64
      · simp only [inside, less, ite_true, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
          Nat.mod_eq_of_lt less]
        by_cases below : i < n
        · simp [below, bound, show 64 + i < 128 by omega, show ¬64 + i < n by omega, show 64 + i - n < 64 by omega,
            show 1 + (63 - n + i) = 64 + i - n by omega]
        · simp [below, bound, show 64 + i < 128 by omega, show ¬64 + i < n by omega, show ¬64 + i - n < 64 by omega,
            show 64 + i - n - 64 = i - n by omega, show 64 ≤ 1 + (63 - n + i) by omega]
      · simp only [inside, less, ite_true, ite_false, BitVec.getLsbD_shiftLeft]
        by_cases below : i < n - 64
        · simp [show 64 + i < n by omega, show i < n % 64 by omega]
        · simp [bound, show 64 + i < 128 by omega, show ¬64 + i < n by omega, show ¬i < n % 64 by omega,
            show 64 + i - n < 64 by omega, show 64 + i - n = i - n % 64 by omega,
            show ¬64 ≤ i - n % 64 by omega]
    · simp [inside, show 64 + i < n by omega]

/-- A right shift of either kind. -/
def shiftRight {w : Nat} (signed : Bool) (value : BitVec w) (n : Nat) : BitVec w :=
  if signed then value.sshiftRight n else value >>> n

def fillBit {w : Nat} (signed : Bool) (value : BitVec w) : Bool := signed && value.msb

theorem shiftRight_bit {w : Nat} (signed : Bool) (value : BitVec w) (n i : Nat) (bound : i < w) :
    (shiftRight signed value n).getLsbD i = if n + i < w then value.getLsbD (n + i) else fillBit signed value := by
  cases signed
  · simp only [shiftRight, fillBit, Bool.false_eq_true, ite_false, Bool.false_and, BitVec.getLsbD_ushiftRight]
    split_ifs with inside
    · rfl
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  · simp only [shiftRight, fillBit, ite_true, Bool.true_and, BitVec.getLsbD_sshiftRight]
    simp [bound, show ¬w ≤ i by omega]

theorem right_halves (signed : Bool) (low high : BitVec 64) (n : Nat) :
    (shiftRight signed (high ++ low : BitVec 128) n).extractLsb' 0 64 =
      (if n < 128 then (if n < 64 then low >>> (n % 64) ||| (high <<< 1) <<< (63 - n)
        else shiftRight signed high (n % 64)) else BitVec.fill 64 (fillBit signed high)) ∧
    (shiftRight signed (high ++ low : BitVec 128) n).extractLsb' 64 64 =
      if n < 64 then shiftRight signed high (n % 64) else BitVec.fill 64 (fillBit signed high) := by
  have top : fillBit signed (high ++ low : BitVec 128) = fillBit signed high := by
    simp only [fillBit, BitVec.msb_append]
    simp
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i bound
  · rw [BitVec.getLsbD_extractLsb', shiftRight_bit _ _ _ _ (by omega), top]
    by_cases inside : n < 128
    · by_cases less : n < 64
      · simp only [inside, less, ite_true, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
          Nat.mod_eq_of_lt less]
        rw [ite_eq_left (show n + (0 + i) < 64 + 64 by omega), BitVec.getLsbD_append]
        by_cases below : n + i < 64
        · simp [below, bound, show i < 63 - n ∨ i - (63 - n) < 1 by omega]
          intro h1 h2
          omega
        · simp [below, bound, show ¬i < 63 - n by omega, show ¬i - (63 - n) < 1 by omega,
            show i - (63 - n) - 1 = n + i - 64 by omega, show 64 ≤ n + i by omega, show i - (63 - n) < 64 by omega]
      · simp only [inside, less, ite_true, ite_false]
        rw [shiftRight_bit _ _ _ _ bound, BitVec.getLsbD_append]
        by_cases below : n + i < 128
        · simp [below, bound, show ¬n + i < 64 by omega, show n % 64 + i < 64 by omega, show n + i - 64 = n % 64 + i by omega]
        · simp [below, bound, show ¬n % 64 + i < 64 by omega]
    · simp [inside, bound, show ¬n + i < 128 by omega, BitVec.getLsbD_fill]
  · rw [BitVec.getLsbD_extractLsb', shiftRight_bit _ _ _ _ (by omega), top]
    by_cases less : n < 64
    · simp only [less, ite_true]
      rw [shiftRight_bit _ _ _ _ bound, BitVec.getLsbD_append, Nat.mod_eq_of_lt less]
      by_cases below : n + i < 64
      · simp [below, bound, show n + (64 + i) < 128 by omega, show ¬n + (64 + i) < 64 by omega,
          show n + (64 + i) - 64 = n + i by omega]
      · simp [below, bound, show ¬n + (64 + i) < 128 by omega]
    · simp [less, bound, show ¬n + (64 + i) < 128 by omega, BitVec.getLsbD_fill]

/-! ### The steps of the shifts, at any place in a code -/

theorem new_word (words new : List Word) {first : Nat} (size : words.length = first) (k : Nat) :
    (words ++ new).getD (first + k) 0 = new.getD k 0 := by
  subst size
  simp [List.getD, List.getElem?_append_right]

theorem new_word_zero (words new : List Word) {first : Nat} (size : words.length = first) :
    (words ++ new).getD first 0 = new.getD 0 0 := new_word words new size 0

theorem new_mask (masks new : List Bool) {first : Nat} (size : masks.length = first) (k : Nat) :
    (masks ++ new).getD (first + k) false = new.getD k false := by
  subst size
  simp [List.getD, List.getElem?_append_right]

theorem new_mask_zero (masks new : List Bool) {first : Nat} (size : masks.length = first) :
    (masks ++ new).getD first false = new.getD 0 false := new_mask masks new size 0

/-- `a` has the value `value` from this place in the code on. -/
def Reads (sources : List Word) (words : List Word) (a : Arg) (value : Word) : Prop :=
  ∀ (more : List Word) (masks : List Bool), a.eval sources ⟨words ++ more, masks⟩ = value

theorem reads_source (sources words : List Word) (k : Nat) : Reads sources words (.src k) (sources.getD k 0) :=
  fun _ _ => rfl

theorem reads_literal (sources words : List Word) (value : Word) : Reads sources words (.lit value) value := fun _ _ => rfl

theorem reads_word (sources words : List Word) {k : Nat} (inside : k < words.length) :
    Reads sources words (.tmp k) (words.getD k 0) := by
  intro more masks
  change (words ++ more).getD k 0 = _
  simp [List.getD, List.getElem?_append_left inside]

theorem Reads.append {sources words : List Word} {a : Arg} {value : Word} (reads : Reads sources words a value)
    (more : List Word) : Reads sources (words ++ more) a value := by
  intro rest masks
  rw [List.append_assoc]
  exact reads _ masks

theorem or_low (x y : BitVec 64) : VOp2.or.eval (x.extractLsb' 0 32) (y.extractLsb' 0 32) = (x ||| y).extractLsb' 0 32 :=
  BitVec.extractLsb'_or.symm

theorem or_high (x y : BitVec 64) :
    VOp2.or.eval (x.extractLsb' 32 32) (y.extractLsb' 32 32) = (x ||| y).extractLsb' 32 32 :=
  BitVec.extractLsb'_or.symm

theorem fourWords_halves (low high : BitVec 64) :
    fourWords (low.extractLsb' 0 32) (low.extractLsb' 32 32) (high.extractLsb' 0 32) (high.extractLsb' 32 32) =
      high ++ low := by
  rw [fourWords, join_words, join_words]

theorem halves (value : BitVec 128) : value.extractLsb' 64 64 ++ value.extractLsb' 0 64 = value := by
  have same := fourWords_wordsOf value
  change ((value.extractLsb' 64 64).extractLsb' 32 32 ++ (value.extractLsb' 64 64).extractLsb' 0 32) ++
    ((value.extractLsb' 0 64).extractLsb' 32 32 ++ (value.extractLsb' 0 64).extractLsb' 0 32) = value at same
  rwa [join_words, join_words] at same

theorem tmp_eval (sources : List Word) (env : Env) (k : Nat) : (Arg.tmp k).eval sources env = env.words.getD k 0 := rfl

theorem lit_eval (sources : List Word) (env : Env) (value : Word) : (Arg.lit value).eval sources env = value := rfl

theorem mask_tmp_eval (bits : List Bool) (env : Env) (k : Nat) :
    (MaskArg.tmp k).eval bits env = env.masks.getD k false := rfl

section Steps

variable (sources : List Word) (bits : List Bool) (words : List Word) (masks : List Bool)

theorem quad_left_steps {first firstMask : Nat} (wordCount : words.length = first) (maskCount : masks.length = firstMask)
    {a : Nat → Arg} {amount : Arg} {n x₀ x₁ x₂ x₃ : Word} (readAmount : Reads sources words amount n)
    (read₀ : Reads sources words (a 0) x₀) (read₁ : Reads sources words (a 1) x₁)
    (read₂ : Reads sources words (a 2) x₂) (read₃ : Reads sources words (a 3) x₃) :
    ∃ (new : List Word) (newMasks : List Bool), new.length = 21 ∧ newMasks.length = 2 ∧
      evalSteps sources bits true ⟨words, masks⟩ (quadLeft first firstMask a amount) = ⟨words ++ new, masks ++ newMasks⟩ ∧
      fourWords (new.getD 15 0) (new.getD 16 0) (new.getD 19 0) (new.getD 20 0) = fourWords x₀ x₁ x₂ x₃ <<< n.toNat := by
  have start : (⟨words, masks⟩ : Env) = ⟨words ++ [], masks ++ []⟩ := by simp only [List.append_nil]
  rw [start]
  simp only [Reads] at readAmount read₀ read₁ read₂ read₃
  simp only [quadLeft, evalSteps, op1_eval, op2_eval, select_eval, shift_eval, cmp_eval, wideWords, List.append_assoc,
    List.cons_append, List.nil_append, readAmount, read₀, read₁, read₂, read₃, tmp_eval, lit_eval, mask_tmp_eval, Nat.add_assoc,
    Nat.reduceAdd, new_word words _ wordCount, new_word_zero words _ wordCount, new_mask masks _ maskCount,
    new_mask_zero masks _ maskCount, List.getD_cons_zero, List.getD_cons_succ, Bool.true_and]
  refine ⟨_, _, rfl, rfl, rfl, ?_⟩
  have move : ∀ x : Word, VOp1.mov.eval x = x := fun _ => rfl
  simp only [List.getD_cons_zero, List.getD_cons_succ, or_low, or_high, join_words, below_limit, move]
  rw [← halves (fourWords x₀ x₁ x₂ x₃ <<< n.toNat), show fourWords x₀ x₁ x₂ x₃ = (x₃ ++ x₂) ++ (x₁ ++ x₀) from rfl,
    (left_halves _ _ _).1, (left_halves _ _ _).2]
  have limit : (64 : Word).toNat = 64 := rfl
  have whole : (128 : Word).toNat = 128 := rfl
  simp only [limit, whole, decide_eq_true_eq]
  by_cases less : n.toNat < 64
  · have crossing : VShift64.lshr.eval (VOp1.not.eval n) (VShift64.lshr.eval 1 (x₁ ++ x₀)) =
        ((x₁ ++ x₀) >>> 1) >>> (63 - n.toNat) := by
      change ((x₁ ++ x₀) >>> 1) >>> ((VOp1.not.eval n).toNat % 64) = _
      rw [not_amount n less]
    simp only [less, show n.toNat < 128 by omega, ite_true, crossing]
    exact fourWords_halves _ _
  · by_cases inside : n.toNat < 128
    · simp only [less, inside, ite_true, ite_false]
      exact fourWords_halves 0 _
    · simp only [less, inside, ite_false]
      exact fourWords_halves 0 0

theorem fill_words (value : Bool) : BitVec.fill 64 value = BitVec.fill 32 value ++ BitVec.fill 32 value := by
  cases value <;> decide

theorem sign_fill (signed : Bool) (x₂ x₃ : Word) :
    VOp2.ashrrev.eval 31 (if signed then x₃ else 0) = BitVec.fill 32 (fillBit signed (x₃ ++ x₂)) := by
  cases signed
  · simp only [fillBit, Bool.false_and, Bool.false_eq_true, ite_false]
    decide
  · have top : fillBit true (x₃ ++ x₂) = x₃.msb := by
      rw [fillBit, Bool.true_and, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
      exact BitVec.getLsbD_append
    rw [top]
    change x₃.sshiftRight 31 = _
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_fill, BitVec.msb_eq_getLsbD_last]
    by_cases zero : i = 0
    · simp [zero]
    · simp [bound, show ¬31 + i < 32 by omega, BitVec.msb_eq_getLsbD_last]

theorem fill_low (value : Bool) : (BitVec.fill 64 value).extractLsb' 0 32 = BitVec.fill 32 value := by cases value <;> decide

theorem fill_high (value : Bool) : (BitVec.fill 64 value).extractLsb' 32 32 = BitVec.fill 32 value := by
  cases value <;> decide

theorem quad_right_steps (signed : Bool) {first firstMask : Nat} (wordCount : words.length = first)
    (maskCount : masks.length = firstMask) {a : Nat → Arg} {amount : Arg} {n x₀ x₁ x₂ x₃ : Word}
    (readAmount : Reads sources words amount n) (read₀ : Reads sources words (a 0) x₀)
    (read₁ : Reads sources words (a 1) x₁) (read₂ : Reads sources words (a 2) x₂)
    (read₃ : Reads sources words (a 3) x₃) :
    ∃ (new : List Word) (newMasks : List Bool), new.length = 22 ∧ newMasks.length = 2 ∧
      evalSteps sources bits true ⟨words, masks⟩ (quadRight signed first firstMask a amount) =
        ⟨words ++ new, masks ++ newMasks⟩ ∧
      fourWords (new.getD 20 0) (new.getD 21 0) (new.getD 18 0) (new.getD 19 0) =
        shiftRight signed (fourWords x₀ x₁ x₂ x₃) n.toNat := by
  have start : (⟨words, masks⟩ : Env) = ⟨words ++ [], masks ++ []⟩ := by simp only [List.append_nil]
  rw [start]
  have top : Reads sources words (if signed then a 3 else .lit 0) (if signed then x₃ else 0) := by
    cases signed
    · exact fun _ _ => rfl
    · exact read₃
  simp only [Reads] at readAmount read₀ read₁ read₂ read₃ top
  simp only [quadRight, evalSteps, op1_eval, op2_eval, select_eval, shift_eval, cmp_eval, wideWords, List.append_assoc,
    List.cons_append, List.nil_append, readAmount, read₀, read₁, read₂, read₃, top, tmp_eval, lit_eval, mask_tmp_eval,
    Nat.add_assoc, Nat.reduceAdd, new_word words _ wordCount, new_word_zero words _ wordCount,
    new_mask masks _ maskCount, new_mask_zero masks _ maskCount, List.getD_cons_zero, List.getD_cons_succ, Bool.true_and]
  refine ⟨_, _, rfl, rfl, rfl, ?_⟩
  have move : ∀ x : Word, VOp1.mov.eval x = x := fun _ => rfl
  simp only [List.getD_cons_zero, List.getD_cons_succ, or_low, or_high, join_words, below_limit, move,
    sign_fill signed x₂ x₃]
  rw [← halves (shiftRight signed (fourWords x₀ x₁ x₂ x₃) n.toNat),
    show fourWords x₀ x₁ x₂ x₃ = (x₃ ++ x₂) ++ (x₁ ++ x₀) from rfl, (right_halves _ _ _ _).1, (right_halves _ _ _ _).2]
  have limit : (64 : Word).toNat = 64 := rfl
  have whole : (128 : Word).toNat = 128 := rfl
  have shifted : (if signed then VShift64.ashr else .lshr).eval n (x₃ ++ x₂) =
      shiftRight signed (x₃ ++ x₂) (n.toNat % 64) := by cases signed <;> rfl
  simp only [limit, whole, decide_eq_true_eq, shifted]
  by_cases less : n.toNat < 64
  · have crossing : VShift64.lshl.eval (VOp1.not.eval n) (VShift64.lshl.eval 1 (x₃ ++ x₂)) =
        ((x₃ ++ x₂) <<< 1) <<< (63 - n.toNat) := by
      change ((x₃ ++ x₂) <<< 1) <<< ((VOp1.not.eval n).toNat % 64) = _
      rw [not_amount n less]
    simp only [less, show n.toNat < 128 by omega, ite_true, crossing]
    exact fourWords_halves _ _
  · by_cases inside : n.toNat < 128
    · simp only [less, inside, ite_true, ite_false, ← fill_low (fillBit signed (x₃ ++ x₂))]
      conv_lhs => rw [fourWords]
      rw [join_words, fill_low, ← fill_words]
    · simp only [less, inside, ite_false]
      conv_lhs => rw [fourWords]
      rw [← fill_words]

end Steps

end AMDGPU.Lowering.Rows
