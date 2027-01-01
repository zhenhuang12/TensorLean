import AMDGPU.Lowering.Instr.ConvertCellSpec
import AMDGPU.Lowering.Instr.UnaryRows

namespace AMDGPU.Lowering.Rows

/-- The word of `extendStep`. -/
def extendWord (kind : IntegerKind) (word : Nat → Word) (k : Nat) : Word :=
  let low : Word := match kind.width with
    | .w8 => extendedByte kind.signed (word 0)
    | .w16 => extended kind.signed (word 0)
    | .w32 => word 0
    | .w64 => word 1
    | .w128 => word 3
  if 32 * k < kind.width.bits then (if k + 1 = kind.width.regs then low else word k)
  else if kind.signed then VOp2.ashrrev.eval 31 low else 0

theorem sign_fill (a : Word) : (VOp2.ashrrev.eval 31 a).toNat = if 2 ^ 31 ≤ a.toNat then 2 ^ 32 - 1 else 0 := by
  have value : (VOp2.ashrrev.eval 31 a).toInt = a.toInt / 2 ^ 31 := by
    change (a.sshiftRight 31).toInt = _
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rfl
  have := a.isLt
  have := (VOp2.ashrrev.eval 31 a).isLt
  rw [toInt_cases, toInt_cases] at value
  split_ifs at value ⊢ <;> omega

theorem byte_word (signed : Bool) (a : Word) :
    (extendedByte signed a).toNat = (IntegerKind.read ⟨signed, .w8⟩ a.toNat % 2 ^ 32).toNat := by
  have value := extended_byte signed a
  have := a.isLt
  have := (extendedByte signed a).isLt
  cases signed <;> simp only [reading, byteValue, toInt_cases, IntegerKind.read, IntegerWidth.bits, Bool.false_eq_true, false_and, true_and, ite_false, ite_true] at value ⊢
  · omega
  · split_ifs at value ⊢ <;> omega

theorem half_word (signed : Bool) (a : Word) :
    (extended signed a).toNat = (IntegerKind.read ⟨signed, .w16⟩ a.toNat % 2 ^ 32).toNat := by
  have value := extended_reading signed a
  have := a.isLt
  have := (extended signed a).isLt
  cases signed <;> simp only [reading, IntType.read, RegWidth.toSigned, RegWidth.bits, toInt_cases, IntegerKind.read, IntegerWidth.bits,
    Bool.false_eq_true, false_and, true_and, ite_false, ite_true] at value ⊢
  · omega
  · split_ifs at value ⊢ <;> omega

/-- The value of the first four words. -/
def fourWords (word : Nat → Word) : ℤ :=
  (word 0).toNat + 2 ^ 32 * (word 1).toNat + 2 ^ 64 * (word 2).toNat + 2 ^ 96 * (word 3).toNat

/-- The words of an integer that one word determines. -/
theorem split_low {value : ℤ} {low : Word} (is : low.toNat = (value % 2 ^ 32).toNat) (range : -2 ^ 31 ≤ value ∧ value < 2 ^ 31) (k : Nat) (upper : 0 < k)
    (small : k < 4) : (value / 2 ^ (32 * k) % 2 ^ 32).toNat = if 2 ^ 31 ≤ low.toNat then 2 ^ 32 - 1 else 0 := by
  rw [is]
  interval_cases k <;> norm_num <;> split_ifs <;> omega

theorem extend_byte (signed : Bool) (word : Nat → Word) (k : Nat) (small : k < 4) :
    (extendWord ⟨signed, .w8⟩ word k).toNat = (IntegerKind.read ⟨signed, .w8⟩ (fourWords word) / 2 ^ (32 * k) % 2 ^ 32).toNat := by
  have same : IntegerKind.read ⟨signed, .w8⟩ (fourWords word) = IntegerKind.read ⟨signed, .w8⟩ (word 0).toNat := by
    have low : fourWords word % 2 ^ 8 = ((word 0).toNat : ℤ) % 2 ^ 8 := by unfold fourWords; omega
    cases signed <;> simp only [IntegerKind.read, IntegerWidth.bits, Bool.false_eq_true, false_and, true_and, ite_false, ite_true] <;>
      (try split_ifs) <;> omega
  have value := byte_word signed (word 0)
  rw [same]
  rcases Nat.eq_zero_or_pos k with rfl | upper
  · rw [Nat.mul_zero, pow_zero, Int.ediv_one, ← value]; rfl
  · have beyond : ¬32 * k < 8 := by omega
    have range : -2 ^ 31 ≤ IntegerKind.read ⟨signed, .w8⟩ (word 0).toNat ∧ IntegerKind.read ⟨signed, .w8⟩ (word 0).toNat < 2 ^ 31 := by
      simp only [IntegerKind.read, IntegerWidth.bits]
      split_ifs <;> omega
    have positive : signed = false → 0 ≤ IntegerKind.read ⟨signed, .w8⟩ (word 0).toNat ∧ IntegerKind.read ⟨signed, .w8⟩ (word 0).toNat < 2 ^ 31 := by
      rintro rfl
      simp only [IntegerKind.read, IntegerWidth.bits, Bool.false_eq_true, false_and, ite_false]
      omega
    rw [split_low value range k upper small]
    simp only [extendWord, IntegerWidth.bits, beyond, ite_false]
    cases signed with
    | true => simp only [ite_true]; exact sign_fill _
    | false =>
      have := positive rfl
      simp only [Bool.false_eq_true, ite_false]
      rw [ite_eq_right (by omega)]
      rfl

theorem extend_half (signed : Bool) (word : Nat → Word) (k : Nat) (small : k < 4) :
    (extendWord ⟨signed, .w16⟩ word k).toNat = (IntegerKind.read ⟨signed, .w16⟩ (fourWords word) / 2 ^ (32 * k) % 2 ^ 32).toNat := by
  have same : IntegerKind.read ⟨signed, .w16⟩ (fourWords word) = IntegerKind.read ⟨signed, .w16⟩ (word 0).toNat := by
    have low : fourWords word % 2 ^ 16 = ((word 0).toNat : ℤ) % 2 ^ 16 := by unfold fourWords; omega
    cases signed <;> simp only [IntegerKind.read, IntegerWidth.bits, Bool.false_eq_true, false_and, true_and, ite_false, ite_true] <;>
      (try split_ifs) <;> omega
  have value := half_word signed (word 0)
  rw [same]
  rcases Nat.eq_zero_or_pos k with rfl | upper
  · rw [Nat.mul_zero, pow_zero, Int.ediv_one, ← value]; rfl
  · have beyond : ¬32 * k < 16 := by omega
    have range : -2 ^ 31 ≤ IntegerKind.read ⟨signed, .w16⟩ (word 0).toNat ∧ IntegerKind.read ⟨signed, .w16⟩ (word 0).toNat < 2 ^ 31 := by
      simp only [IntegerKind.read, IntegerWidth.bits]
      split_ifs <;> omega
    have positive : signed = false → 0 ≤ IntegerKind.read ⟨signed, .w16⟩ (word 0).toNat ∧ IntegerKind.read ⟨signed, .w16⟩ (word 0).toNat < 2 ^ 31 := by
      rintro rfl
      simp only [IntegerKind.read, IntegerWidth.bits, Bool.false_eq_true, false_and, ite_false]
      omega
    rw [split_low value range k upper small]
    simp only [extendWord, IntegerWidth.bits, beyond, ite_false]
    cases signed with
    | true => simp only [ite_true]; exact sign_fill _
    | false =>
      have := positive rfl
      simp only [Bool.false_eq_true, ite_false]
      rw [ite_eq_right (by omega)]
      rfl

theorem zero_word : (0 : Word).toNat = 0 := rfl

theorem extend_single (signed : Bool) (word : Nat → Word) (k : Nat) (small : k < 4) :
    (extendWord ⟨signed, .w32⟩ word k).toNat = (IntegerKind.read ⟨signed, .w32⟩ (fourWords word) / 2 ^ (32 * k) % 2 ^ 32).toNat := by
  have b0 := (word 0).isLt
  have b1 := (word 1).isLt
  have b2 := (word 2).isLt
  have b3 := (word 3).isLt
  have fill := sign_fill (word 0)
  have zero := zero_word
  interval_cases k <;> cases signed <;>
    norm_num [extendWord, IntegerKind.read, IntegerWidth.bits, IntegerWidth.regs, fourWords, fill, zero] <;>
    (try split_ifs) <;> omega

theorem extend_pair (signed : Bool) (word : Nat → Word) (k : Nat) (small : k < 4) :
    (extendWord ⟨signed, .w64⟩ word k).toNat = (IntegerKind.read ⟨signed, .w64⟩ (fourWords word) / 2 ^ (32 * k) % 2 ^ 32).toNat := by
  have b0 := (word 0).isLt
  have b1 := (word 1).isLt
  have b2 := (word 2).isLt
  have b3 := (word 3).isLt
  have fill := sign_fill (word 1)
  have zero := zero_word
  interval_cases k <;> cases signed <;>
    norm_num [extendWord, IntegerKind.read, IntegerWidth.bits, IntegerWidth.regs, fourWords, fill, zero] <;>
    (try split_ifs) <;> omega

theorem extend_quad (signed : Bool) (word : Nat → Word) (k : Nat) (small : k < 4) :
    (extendWord ⟨signed, .w128⟩ word k).toNat = (IntegerKind.read ⟨signed, .w128⟩ (fourWords word) / 2 ^ (32 * k) % 2 ^ 32).toNat := by
  have b0 := (word 0).isLt
  have b1 := (word 1).isLt
  have b2 := (word 2).isLt
  have b3 := (word 3).isLt
  have fill := sign_fill (word 3)
  have zero := zero_word
  interval_cases k <;> cases signed <;>
    norm_num [extendWord, IntegerKind.read, IntegerWidth.bits, IntegerWidth.regs, fourWords, fill, zero] <;>
    (try split_ifs) <;> omega

theorem extend_word (kind : IntegerKind) (word : Nat → Word) (k : Nat) (small : k < 4) :
    (extendWord kind word k).toNat = (kind.read (fourWords word) / 2 ^ (32 * k) % 2 ^ 32).toNat := by
  obtain ⟨signed, width⟩ := kind
  cases width with
  | w8 => exact extend_byte signed word k small
  | w16 => exact extend_half signed word k small
  | w32 => exact extend_single signed word k small
  | w64 => exact extend_pair signed word k small
  | w128 => exact extend_quad signed word k small

theorem evalSteps_append (sources : List Word) (bits : List Bool) (active : Bool) (first second : List Step) :
    ∀ env, evalSteps sources bits active env (first ++ second) = evalSteps sources bits active (evalSteps sources bits active env first) second := by
  induction first with
  | nil => intro env; rfl
  | cons step rest known => intro env; exact known _

theorem source_stage (kind : IntegerKind) (count : Nat) (counts : count = 1 ∨ count = 2 ∨ count = 4) (words : List Word) :
    evalSteps words [] true {} ((List.range count).map (extendStep kind .src (.tmp (kind.width.regs - 1)))) =
      ⟨(List.range count).map (extendWord kind (words.getD · 0)), []⟩ := by
  obtain ⟨signed, width⟩ := kind
  rcases counts with rfl | rfl | rfl <;> cases signed <;> cases width <;> rfl

theorem result_stage (kind : IntegerKind) (count : Nat) (counts : count = 1 ∨ count = 2 ∨ count = 4) (sources : List Word) (word : Nat → Word) :
    evalSteps sources [] true ⟨(List.range count).map word, []⟩
        ((List.range count).map (extendStep kind .tmp (.tmp (count + kind.width.regs - 1)))) =
      ⟨(List.range count).map word ++ (List.range count).map (extendWord kind word), []⟩ := by
  obtain ⟨signed, width⟩ := kind
  rcases counts with rfl | rfl | rfl <;> cases signed <;> cases width <;> rfl

/-- The steps give the words. -/
theorem convert_cell_eval (source result : IntegerKind) (count : Nat) (counts : count = 1 ∨ count = 2 ∨ count = 4) (words : List Word) :
    (convertCell source result count).eval words [] =
      ((List.range count).map (extendWord result (extendWord source (words.getD · 0))), []) := by
  have steps : evalSteps words [] true {} (convertCell source result count).steps =
      ⟨(List.range count).map (extendWord source (words.getD · 0)) ++
        (List.range count).map (extendWord result (extendWord source (words.getD · 0))), []⟩ := by
    unfold convertCell
    rw [evalSteps_append, source_stage source count counts, result_stage result count counts]
  unfold Code.eval
  simp only [steps]
  refine congrArg (·, []) ?_
  rcases counts with rfl | rfl | rfl <;> rfl

theorem regs_cases (width : IntegerWidth) : width.regs = 1 ∨ width.regs = 2 ∨ width.regs = 4 := by cases width <;> simp [IntegerWidth.regs]

theorem regCount_words (count : Nat) : regCount (List.replicate count .w32) = count := by
  simp [regCount, RegWidth.regs]

theorem values_words : ∀ words : List Word, values (List.replicate words.length .w32) words = words.map BitVec.toNat
  | [] => rfl
  | word :: rest => by
    rw [List.length_cons, List.replicate_succ, values, List.map_cons]
    exact congrArg (word.toNat :: ·) (values_words rest)

/-- The low bits of the words of an integer. -/
theorem four_low (z : ℤ) (word : Nat → Word) (count : Nat) (counts : count = 1 ∨ count = 2 ∨ count = 4)
    (is : ∀ k < count, (word k).toNat = (z / 2 ^ (32 * k) % 2 ^ 32).toNat) : fourWords word % 2 ^ (32 * count) = z % 2 ^ (32 * count) := by
  unfold fourWords
  have first := is 0 (by omega)
  rcases counts with rfl | rfl | rfl
  · norm_num at first ⊢; omega
  · have second := is 1 (by omega)
    norm_num at first second ⊢; omega
  · have second := is 1 (by omega)
    have third := is 2 (by omega)
    have fourth := is 3 (by omega)
    norm_num at first second third fourth ⊢; omega

/-- Only the low bits are read. -/
theorem read_low (kind : IntegerKind) (x y : ℤ) (count : Nat) (enough : kind.width.bits ≤ 32 * count) (same : x % 2 ^ (32 * count) = y % 2 ^ (32 * count)) :
    kind.read x = kind.read y := by
  have low : x % 2 ^ kind.width.bits = y % 2 ^ kind.width.bits := by
    have divides : (2 : ℤ) ^ kind.width.bits ∣ 2 ^ (32 * count) := pow_dvd_pow 2 enough
    rw [← Int.emod_emod_of_dvd x divides, same, Int.emod_emod_of_dvd y divides]
  simp only [IntegerKind.read, low]

theorem joined_four : ∀ words : List Word, words.length ≤ 4 → joinWords (words.map BitVec.toNat) = fourWords (words.getD · 0)
  | [], _ => by simp [joinWords, fourWords]
  | [a], _ => by simp [joinWords, fourWords]
  | [a, b], _ => by simp [joinWords, fourWords]
  | [a, b, c], _ => by simp [joinWords, fourWords]; ring
  | [a, b, c, d], _ => by simp [joinWords, fourWords]; ring
  | _ :: _ :: _ :: _ :: _ :: _, long => by simp at long; omega

theorem convert_cell_expected : ConvertCellExpected := by
  intro source result held target wide fits
  have counts := regs_cases target
  have room : result.width.bits ≤ 32 * target.regs := by
    revert fits
    cases target <;> cases result.width <;> decide
  have few : target.regs ≤ 4 := by cases target <;> decide
  refine implements ?closed (by simp [convertCell, regCount_words]) ?small ?correct
  case closed =>
    obtain ⟨signed, width⟩ := source
    obtain ⟨signed', width'⟩ := result
    cases target <;> cases signed <;> cases width <;> cases signed' <;> cases width' <;> first | decide | exact absurd fits (by decide)
  case small =>
    obtain ⟨signed, width⟩ := source
    obtain ⟨signed', width'⟩ := result
    cases target <;> cases signed <;> cases width <;> cases signed' <;> cases width' <;> decide
  case correct =>
    intro sources bits count none_ expected gives
    obtain rfl := List.eq_nil_of_length_eq_zero none_
    rw [regCount_words] at count
    have known := values_words sources
    rw [count] at known
    rw [known] at gives
    obtain rfl := Option.some.inj gives
    rw [convert_cell_eval source result target.regs counts]
    refine ⟨?_, rfl⟩
    have listed := values_words ((List.range target.regs).map (extendWord result (extendWord source (sources.getD · 0))))
    rw [List.length_map, List.length_range] at listed
    rw [listed, splitWords, List.map_map]
    refine List.map_congr_left fun k member => ?_
    have small := List.mem_range.mp member
    rw [Function.comp_apply, extend_word _ _ _ (by omega)]
    have same := four_low (source.read (joinWords (sources.map BitVec.toNat))) (extendWord source (sources.getD · 0)) target.regs counts fun j less => by
      rw [extend_word _ _ _ (by omega), joined_four sources (by rw [count]; cases held <;> decide)]
    rw [read_low result _ _ target.regs room same]

end AMDGPU.Lowering.Rows
