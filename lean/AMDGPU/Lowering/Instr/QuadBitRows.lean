import AMDGPU.Lowering.Instr.QuadBits

/-! The PTX shifts, bit fields and bit counts on 128 bits, from the steps in `QuadBits`. -/

namespace AMDGPU.Lowering.Rows

theorem reads_new (sources words new : List Word) {first : Nat} (size : words.length = first) {k : Nat}
    (inside : k < new.length) : Reads sources (words ++ new) (.tmp (first + k)) (new.getD k 0) := by
  have reads := reads_word sources (words ++ new) (k := first + k) (by simp [size, inside])
  rwa [new_word words new size] at reads

theorem values_four {w x y z : Word} {value : BitVec 128} (same : fourWords w x y z = value) :
    values quad [w, x, y, z] = quadWords value.toNat := by
  refine words_of_value ?_
  rw [← fourWords_nat, same]

/-! ### Shifts -/

theorem shift_left_value (a : BitVec 128) (n : Nat) : (a <<< n).toNat = wrapQuad ((a.toNat : Int) * 2 ^ min n 128) := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have cast : ((a.toNat : Int) * 2 ^ min n 128) = ((a.toNat * 2 ^ min n 128 : Nat) : Int) := by push_cast; rfl
  rw [cast, wrap_nat_quad]
  rcases Nat.le_total n 128 with small | large
  · rw [Nat.min_eq_left small]
  · rw [Nat.min_eq_right large, Nat.mul_mod_left, show n = (n - 128) + 128 by omega, Nat.pow_add, ← Nat.mul_assoc,
      Nat.mul_mod_left]

/-- From 128 on only the sign is left. -/
theorem quotient_limit (x : Int) (n : Nat) (least : -2 ^ 128 ≤ x) (most : x < 2 ^ 128) :
    x / 2 ^ n = x / 2 ^ min n 128 := by
  rcases Nat.le_total n 128 with small | large
  · rw [Nat.min_eq_left small]
  · rw [Nat.min_eq_right large]
    have power : (2 : Int) ^ 128 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) large
    have quotient : ∀ d : Int, 2 ^ 128 ≤ d → x / d = if x < 0 then -1 else 0 := by
      intro d bound
      have positive : 0 < d := by linarith [show (0 : Int) < 2 ^ 128 by norm_num]
      split_ifs with negative
      · apply le_antisymm
        · have := Int.ediv_neg_of_neg_of_pos negative positive
          omega
        · rw [Int.le_ediv_iff_mul_le positive]
          linarith
      · exact Int.ediv_eq_zero_of_lt (not_lt.mp negative) (by linarith)
    rw [quotient _ power, quotient _ le_rfl]

theorem toInt_quad (a : BitVec 128) : a.toInt = readQuad true a.toNat := by
  have := a.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [readQuad, true_and]
  split_ifs <;> omega

theorem shift_right_value (signed : Bool) (a : BitVec 128) (n : Nat) :
    (shiftRight signed a n).toNat = wrapQuad (readQuad signed a.toNat / 2 ^ min n 128) := by
  have small := a.isLt
  rw [← quotient_limit _ _ (by unfold readQuad; split_ifs <;> omega) (by unfold readQuad; split_ifs <;> omega)]
  cases signed
  · change (a >>> n).toNat = wrapQuad ((a.toNat : Int) / 2 ^ n)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show ((a.toNat : Int) / 2 ^ n) = ((a.toNat / 2 ^ n : Nat) : Int) by push_cast; rfl]
    exact (wrap_small (Nat.lt_of_le_of_lt (Nat.div_le_self ..) small)).symm
  · change (a.sshiftRight n).toNat = _
    rw [← toInt_quad, wrapQuad, ← shifted_nat]
    rfl

theorem quad_shift_expected : QuadShiftExpected := by
  refine ⟨?_, fun signed => ?_⟩
  · refine implements (by decide) rfl (by decide) fun sources bits count none expected found => ?_
    obtain rfl := List.length_eq_zero_iff.mp none
    match sources, count with
    | [a, b, c, d, n], _ =>
      obtain ⟨new, masks, size, -, state, value⟩ := quad_left_steps [a, b, c, d, n] [] [] [] rfl rfl
        (reads_source [a, b, c, d, n] [] 4) (reads_source _ _ 0) (reads_source _ _ 1) (reads_source _ _ 2)
        (reads_source _ _ 3) (first := 0) (firstMask := 0) (a := quadA)
      cases found
      refine ⟨?_, rfl⟩
      have words : (quadShl.eval [a, b, c, d, n] []).1 = [new.getD 15 0, new.getD 16 0, new.getD 19 0, new.getD 20 0] := by
        simp only [quadShl, Code.eval]
        rw [show ({} : Env) = ⟨[], []⟩ from rfl, state]
        rfl
      rw [words, values_four value, shift_left_value, fourWords_nat]
      rfl
  · refine implements (by cases signed <;> decide) rfl (by cases signed <;> decide)
      fun sources bits count none expected found => ?_
    obtain rfl := List.length_eq_zero_iff.mp none
    match sources, count with
    | [a, b, c, d, n], _ =>
      obtain ⟨new, masks, size, -, state, value⟩ := quad_right_steps [a, b, c, d, n] [] [] [] signed rfl rfl
        (reads_source [a, b, c, d, n] [] 4) (reads_source _ _ 0) (reads_source _ _ 1) (reads_source _ _ 2)
        (reads_source _ _ 3) (first := 0) (firstMask := 0) (a := quadA)
      cases found
      refine ⟨?_, rfl⟩
      have words : ((quadShr signed).eval [a, b, c, d, n] []).1 =
          [new.getD 20 0, new.getD 21 0, new.getD 18 0, new.getD 19 0] := by
        simp only [quadShr, Code.eval]
        rw [show ({} : Env) = ⟨[], []⟩ from rfl, state]
        rfl
      rw [words, values_four value, shift_right_value, fourWords_nat]
      rfl

/-! ### Bit fields -/

/-- The words of `quadField`. -/
def fieldWords (position length : Word) : List Word :=
  let limited := VOp2.minU32.eval (VOp2.and.eval 255 length) 128
  [VOp2.and.eval 255 position, VOp2.and.eval 255 length, limited, VOp2.subU32.eval 128 limited]

theorem field_steps (sources : List Word) (position length : Arg) {p l : Word} (readP : Reads sources [] position p)
    (readL : Reads sources [] length l) :
    evalSteps sources [] true {} (quadField position length) = ⟨fieldWords p l, []⟩ := by
  have readP : ∀ words masks, position.eval sources ⟨words, masks⟩ = p := readP
  have readL : ∀ words masks, length.eval sources ⟨words, masks⟩ = l := readL
  simp only [quadField, evalSteps, op2_eval, readP, readL, lit_eval, tmp_eval, List.nil_append, List.cons_append]
  rfl

theorem trimmed_quad (signed : Bool) (a : BitVec 128) (p l : Nat) :
    (shiftRight signed (shiftRight signed a p <<< (128 - min l 128)) (128 - min l 128)).toNat =
      wrapQuad (quadFieldValue signed a.toNat p l) := by
  rcases Nat.eq_zero_or_pos l with rfl | positive
  · have none : shiftRight signed a p <<< (128 - min 0 128) = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [show 128 - min 0 128 = 128 by omega, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod_left]
      exact BitVec.toNat_zero.symm
    rw [none]
    have value : quadFieldValue signed a.toNat p 0 = 0 := by simp [quadFieldValue]
    have zero : ∀ n, shiftRight signed (0 : BitVec 128) n = 0 := fun n => by cases signed <;> simp [shiftRight]
    rw [value, zero, wrapQuad, Int.zero_emod]
    exact BitVec.toNat_zero
  · have value := congrArg Int.toNat (trimmed signed a p l (by omega) positive)
    rw [Int.toNat_natCast] at value
    have shifts : (shiftRight signed (shiftRight signed a p <<< (128 - min l 128)) (128 - min l 128)) =
        if signed then ((a.sshiftRight p) <<< (128 - min l 128)).sshiftRight (128 - min l 128)
        else ((a >>> p) <<< (128 - min l 128)) >>> (128 - min l 128) := by
      cases signed <;> simp only [shiftRight, ite_true, Bool.false_eq_true, ite_false]
    rw [shifts, value]
    simp only [wrapQuad, quadFieldValue, Nat.reduceSub]

theorem quad_extract (signed : Bool) (a b c d position length : Word) :
    values quad ((quadBfe signed).eval [a, b, c, d, position, length] []).1 =
      quadWords (wrapQuad (quadFieldValue signed (joined [a.toNat, b.toNat, c.toNat, d.toNat]) (position.toNat % 256)
        (length.toNat % 256))) := by
  let sources := [a, b, c, d, position, length]
  let start := fieldWords position length
  let p := VOp2.and.eval 255 position
  let k := VOp2.subU32.eval 128 (VOp2.minU32.eval (VOp2.and.eval 255 length) 128)
  obtain ⟨new₁, masks₁, size₁, maskSize₁, state₁, value₁⟩ := quad_right_steps sources [] start [] signed
    (first := 4) (firstMask := 0) rfl rfl (reads_word sources start (k := 0) (show 0 < 4 by omega))
    (reads_source _ _ 0) (reads_source _ _ 1) (reads_source _ _ 2) (reads_source _ _ 3) (a := quadA)
  obtain ⟨new₂, masks₂, size₂, maskSize₂, state₂, value₂⟩ := quad_left_steps sources [] (start ++ new₁) ([] ++ masks₁)
    (first := 26) (firstMask := 2) (by simp [size₁, start, fieldWords]) (by simp [maskSize₁])
    ((reads_word sources start (k := 3) (show 3 < 4 by omega)).append new₁)
    (reads_new sources start new₁ (first := 4) rfl (k := 20) (by omega)) (reads_new _ _ _ rfl (k := 21) (by omega))
    (reads_new _ _ _ rfl (k := 18) (by omega)) (reads_new _ _ _ rfl (k := 19) (by omega)) (a := quadRightWord 4)
  have count₂ : (start ++ new₁).length = 26 := by simp [size₁, start, fieldWords]
  obtain ⟨new₃, masks₃, size₃, maskSize₃, state₃, value₃⟩ := quad_right_steps sources [] (start ++ new₁ ++ new₂)
    ([] ++ masks₁ ++ masks₂) signed (first := 47) (firstMask := 4) (by simp [size₁, size₂, start, fieldWords])
    (by simp [maskSize₁, maskSize₂])
    (((reads_word sources start (k := 3) (show 3 < 4 by omega)).append new₁).append new₂)
    (reads_new sources (start ++ new₁) new₂ count₂ (k := 15) (by omega)) (reads_new _ _ _ count₂ (k := 16) (by omega))
    (reads_new _ _ _ count₂ (k := 19) (by omega)) (reads_new _ _ _ count₂ (k := 20) (by omega)) (a := quadLeftWord 26)
  have count₃ : (start ++ new₁ ++ new₂).length = 47 := by simp [size₁, size₂, start, fieldWords]
  have words : ((quadBfe signed).eval sources []).1 =
      [new₃.getD 20 0, new₃.getD 21 0, new₃.getD 18 0, new₃.getD 19 0] := by
    simp only [quadBfe, Code.eval, evalSteps_append]
    rw [field_steps sources _ _ (reads_source _ _ _) (reads_source _ _ _)]
    change List.map _ _ = _
    rw [show fieldWords (sources.getD 4 0) (sources.getD 5 0) = start from rfl, state₁, state₂, state₃]
    simp only [quadRightWord, List.range, List.range.loop, List.map_cons, List.map_nil, tmp_eval, List.getD_cons_zero,
      List.getD_cons_succ, new_word _ _ count₃]
  have amount : k.toNat = 128 - min (length.toNat % 256) 128 := by
    rw [← byte_amount length]
    exact rest_amount _ 128
  rw [words, values_four value₃, value₂, value₁]
  change quadWords (shiftRight signed (shiftRight signed (fourWords a b c d) p.toNat <<< k.toNat) k.toNat).toNat = _
  rw [amount, trimmed_quad, fourWords_nat, show p.toNat = position.toNat % 256 from byte_amount position]

theorem nat_of_bits {value : BitVec 128} {bits : Nat → Bool} (same : ∀ i < 128, value.getLsbD i = bits i) :
    value.toNat = ofBits 128 bits := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_ofBits]
  by_cases inside : i < 128
  · rw [decide_eq_true inside, Bool.true_and, ← same i inside]
    rfl
  · rw [decide_eq_false inside, Bool.false_and]
    exact BitVec.getLsbD_of_ge value i (by omega)

theorem fourWords_bit (a b c d : Word) (i : Nat) : (fourWords a b c d).getLsbD i =
    if i < 32 then a.getLsbD i else if i < 64 then b.getLsbD (i - 32) else if i < 96 then c.getLsbD (i - 64)
      else d.getLsbD (i - 96) := by
  have append : ∀ high low : BitVec 64, (high ++ low : BitVec 128).getLsbD i =
      if i < 64 then low.getLsbD i else high.getLsbD (i - 64) := fun high low => BitVec.getLsbD_append
  have pair : ∀ (high low : Word) (k : Nat), (high ++ low : BitVec 64).getLsbD k =
      if k < 32 then low.getLsbD k else high.getLsbD (k - 32) := fun high low k => BitVec.getLsbD_append
  rw [fourWords, append, pair, pair]
  by_cases first : i < 32
  · simp only [first, show i < 64 by omega, ite_true]
  · by_cases second : i < 64
    · simp only [first, second, ite_true, ite_false]
    · by_cases third : i < 96
      · simp only [first, second, third, show i - 64 < 32 by omega, ite_true, ite_false]
      · simp only [first, second, third, show ¬i - 64 < 32 by omega, ite_false, show i - 64 - 32 = i - 96 by omega]

theorem four_choice (m₀ m₁ m₂ m₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Word) :
    fourWords (VOp3.bfi.eval m₀ a₀ b₀) (VOp3.bfi.eval m₁ a₁ b₁) (VOp3.bfi.eval m₂ a₂ b₂) (VOp3.bfi.eval m₃ a₃ b₃) =
      (fourWords m₀ m₁ m₂ m₃ &&& fourWords a₀ a₁ a₂ a₃) ||| (~~~fourWords m₀ m₁ m₂ m₃ &&& fourWords b₀ b₁ b₂ b₃) := by
  have word : ∀ (m a b : Word) (k : Nat), k < 32 → (VOp3.bfi.eval m a b).getLsbD k =
      (m.getLsbD k && a.getLsbD k || !m.getLsbD k && b.getLsbD k) := fun m a b k inside => by
    rw [bfi_bit m a b k inside]
    cases m.getLsbD k <;> simp
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true bound, Bool.true_and,
    fourWords_bit, fourWords_bit, fourWords_bit, fourWords_bit]
  split_ifs
  · exact word _ _ _ _ (by omega)
  · exact word _ _ _ _ (by omega)
  · exact word _ _ _ _ (by omega)
  · exact word _ _ _ _ (by omega)

theorem quad_insert (a b c d a' b' c' d' position length : Word) :
    values quad (quadBfi.eval [a, b, c, d, a', b', c', d', position, length] []).1 =
      quadWords (ofBits 128 fun i =>
        if position.toNat % 256 ≤ i ∧ i < position.toNat % 256 + length.toNat % 256 then
          (joined [a.toNat, b.toNat, c.toNat, d.toNat]).testBit (i - position.toNat % 256)
        else (joined [a'.toNat, b'.toNat, c'.toNat, d'.toNat]).testBit i) := by
  let sources := [a, b, c, d, a', b', c', d', position, length]
  let start := fieldWords position length
  let p := VOp2.and.eval 255 position
  let k := VOp2.subU32.eval 128 (VOp2.minU32.eval (VOp2.and.eval 255 length) 128)
  obtain ⟨new₁, masks₁, size₁, maskSize₁, state₁, value₁⟩ := quad_right_steps sources [] start [] false
    (first := 4) (firstMask := 0) rfl rfl (reads_word sources start (k := 3) (show 3 < 4 by omega))
    (reads_literal _ _ (-1)) (reads_literal _ _ (-1)) (reads_literal _ _ (-1)) (reads_literal _ _ (-1))
    (a := fun _ => .lit (-1))
  obtain ⟨new₂, masks₂, size₂, maskSize₂, state₂, value₂⟩ := quad_left_steps sources [] (start ++ new₁) ([] ++ masks₁)
    (first := 26) (firstMask := 2) (by simp [size₁, start, fieldWords]) (by simp [maskSize₁])
    ((reads_word sources start (k := 0) (show 0 < 4 by omega)).append new₁)
    (reads_new sources start new₁ (first := 4) rfl (k := 20) (by omega)) (reads_new _ _ _ rfl (k := 21) (by omega))
    (reads_new _ _ _ rfl (k := 18) (by omega)) (reads_new _ _ _ rfl (k := 19) (by omega)) (a := quadRightWord 4)
  have count₂ : (start ++ new₁).length = 26 := by simp [size₁, start, fieldWords]
  have count₃ : (start ++ new₁ ++ new₂).length = 47 := by simp [size₁, size₂, start, fieldWords]
  obtain ⟨new₃, masks₃, size₃, maskSize₃, state₃, value₃⟩ := quad_left_steps sources [] (start ++ new₁ ++ new₂)
    ([] ++ masks₁ ++ masks₂) (first := 47) (firstMask := 4) count₃ (by simp [maskSize₁, maskSize₂])
    (((reads_word sources start (k := 0) (show 0 < 4 by omega)).append new₁).append new₂)
    (reads_source _ _ 0) (reads_source _ _ 1) (reads_source _ _ 2) (reads_source _ _ 3) (a := quadA)
  have count₄ : (start ++ new₁ ++ new₂ ++ new₃).length = 68 := by simp [size₁, size₂, size₃, start, fieldWords]
  let result (mask field : Nat) (old : Word) : Word := VOp3.bfi.eval (new₂.getD mask 0) (new₃.getD field 0) old
  have words : (quadBfi.eval sources []).1 = [result 15 15 a', result 16 16 b', result 19 19 c', result 20 20 d'] := by
    simp only [quadBfi, Code.eval, evalSteps_append]
    rw [field_steps sources _ _ (reads_source _ _ _) (reads_source _ _ _),
      show fieldWords (sources.getD 8 0) (sources.getD 9 0) = start from rfl, state₁, state₂, state₃]
    have mask : ∀ k < 21, ∀ more masks, (Arg.tmp (26 + k)).eval sources ⟨start ++ new₁ ++ new₂ ++ new₃ ++ more, masks⟩ =
        new₂.getD k 0 := fun k inside =>
      (reads_new sources (start ++ new₁) new₂ count₂ (k := k) (by omega)).append new₃
    have field : ∀ k < 21, ∀ more masks, (Arg.tmp (47 + k)).eval sources ⟨start ++ new₁ ++ new₂ ++ new₃ ++ more, masks⟩ =
        new₃.getD k 0 := fun k inside => reads_new sources (start ++ new₁ ++ new₂) new₃ count₃ (k := k) (by omega)
    have open_ : ∀ masks : List Bool, (⟨start ++ new₁ ++ new₂ ++ new₃, masks⟩ : Env) =
        ⟨start ++ new₁ ++ new₂ ++ new₃ ++ [], masks⟩ := fun _ => by rw [List.append_nil]
    rw [open_]
    simp only [quadLeftWord, List.range, List.range.loop, List.map_cons, List.map_nil, evalSteps, op3_eval,
      List.getD_cons_zero, List.getD_cons_succ]
    simp only [mask 15 (by omega), mask 16 (by omega), mask 19 (by omega), mask 20 (by omega), field 15 (by omega),
      field 16 (by omega), field 19 (by omega), field 20 (by omega), List.append_assoc _ [] _, List.nil_append,
      List.append_assoc _ [_] _, List.append_assoc _ [_, _] _, List.append_assoc _ [_, _, _] _, List.cons_append]
    have last : ∀ k < 4, ∀ more masks, (Arg.tmp (68 + k)).eval sources ⟨start ++ new₁ ++ new₂ ++ new₃ ++ more, masks⟩ =
        more.getD k 0 := fun k _ more masks => new_word _ more count₄ k
    rw [show Arg.tmp 68 = .tmp (68 + 0) from rfl, show Arg.tmp 69 = .tmp (68 + 1) from rfl,
      show Arg.tmp 70 = .tmp (68 + 2) from rfl, show Arg.tmp 71 = .tmp (68 + 3) from rfl, last 0 (by omega),
      last 1 (by omega), last 2 (by omega), last 3 (by omega)]
    rfl
  have amount : k.toNat = 128 - min (length.toNat % 256) 128 := by
    rw [← byte_amount length]
    exact rest_amount _ 128
  have place : p.toNat = position.toNat % 256 := byte_amount position
  rw [words, values_four (four_choice ..), value₂, value₁, value₃]
  refine congrArg quadWords (nat_of_bits fun i inside => ?_)
  rw [← fourWords_nat, ← fourWords_nat, ← place]
  refine insert_bit (fourWords a b c d) (fourWords a' b' c' d') _ p.toNat (length.toNat % 256) i inside ?_
  rw [← amount]
  change (fourWords (-1) (-1) (-1) (-1) >>> k.toNat) <<< p.toNat = _
  rw [show fourWords (-1) (-1) (-1) (-1) = BitVec.allOnes 128 by decide]

theorem quad_field_expected : QuadFieldExpected := by
  refine ⟨fun signed => ?_, ?_⟩
  · refine implements (by cases signed <;> decide) rfl (by cases signed <;> decide)
      fun sources bits count none expected found => ?_
    obtain rfl := List.length_eq_zero_iff.mp none
    match sources, count with
    | [a, b, c, d, position, length], _ =>
      cases found
      exact ⟨quad_extract signed a b c d position length, rfl⟩
  · refine implements (by decide) rfl (by decide) fun sources bits count none expected found => ?_
    obtain rfl := List.length_eq_zero_iff.mp none
    have shape := list_shape sources 0
    rw [show sources.length = 10 from count] at shape
    obtain ⟨a, b, c, d, a', b', c', d', position, length, rfl⟩ : ∃ a b c d a' b' c' d' position length,
        sources = [a, b, c, d, a', b', c', d', position, length] := ⟨_, _, _, _, _, _, _, _, _, _, shape⟩
    cases found
    exact ⟨quad_insert a b c d a' b' c' d' position length, rfl⟩

/-! ### `brev` -/

theorem quad_reverse_expected : QuadReverseExpected := by
  refine implements (by decide) rfl (by decide) fun sources bits count none expected found => ?_
  obtain rfl := List.length_eq_zero_iff.mp none
  match sources, count with
  | [a, b, c, d], _ =>
    cases found
    refine ⟨?_, rfl⟩
    refine (words_of_value (a := d.reverse) (b := c.reverse) (c := b.reverse) (d := a.reverse) rfl).trans ?_
    refine congrArg quadWords ?_
    rw [← fourWords_nat]
    refine nat_of_bits fun i inside => ?_
    change _ = (joined [a.toNat, b.toNat, c.toNat, d.toNat]).testBit (127 - i)
    rw [← fourWords_nat, BitVec.testBit_toNat]
    have flipped : ∀ (x : Word) (k : Nat), k < 32 → x.reverse.getLsbD k = x.getLsbD (31 - k) := fun x k bound => by
      rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD, decide_eq_true bound, Bool.true_and]
    rw [fourWords_bit, fourWords_bit]
    by_cases first : i < 32
    · simp only [first, ite_true, show ¬127 - i < 32 by omega, show ¬127 - i < 64 by omega, show ¬127 - i < 96 by omega,
        ite_false, flipped _ _ first, show 127 - i - 96 = 31 - i by omega]
    · by_cases second : i < 64
      · simp only [first, second, ite_true, show ¬127 - i < 32 by omega, show ¬127 - i < 64 by omega,
          show 127 - i < 96 by omega, ite_false, flipped _ _ (show i - 32 < 32 by omega),
          show 127 - i - 64 = 31 - (i - 32) by omega]
      · by_cases third : i < 96
        · simp only [first, second, third, ite_true, show ¬127 - i < 32 by omega, show 127 - i < 64 by omega,
            ite_false, flipped _ _ (show i - 64 < 32 by omega), show 127 - i - 32 = 31 - (i - 64) by omega]
        · rw [ite_eq_left (show 127 - i < 32 by omega), ite_eq_right first, ite_eq_right second, ite_eq_right third,
            flipped _ _ (show i - 96 < 32 by omega), show 127 - i = 31 - (i - 96) by omega]

/-! ### `popc`, `clz`, `bfind` -/

theorem count_word (a sum : Word) (small : sum.toNat ≤ 96) :
    (VOp2.bcnt.eval a sum).toNat = sum.toNat + onesBelow 32 a.toNat := by
  change (sum + BitVec.ofNat 32 ((List.range 32).countP a.getLsbD)).toNat = _
  have bound : (List.range 32).countP a.getLsbD ≤ 32 := by
    simpa using List.countP_le_length (p := a.getLsbD) (l := List.range 32)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, onesBelow_word]
  omega

theorem onesBelow_split (n : Nat) (low : Word) (rest : Nat) :
    onesBelow (32 + n) (low.toNat + 2 ^ 32 * rest) = onesBelow 32 low.toNat + onesBelow n rest := by
  rw [onesBelow, List.range_add, List.countP_append, List.countP_map]
  congr 1
  · apply List.countP_congr
    intro i member
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ low.isLt, ite_eq_left (List.mem_range.mp member)]
  · apply List.countP_congr
    intro i _
    change (low.toNat + 2 ^ 32 * rest).testBit (32 + i) = true ↔ _
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ low.isLt, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem log2_top (low n high : Nat) (small : low < 2 ^ n) (nonzero : high ≠ 0) :
    (low + 2 ^ n * high).log2 = n + high.log2 := by
  have least := Nat.log2_self_le nonzero
  have most := Nat.lt_log2_self (n := high)
  have unit := Nat.two_pow_pos n
  have positive : 0 < 2 ^ n * high := Nat.mul_pos unit (Nat.pos_of_ne_zero nonzero)
  rw [Nat.log2_eq_iff (by omega)]
  rw [Nat.add_assoc, Nat.pow_add, Nat.pow_add]
  constructor
  · exact (Nat.mul_le_mul_left _ least).trans (Nat.le_add_left ..)
  · have := Nat.mul_le_mul_left (2 ^ n) (Nat.succ_le_of_lt most)
    rw [Nat.mul_succ] at this
    omega

def zerosBelow (n value : Nat) : Nat := if value = 0 then n else n - 1 - value.log2

/-- One more word on top. -/
theorem zeros_more (n low : Nat) (high zeros : Word) (small : low < 2 ^ n) (limit : n ≤ 96)
    (found : zeros.toNat = zerosBelow n low) :
    (Ops.minU32 (Ops.ffbhU32 high) (zeros + 32)).toNat = zerosBelow (n + 32) (low + 2 ^ n * high.toNat) := by
  have thirtyTwo : (32 : Word).toNat = 32 := rfl
  have top := (Ops.leading_zeros_expected high).2
  have bound : low ≠ 0 → low.log2 < n := fun nonzero => (Nat.log2_lt nonzero).mpr small
  have boundHigh := log2_word high
  rw [Ops.min_amount, BitVec.toNat_add, top, found, thirtyTwo]
  unfold zerosBelow
  by_cases none : high = 0
  · subst none
    have zero : (0 : Word).toNat = 0 := rfl
    simp only [zero, ite_true, Nat.mul_zero, Nat.add_zero]
    split_ifs with empty
    · omega
    · have := bound empty
      omega
  · have positive : high.toNat ≠ 0 := fun zero => none ((toNat_zero high).mpr zero)
    have sum : low + 2 ^ n * high.toNat ≠ 0 := by
      have := Nat.mul_pos (Nat.two_pow_pos n) (Nat.pos_of_ne_zero positive)
      omega
    rw [log2_top low n _ small positive, ite_eq_right none, ite_eq_right sum]
    split_ifs with empty
    · omega
    · have := bound empty
      omega

/-- The result of `quadZeros`. -/
def zerosQuad (a b c d : Word) : Word :=
  let first := Ops.minU32 (Ops.ffbhU32 a) 32
  let second := Ops.minU32 (Ops.ffbhU32 b) (first + 32)
  let third := Ops.minU32 (Ops.ffbhU32 c) (second + 32)
  Ops.minU32 (Ops.ffbhU32 d) (third + 32)

theorem zeros_quad (a b c d : Word) :
    (zerosQuad a b c d).toNat = zerosBelow 128 (joined [a.toNat, b.toNat, c.toNat, d.toNat]) := by
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have first : (Ops.minU32 (Ops.ffbhU32 a) 32).toNat = zerosBelow 32 a.toNat := by
    rw [(Ops.leading_zeros_expected a).1]
    simp only [toNat_zero, zerosBelow]
  have second := zeros_more 32 _ b _ a.isLt (by omega) first
  have third := zeros_more 64 _ c _ (by omega) (by omega) second
  have fourth := zeros_more 96 _ d _ (by omega) (by omega) third
  refine fourth.trans (congrArg (zerosBelow 128) ?_)
  simp only [joined]
  ring

theorem quad_find (signed shiftAmount : Bool) (a b c d : Word) :
    ((quadBfind signed shiftAmount).eval [a, b, c, d] []).1 =
      [if (VCmp.u32 .eq).eval (zerosQuad (signless signed d a) (signless signed d b) (signless signed d c)
          (signless signed d d)) 128 then -1
        else if shiftAmount then zerosQuad (signless signed d a) (signless signed d b) (signless signed d c)
          (signless signed d d)
        else VOp2.subU32.eval 127 (zerosQuad (signless signed d a) (signless signed d b) (signless signed d c)
          (signless signed d d))] := by
  simp only [quadBfind, quadZeros, zerosQuad, signless]
  cases shiftAmount <;> evaluate <;> rfl

theorem quad_zero_words (a b c d : Word) :
    ((⟨quadZeros 0 quadA, [.tmp 10], []⟩ : Code).eval [a, b, c, d] []).1 = [zerosQuad a b c d] := by
  simp only [quadZeros, quadA, zerosQuad]
  evaluate
  rfl

theorem quad_count_expected : QuadCountExpected := by
  refine ⟨?_, ?_, fun signed shiftAmount => ?_⟩
  · refine implements_word (by decide) rfl (by decide) rfl fun sources count => ?_
    match sources, count with
    | [a, b, c, d], _ =>
      apply word_congr
      have bound : ∀ x : Word, onesBelow 32 x.toNat ≤ 32 := fun x => by
        simpa [onesBelow] using List.countP_le_length (p := x.toNat.testBit) (l := List.range 32)
      have zero : (0 : Word).toNat = 0 := rfl
      have first := count_word a 0 (by decide)
      have boundA := bound a
      have boundB := bound b
      have boundC := bound c
      have second := count_word b (VOp2.bcnt.eval a 0) (by omega)
      have third := count_word c (VOp2.bcnt.eval b (VOp2.bcnt.eval a 0)) (by omega)
      have fourth := count_word d (VOp2.bcnt.eval c (VOp2.bcnt.eval b (VOp2.bcnt.eval a 0))) (by omega)
      refine Eq.trans ?_ fourth.symm
      change onesBelow (32 + (32 + (32 + 32))) (a.toNat + 2 ^ 32 * (b.toNat + 2 ^ 32 * (c.toNat + 2 ^ 32 *
        (d.toNat + 2 ^ 32 * 0)))) = _
      rw [onesBelow_split, onesBelow_split, onesBelow_split, Nat.mul_zero, Nat.add_zero]
      omega
  · refine implements_word (by decide) rfl (by decide) rfl fun sources count => ?_
    match sources, count with
    | [a, b, c, d], _ =>
      apply word_congr
      rw [quad_zero_words, value_word, zeros_quad]
      rfl
  · refine implements_word (by cases signed <;> cases shiftAmount <;> decide) rfl
      (by cases signed <;> cases shiftAmount <;> decide) rfl fun sources count => ?_
    match sources, count with
    | [a, b, c, d], _ =>
      apply word_congr
      rw [quad_find, value_word, equal_limit, show (128 : Word).toNat = 128 from rfl]
      let w := signless signed d a
      let x := signless signed d b
      let y := signless signed d c
      let z := signless signed d d
      have zeros : (zerosQuad w x y z).toNat = _ := zeros_quad w x y z
      have small := joined_small w x y z
      have pair : joined [w.toNat, x.toNat, y.toNat, z.toNat] =
          if signed ∧ (joined [a.toNat, b.toNat, c.toNat, d.toNat]).testBit 127 then
            2 ^ 128 - 1 - joined [a.toNat, b.toNat, c.toNat, d.toNat]
          else joined [a.toNat, b.toNat, c.toNat, d.toNat] := by
        have := a.isLt
        have := b.isLt
        have := c.isLt
        have := d.isLt
        have sign := sign_bit 127 (joined [a.toNat, b.toNat, c.toNat, d.toNat]) (joined_small ..)
        have top : 2 ^ 127 ≤ joined [a.toNat, b.toNat, c.toNat, d.toNat] ↔ 2 ^ 31 ≤ d.toNat := by
          simp only [joined]
          omega
        rw [sign]
        simp only [decide_eq_true_eq, top, w, x, y, z, signless_value]
        split_ifs
        · simp only [joined]
          omega
        · rfl
      have result := find_result shiftAmount (zerosQuad w x y z) 127 (joined [w.toNat, x.toNat, y.toNat, z.toNat]) 128
        (by omega) rfl (by omega) small (by
          intro nonzero
          rw [zeros, zerosBelow, ite_eq_right nonzero])
      have whole : (zerosQuad w x y z).toNat = 128 ↔ joined [w.toNat, x.toNat, y.toNat, z.toNat] = 0 := by
        rw [zeros, zerosBelow]
        split_ifs with none
        · exact ⟨fun _ => none, fun _ => rfl⟩
        · exact ⟨fun same => by omega, fun same => absurd same none⟩
      change _ = (if decide ((zerosQuad w x y z).toNat = 128) = true then (-1 : Word) else if shiftAmount then
        zerosQuad w x y z else VOp2.subU32.eval 127 (zerosQuad w x y z)).toNat
      simp only [decide_eq_true_eq, whole]
      rw [result, pair]
      rfl

end AMDGPU.Lowering.Rows
