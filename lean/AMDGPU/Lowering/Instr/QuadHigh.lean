import AMDGPU.Lowering.Instr.QuadBitRows
import AMDGPU.Lowering.Instr.QuadHighSpec

/-! Proof of `mul.hi` on 128 bits. -/

namespace AMDGPU.Lowering.Rows

/-- The value of four words. -/
def nat4 (a b c d : Word) : Nat := joined [a.toNat, b.toNat, c.toNat, d.toNat]

theorem carry_sum (x y : Word) (flag : Bool) : (Ops.addcU32 x y flag).1.toNat +
    2 ^ 32 * (Ops.addcU32 x y flag).2.toNat = x.toNat + y.toNat + flag.toNat := (Ops.carry_expected x y flag).1

theorem flag_word (flag : Bool) : (if flag then (1 : Word) else 0).toNat = flag.toNat := by cases flag <;> rfl

theorem add_nat (a b : Word) : (VOp2.addU32.eval a b).toNat = (a.toNat + b.toNat) % 2 ^ 32 := BitVec.toNat_add ..

theorem row_small (a b sum : Nat) (smallA : a < 2 ^ 128) (smallB : b < 2 ^ 32) (smallSum : sum < 2 ^ 128) :
    sum + a * b < 2 ^ 160 := by
  have := Nat.mul_le_mul (Nat.le_sub_one_of_lt smallA) (Nat.le_sub_one_of_lt smallB)
  omega

/-- The numbers a row computes. The carries are the flags of its sums. -/
theorem row_value (total : Nat) (s₀ s₁ s₂ s₃ h c₁ c₂ c₃ c₄ c₅ c₆ c₇ : Nat) (small : total < 2 ^ 160)
    (l₀ l₁ l₂ l₃ h₀ h₁ h₂ t₀ t₁ t₂ t₃ r₁ r₂ r₃ : Nat)
    (e₀ : t₀ + 2 ^ 32 * c₁ = l₀ + s₀) (e₁ : t₁ + 2 ^ 32 * c₂ = l₁ + s₁ + c₁) (e₂ : t₂ + 2 ^ 32 * c₃ = l₂ + s₂ + c₂)
    (e₃ : t₃ + 2 ^ 32 * c₄ = l₃ + s₃ + c₃) (f₁ : r₁ + 2 ^ 32 * c₅ = t₁ + h₀) (f₂ : r₂ + 2 ^ 32 * c₆ = t₂ + h₁ + c₅)
    (f₃ : r₃ + 2 ^ 32 * c₇ = t₃ + h₂ + c₆)
    (whole : total = joined [s₀, s₁, s₂, s₃] + (joined [l₀, l₁, l₂, l₃] + 2 ^ 32 * joined [h₀, h₁, h₂, h])) :
    t₀ + 2 ^ 32 * joined [r₁, r₂, r₃, (h + c₄ + c₇) % 2 ^ 32] = total := by
  have exact : t₀ + 2 ^ 32 * joined [r₁, r₂, r₃, h + c₄ + c₇] = total := by
    rw [whole]
    simp only [joined]
    linear_combination e₀ + 2 ^ 32 * (e₁ + f₁) + 2 ^ 64 * (e₂ + f₂) + 2 ^ 96 * (e₃ + f₃)
  have top : h + c₄ + c₇ < 2 ^ 32 := by
    simp only [joined] at exact
    omega
  rw [Nat.mod_eq_of_lt top, exact]

theorem word_product (a₀ a₁ a₂ a₃ b : Word) :
    joined [(VOp2.mulLoU32.eval a₀ b).toNat, (VOp2.mulLoU32.eval a₁ b).toNat, (VOp2.mulLoU32.eval a₂ b).toNat,
        (VOp2.mulLoU32.eval a₃ b).toNat] +
      2 ^ 32 * joined [(VOp2.mulHiU32.eval a₀ b).toNat, (VOp2.mulHiU32.eval a₁ b).toNat,
        (VOp2.mulHiU32.eval a₂ b).toNat, (VOp2.mulHiU32.eval a₃ b).toNat] = nat4 a₀ a₁ a₂ a₃ * b.toNat := by
  obtain ⟨l₀, h₀, low₀, high₀, e₀, -⟩ := product_words a₀ b
  obtain ⟨l₁, h₁, low₁, high₁, e₁, -⟩ := product_words a₁ b
  obtain ⟨l₂, h₂, low₂, high₂, e₂, -⟩ := product_words a₂ b
  obtain ⟨l₃, h₃, low₃, high₃, e₃, -⟩ := product_words a₃ b
  rw [low₀, low₁, low₂, low₃, high₀, high₁, high₂, high₃]
  simp only [nat4, joined]
  linear_combination -e₀ - 2 ^ 32 * e₁ - 2 ^ 64 * e₂ - 2 ^ 96 * e₃

section Steps

variable (a₀ a₁ a₂ a₃ : Word) (more : List Word)

theorem high_first_steps (b : Word) :
    ∃ (new : List Word) (masks : List Bool), new.length = 13 ∧ masks.length = 3 ∧
      evalSteps ([a₀, a₁, a₂, a₃, b] ++ more) [] true {} quadHighFirst = ⟨new, masks⟩ ∧
      (new.getD 0 0).toNat + 2 ^ 32 * nat4 (new.getD 8 0) (new.getD 9 0) (new.getD 10 0) (new.getD 12 0) =
        nat4 a₀ a₁ a₂ a₃ * b.toNat := by
  simp only [quadHighFirst, quadA, List.range, List.range.loop, List.map_cons, List.map_nil]
  evaluate
  refine ⟨_, _, rfl, rfl, rfl, ?_⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have product := word_product a₀ a₁ a₂ a₃ b
  have small := row_small (nat4 a₀ a₁ a₂ a₃) b.toNat 0 (joined_small ..) b.isLt (by norm_num)
  rw [Nat.zero_add] at small
  rw [nat4, add_nat, flag_word]
  have first := carry_sum (VOp2.mulLoU32.eval a₁ b) (VOp2.mulHiU32.eval a₀ b) false
  generalize Ops.addcU32 (VOp2.mulLoU32.eval a₁ b) (VOp2.mulHiU32.eval a₀ b) false = f₁ at *
  have second := carry_sum (VOp2.mulLoU32.eval a₂ b) (VOp2.mulHiU32.eval a₁ b) f₁.2
  generalize Ops.addcU32 (VOp2.mulLoU32.eval a₂ b) (VOp2.mulHiU32.eval a₁ b) f₁.2 = f₂ at *
  have third := carry_sum (VOp2.mulLoU32.eval a₃ b) (VOp2.mulHiU32.eval a₂ b) f₂.2
  generalize Ops.addcU32 (VOp2.mulLoU32.eval a₃ b) (VOp2.mulHiU32.eval a₂ b) f₂.2 = f₃ at *
  simp only [Bool.toNat_false, Nat.add_zero] at first
  let low (a : Word) : Nat := (VOp2.mulLoU32.eval a b).toNat
  let high (a : Word) : Nat := (VOp2.mulHiU32.eval a b).toNat
  have value := row_value (nat4 a₀ a₁ a₂ a₃ * b.toNat) 0 0 0 0 (high a₃) 0 0 0 0 f₁.2.toNat f₂.2.toNat f₃.2.toNat small
    (low a₀) (low a₁) (low a₂) (low a₃) (high a₀) (high a₁) (high a₂) (low a₀) (low a₁) (low a₂) (low a₃) _ _ _ rfl rfl rfl
    rfl first second third (by rw [← product, show joined [0, 0, 0, 0] = 0 from rfl, Nat.zero_add])
  rw [Nat.add_zero] at value
  exact value

theorem high_row_steps (words : List Word) (masks : List Bool) {first firstMask : Nat} (wordCount : words.length = first)
    (maskCount : masks.length = firstMask) {sum : Nat → Arg} {arg : Arg} {b s₀ s₁ s₂ s₃ : Word}
    (readB : Reads ([a₀, a₁, a₂, a₃] ++ more) words arg b) (read₀ : Reads ([a₀, a₁, a₂, a₃] ++ more) words (sum 0) s₀)
    (read₁ : Reads ([a₀, a₁, a₂, a₃] ++ more) words (sum 1) s₁) (read₂ : Reads ([a₀, a₁, a₂, a₃] ++ more) words (sum 2) s₂)
    (read₃ : Reads ([a₀, a₁, a₂, a₃] ++ more) words (sum 3) s₃) :
    ∃ (new : List Word) (newMasks : List Bool), new.length = 18 ∧ newMasks.length = 7 ∧
      evalSteps ([a₀, a₁, a₂, a₃] ++ more) [] true ⟨words, masks⟩ (quadHighRow first firstMask sum arg) =
        ⟨words ++ new, masks ++ newMasks⟩ ∧
      (new.getD 8 0).toNat + 2 ^ 32 * nat4 (new.getD 12 0) (new.getD 13 0) (new.getD 14 0) (new.getD 17 0) =
        nat4 s₀ s₁ s₂ s₃ + nat4 a₀ a₁ a₂ a₃ * b.toNat := by
  have start : (⟨words, masks⟩ : Env) = ⟨words ++ [], masks ++ []⟩ := by simp only [List.append_nil]
  rw [start]
  have readA₀ : Reads ([a₀, a₁, a₂, a₃] ++ more) words (quadA 0) a₀ := fun _ _ => rfl
  have readA₁ : Reads ([a₀, a₁, a₂, a₃] ++ more) words (quadA 1) a₁ := fun _ _ => rfl
  have readA₂ : Reads ([a₀, a₁, a₂, a₃] ++ more) words (quadA 2) a₂ := fun _ _ => rfl
  have readA₃ : Reads ([a₀, a₁, a₂, a₃] ++ more) words (quadA 3) a₃ := fun _ _ => rfl
  generalize [a₀, a₁, a₂, a₃] ++ more = sources at *
  simp only [Reads] at readB read₀ read₁ read₂ read₃ readA₀ readA₁ readA₂ readA₃
  simp only [quadHighRow, evalSteps, op2_eval, op3_eval, select_eval, carry_eval, List.append_assoc, List.cons_append,
    List.nil_append, readB, read₀, read₁, read₂, read₃, readA₀, readA₁, readA₂, readA₃, tmp_eval,
    lit_eval, mask_tmp_eval, Option.any_none, Option.any_some, Nat.add_zero, new_word words _ wordCount,
    new_word_zero words _ wordCount, new_mask masks _ maskCount, new_mask_zero masks _ maskCount, List.getD_cons_zero,
    List.getD_cons_succ, Bool.true_and, Bool.false_eq_true, ite_false]
  refine ⟨_, _, rfl, rfl, rfl, ?_⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have product := word_product a₀ a₁ a₂ a₃ b
  have small := row_small (nat4 a₀ a₁ a₂ a₃) b.toNat (nat4 s₀ s₁ s₂ s₃) (joined_small ..) b.isLt (joined_small ..)
  conv_lhs => rw [nat4]
  rw [add3_nat, flag_word, flag_word]
  have e₀ := carry_sum (VOp2.mulLoU32.eval a₀ b) s₀ false
  generalize Ops.addcU32 (VOp2.mulLoU32.eval a₀ b) s₀ false = t₀ at *
  have e₁ := carry_sum (VOp2.mulLoU32.eval a₁ b) s₁ t₀.2
  generalize Ops.addcU32 (VOp2.mulLoU32.eval a₁ b) s₁ t₀.2 = t₁ at *
  have e₂ := carry_sum (VOp2.mulLoU32.eval a₂ b) s₂ t₁.2
  generalize Ops.addcU32 (VOp2.mulLoU32.eval a₂ b) s₂ t₁.2 = t₂ at *
  have e₃ := carry_sum (VOp2.mulLoU32.eval a₃ b) s₃ t₂.2
  generalize Ops.addcU32 (VOp2.mulLoU32.eval a₃ b) s₃ t₂.2 = t₃ at *
  have f₁ := carry_sum t₁.1 (VOp2.mulHiU32.eval a₀ b) false
  generalize Ops.addcU32 t₁.1 (VOp2.mulHiU32.eval a₀ b) false = r₁ at *
  have f₂ := carry_sum t₂.1 (VOp2.mulHiU32.eval a₁ b) r₁.2
  generalize Ops.addcU32 t₂.1 (VOp2.mulHiU32.eval a₁ b) r₁.2 = r₂ at *
  have f₃ := carry_sum t₃.1 (VOp2.mulHiU32.eval a₂ b) r₂.2
  generalize Ops.addcU32 t₃.1 (VOp2.mulHiU32.eval a₂ b) r₂.2 = r₃ at *
  simp only [Bool.toNat_false, Nat.add_zero] at e₀ f₁
  exact row_value _ _ _ _ _ _ _ _ _ _ _ _ _ small _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₀ e₁ e₂ e₃ f₁ f₂ f₃ (by rw [product]; rfl)

end Steps

theorem high_fix_steps (sources words : List Word) (masks : List Bool) {first firstMask : Nat}
    (wordCount : words.length = first) (maskCount : masks.length = firstMask) {a b : Nat → Arg} {arg : Arg}
    {sign a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Word} (readSign : Reads sources words arg sign)
    (readA₀ : Reads sources words (a 0) a₀) (readA₁ : Reads sources words (a 1) a₁) (readA₂ : Reads sources words (a 2) a₂)
    (readA₃ : Reads sources words (a 3) a₃) (readB₀ : Reads sources words (b 0) b₀) (readB₁ : Reads sources words (b 1) b₁)
    (readB₂ : Reads sources words (b 2) b₂) (readB₃ : Reads sources words (b 3) b₃) :
    ∃ (new : List Word) (newMasks : List Bool), new.length = 11 ∧ newMasks.length = 3 ∧
      evalSteps sources [] true ⟨words, masks⟩ (quadHighFix first firstMask a b arg) =
        ⟨words ++ new, masks ++ newMasks⟩ ∧
      (nat4 (new.getD 5 0) (new.getD 6 0) (new.getD 7 0) (new.getD 10 0) : Int) =
        ((nat4 a₀ a₁ a₂ a₃ : Int) - if 2 ^ 31 ≤ sign.toNat then (nat4 b₀ b₁ b₂ b₃ : Int) else 0) % 2 ^ 128 := by
  have start : (⟨words, masks⟩ : Env) = ⟨words ++ [], masks ++ []⟩ := by simp only [List.append_nil]
  rw [start]
  simp only [Reads] at readSign readA₀ readA₁ readA₂ readA₃ readB₀ readB₁ readB₂ readB₃
  simp only [quadHighFix, evalSteps, op2_eval, select_eval, carry_eval, List.append_assoc, List.cons_append,
    List.nil_append, readSign, readA₀, readA₁, readA₂, readA₃, readB₀, readB₁, readB₂, readB₃,
    tmp_eval, lit_eval, mask_tmp_eval, Option.any_none, Option.any_some, Nat.add_zero, new_word words _ wordCount,
    new_word_zero words _ wordCount, new_mask masks _ maskCount, new_mask_zero masks _ maskCount, List.getD_cons_zero,
    List.getD_cons_succ, Bool.true_and, ite_true]
  refine ⟨_, _, rfl, rfl, rfl, ?_⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  let c₀ := VOp2.and.eval (VOp2.ashrrev.eval 31 sign) b₀
  let c₁ := VOp2.and.eval (VOp2.ashrrev.eval 31 sign) b₁
  let c₂ := VOp2.and.eval (VOp2.ashrrev.eval 31 sign) b₂
  let c₃ := VOp2.and.eval (VOp2.ashrrev.eval 31 sign) b₃
  have taken : (nat4 c₀ c₁ c₂ c₃ : Int) = if 2 ^ 31 ≤ sign.toNat then (nat4 b₀ b₁ b₂ b₃ : Int) else 0 := by
    simp only [nat4, c₀, c₁, c₂, c₃, sign_select]
    split_ifs <;> rfl
  rw [← taken]
  have value := (chain_sub a₀ a₁ a₂ a₃ c₀ c₁ c₂ c₃ false).1
  simp only [Bool.toNat_false, Nat.cast_zero, sub_zero] at value
  refine Eq.trans ?_ value
  have last : ∀ (x y : Word) (flag : Bool), VOp2.subU32.eval (VOp2.subU32.eval x y) (if flag then 1 else 0) =
      (Ops.subbU32 x y flag).1 := by
    intro x y flag
    apply BitVec.eq_of_toNat_eq
    have exact := (Ops.carry_expected x y flag).2
    have := (Ops.subbU32 x y flag).1.isLt
    have := x.isLt
    have := y.isLt
    change (x - y - if flag then (1 : Word) else 0).toNat = _
    rw [BitVec.toNat_sub, BitVec.toNat_sub, flag_word]
    cases flag <;> simp only [Bool.toNat_true, Bool.toNat_false] at * <;> omega
  rw [last]
  rfl

theorem words_nat4 {w x y z : Word} {value : Nat} (same : nat4 w x y z = value) :
    values quad [w, x, y, z] = quadWords value := words_of_value same

/-- The rows together, for four sources `a` and four `b`. -/
theorem quad_high_rows (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Word) :
    ∃ (new : List Word) (masks : List Bool), new.length = 67 ∧ masks.length = 24 ∧
      evalSteps [a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃] [] true {} (quadHighFirst ++ quadHighRow 13 3 quadHighFirstWord (.src 5) ++
        quadHighRow 31 10 (quadHighWord 13) (.src 6) ++ quadHighRow 49 17 (quadHighWord 31) (.src 7)) = ⟨new, masks⟩ ∧
      nat4 (new.getD 61 0) (new.getD 62 0) (new.getD 63 0) (new.getD 66 0) =
        nat4 a₀ a₁ a₂ a₃ * nat4 b₀ b₁ b₂ b₃ / 2 ^ 128 := by
  let sources := [a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃]
  obtain ⟨new₀, masks₀, size₀, maskSize₀, state₀, value₀⟩ := high_first_steps a₀ a₁ a₂ a₃ [b₁, b₂, b₃] b₀
  obtain ⟨new₁, masks₁, size₁, maskSize₁, state₁, value₁⟩ := high_row_steps a₀ a₁ a₂ a₃ [b₀, b₁, b₂, b₃] new₀ masks₀
    size₀ maskSize₀ (sum := quadHighFirstWord) (reads_source sources new₀ 5) (reads_word _ _ (k := 8) (by omega))
    (reads_word _ _ (k := 9) (by omega)) (reads_word _ _ (k := 10) (by omega)) (reads_word _ _ (k := 12) (by omega))
  obtain ⟨new₂, masks₂, size₂, maskSize₂, state₂, value₂⟩ := high_row_steps a₀ a₁ a₂ a₃ [b₀, b₁, b₂, b₃] (new₀ ++ new₁)
    (masks₀ ++ masks₁) (first := 31) (firstMask := 10) (by simp [size₀, size₁]) (by simp [maskSize₀, maskSize₁])
    (sum := quadHighWord 13) (reads_source sources _ 6) (reads_new _ _ _ size₀ (k := 12) (by omega))
    (reads_new _ _ _ size₀ (k := 13) (by omega)) (reads_new _ _ _ size₀ (k := 14) (by omega))
    (reads_new _ _ _ size₀ (k := 17) (by omega))
  have count₂ : (new₀ ++ new₁).length = 31 := by simp [size₀, size₁]
  obtain ⟨new₃, masks₃, size₃, maskSize₃, state₃, value₃⟩ := high_row_steps a₀ a₁ a₂ a₃ [b₀, b₁, b₂, b₃]
    (new₀ ++ new₁ ++ new₂) (masks₀ ++ masks₁ ++ masks₂) (first := 49) (firstMask := 17) (by simp [size₀, size₁, size₂])
    (by simp [maskSize₀, maskSize₁, maskSize₂]) (sum := quadHighWord 31) (reads_source sources _ 7)
    (reads_new _ _ _ count₂ (k := 12) (by omega)) (reads_new _ _ _ count₂ (k := 13) (by omega))
    (reads_new _ _ _ count₂ (k := 14) (by omega)) (reads_new _ _ _ count₂ (k := 17) (by omega))
  have count₃ : (new₀ ++ new₁ ++ new₂).length = 49 := by simp [size₀, size₁, size₂]
  refine ⟨new₀ ++ new₁ ++ new₂ ++ new₃, masks₀ ++ masks₁ ++ masks₂ ++ masks₃, by simp [size₀, size₁, size₂, size₃],
    by simp [maskSize₀, maskSize₁, maskSize₂, maskSize₃], ?_, ?_⟩
  · simp only [evalSteps_append]
    simp only [List.cons_append, List.nil_append] at state₀ state₁ state₂ state₃
    rw [state₀, state₁, state₂, state₃]
  · have place := fun k => new_word (new₀ ++ new₁ ++ new₂) new₃ count₃ k
    rw [show 61 = 49 + 12 from rfl, show 62 = 49 + 13 from rfl, show 63 = 49 + 14 from rfl, show 66 = 49 + 17 from rfl,
      place, place, place, place]
    have b₁Value : [a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃].getD 5 0 = b₁ := rfl
    have b₂Value : [a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃].getD 6 0 = b₂ := rfl
    have b₃Value : [a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃].getD 7 0 = b₃ := rfl
    simp only [sources, b₁Value] at value₁
    simp only [sources, b₂Value] at value₂
    simp only [sources, b₃Value] at value₃
    have low₀ := (new₀.getD 0 0).isLt
    have low₁ := (new₁.getD 8 0).isLt
    have low₂ := (new₂.getD 8 0).isLt
    have low₃ := (new₃.getD 8 0).isLt
    generalize (new₀.getD 0 0).toNat = x₀ at *
    generalize (new₁.getD 8 0).toNat = x₁ at *
    generalize (new₂.getD 8 0).toNat = x₂ at *
    generalize (new₃.getD 8 0).toNat = x₃ at *
    have whole : nat4 a₀ a₁ a₂ a₃ * nat4 b₀ b₁ b₂ b₃ = (x₀ + 2 ^ 32 * x₁ + 2 ^ 64 * x₂ + 2 ^ 96 * x₃) +
        2 ^ 128 * nat4 (new₃.getD 12 0) (new₃.getD 13 0) (new₃.getD 14 0) (new₃.getD 17 0) := by
      have split : nat4 b₀ b₁ b₂ b₃ = b₀.toNat + 2 ^ 32 * b₁.toNat + 2 ^ 64 * b₂.toNat + 2 ^ 96 * b₃.toNat := by
        simp only [nat4, joined]
        ring
      rw [split]
      linear_combination -value₀ - 2 ^ 32 * value₁ - 2 ^ 64 * value₂ - 2 ^ 96 * value₃
    rw [whole]
    omega

theorem quad_high_value (signed : Bool) (a b high : Nat) (found : high = a * b / 2 ^ 128) :
    readQuad signed a * readQuad signed b / 2 ^ 128 % 2 ^ 128 =
      ((high : Int) - (if signed ∧ 2 ^ 127 ≤ a then (b : Int) else 0) -
        if signed ∧ 2 ^ 127 ≤ b then (a : Int) else 0) % 2 ^ 128 := by
  have whole : (high : Int) = (a : Int) * b / 2 ^ 128 := by rw [found]; push_cast; rfl
  rw [whole]
  have unit : (2 ^ 128 : Int) ≠ 0 := by norm_num
  unfold readQuad
  split_ifs with negativeA negativeB negativeB
  · rw [show ((a : Int) - 2 ^ 128) * (b - 2 ^ 128) = a * b + 2 ^ 128 * (2 ^ 128 - a - b) by ring,
      Int.add_mul_ediv_left _ _ unit, show (a : Int) * b / 2 ^ 128 + (2 ^ 128 - a - b) = a * b / 2 ^ 128 - b - a + 2 ^ 128 by ring,
      Int.add_emod_right]
  · rw [show ((a : Int) - 2 ^ 128) * b = a * b + 2 ^ 128 * (-b) by ring, Int.add_mul_ediv_left _ _ unit]
    ring_nf
  · rw [show (a : Int) * (b - 2 ^ 128) = a * b + 2 ^ 128 * (-a) by ring, Int.add_mul_ediv_left _ _ unit]
    ring_nf
  · simp only [sub_zero]

theorem quad_high_expected : QuadHighExpected := by
  intro signed
  refine implements_binary (by cases signed <;> decide) (by cases signed <;> rfl) (by cases signed <;> decide)
    (by cases signed <;> rfl) fun a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ => ?_
  let sources := [a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃]
  obtain ⟨new, masks, size, maskSize, state, value⟩ := quad_high_rows a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
  have final := quad_high_value signed (nat4 a₀ a₁ a₂ a₃) (nat4 b₀ b₁ b₂ b₃) _ value
  cases signed
  · refine ⟨new.getD 61 0, new.getD 62 0, new.getD 63 0, new.getD 66 0, ?_, ?_⟩
    · simp only [quadMulHi, Bool.false_eq_true, ite_false, Code.eval]
      rw [state]
      rfl
    · have small : nat4 (new.getD 61 0) (new.getD 62 0) (new.getD 63 0) (new.getD 66 0) < 2 ^ 128 := joined_small ..
      simp only [Bool.false_eq_true, false_and, ite_false, sub_zero] at final
      change nat4 _ _ _ _ = wrapQuad _
      rw [wrapQuad]
      refine Eq.trans ?_ (congrArg Int.toNat final).symm
      omega
  · obtain ⟨new₁, masks₁, size₁, maskSize₁, state₁, value₁⟩ := high_fix_steps sources new masks size maskSize
      (a := quadHighWord 49) (b := quadB) (reads_source sources new 3) (reads_word _ _ (k := 61) (by omega))
      (reads_word _ _ (k := 62) (by omega)) (reads_word _ _ (k := 63) (by omega)) (reads_word _ _ (k := 66) (by omega))
      (reads_source _ _ 4) (reads_source _ _ 5) (reads_source _ _ 6) (reads_source _ _ 7)
    obtain ⟨new₂, masks₂, size₂, maskSize₂, state₂, value₂⟩ := high_fix_steps sources (new ++ new₁) (masks ++ masks₁)
      (first := 78) (firstMask := 27) (by simp [size, size₁]) (by simp [maskSize, maskSize₁])
      (a := quadHighFixWord 67) (b := quadA) (reads_source sources _ 7) (reads_new _ _ _ size (k := 5) (by omega))
      (reads_new _ _ _ size (k := 6) (by omega)) (reads_new _ _ _ size (k := 7) (by omega))
      (reads_new _ _ _ size (k := 10) (by omega)) (reads_source _ _ 0) (reads_source _ _ 1) (reads_source _ _ 2)
      (reads_source _ _ 3)
    have count : (new ++ new₁).length = 78 := by simp [size, size₁]
    refine ⟨new₂.getD 5 0, new₂.getD 6 0, new₂.getD 7 0, new₂.getD 10 0, ?_, ?_⟩
    · simp only [quadMulHi, ite_true, Code.eval]
      rw [evalSteps_append, evalSteps_append, state, state₁, state₂]
      simp only [quadHighFixWord, List.range, List.range.loop, List.map_cons, List.map_nil, tmp_eval,
        List.getD_cons_zero, List.getD_cons_succ, new_word _ _ count]
    · change nat4 _ _ _ _ = wrapQuad _
      rw [wrapQuad]
      refine Eq.trans ?_ (congrArg Int.toNat final).symm
      have top : ∀ w x y z : Word, 2 ^ 127 ≤ nat4 w x y z ↔ 2 ^ 31 ≤ z.toNat := by
        intro w x y z
        have := w.isLt
        have := x.isLt
        have := y.isLt
        simp only [nat4, joined]
        omega
      simp only [true_and, top]
      have signA : sources.getD 3 0 = a₃ := rfl
      have signB : sources.getD 7 0 = b₃ := rfl
      rw [value₁, signA, signB] at value₂
      rw [Int.emod_sub_emod] at value₂
      exact Int.ofNat_inj.mp (value₂.trans (Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))).symm)

end AMDGPU.Lowering.Rows
