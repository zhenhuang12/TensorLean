import AMDGPU.Lowering.Instr.BitRows
import AMDGPU.Lowering.Instr.PredicateRows
import AMDGPU.Lowering.Instr.QuadSpec

/-! Proofs for the PTX integer arithmetic, comparisons and choices on 128 bits. -/

namespace AMDGPU.Lowering.Rows

theorem quad_words (a b c d : Word) :
    quadWords (joined [a.toNat, b.toNat, c.toNat, d.toNat]) = [a.toNat, b.toNat, c.toNat, d.toNat] := by
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  simp only [quadWords, joined, List.cons.injEq, and_true]
  omega

theorem joined_small (a b c d : Word) : joined [a.toNat, b.toNat, c.toNat, d.toNat] < 2 ^ 128 := by
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  simp only [joined]
  omega

theorem wrap_small {value : Nat} (small : value < 2 ^ 128) : wrapQuad value = value := by
  unfold wrapQuad
  omega

/-- The words of a result of 128 bits. -/
theorem words_of_value {a b c d : Word} {value : Nat} (same : joined [a.toNat, b.toNat, c.toNat, d.toNat] = value) :
    values quad [a, b, c, d] = quadWords value := by
  rw [← same, quad_words]
  rfl

theorem implements_unary {code : Code} {result : Nat → Int} (closed : code.Closed 0) (size : code.words.length = 4)
    (small : code.Allocatable) (noMasks : code.masks = [])
    (correct : ∀ a b c d : Word, ∃ w x y z, (code.eval [a, b, c, d] []).1 = [w, x, y, z] ∧
      joined [w.toNat, x.toNat, y.toNat, z.toNat] = wrapQuad (result (joined [a.toNat, b.toNat, c.toNat, d.toNat]))) :
    QuadUnary code result := by
  refine implements closed size small fun sources bits count none expected found => ?_
  obtain rfl := List.length_eq_zero_iff.mp none
  match sources, count with
  | [a, b, c, d], _ =>
    obtain ⟨w, x, y, z, words, value⟩ := correct a b c d
    cases found
    exact ⟨words ▸ words_of_value value, by simp [Code.eval, noMasks]⟩

theorem implements_binary {code : Code} {result : Nat → Nat → Int} (closed : code.Closed 0)
    (size : code.words.length = 4) (small : code.Allocatable) (noMasks : code.masks = [])
    (correct : ∀ a b c d a' b' c' d' : Word, ∃ w x y z, (code.eval [a, b, c, d, a', b', c', d'] []).1 = [w, x, y, z] ∧
      joined [w.toNat, x.toNat, y.toNat, z.toNat] = wrapQuad (result (joined [a.toNat, b.toNat, c.toNat, d.toNat])
        (joined [a'.toNat, b'.toNat, c'.toNat, d'.toNat]))) :
    QuadBinary code result := by
  refine implements closed size small fun sources bits count none expected found => ?_
  obtain rfl := List.length_eq_zero_iff.mp none
  match sources, count with
  | [a, b, c, d, a', b', c', d'], _ =>
    obtain ⟨w, x, y, z, words, value⟩ := correct a b c d a' b' c' d'
    cases found
    exact ⟨words ▸ words_of_value value, by simp [Code.eval, noMasks]⟩

/-! ### Codes in parts -/

theorem evalSteps_append (sources : List Word) (bits : List Bool) (active : Bool) (env : Env) (first second : List Step) :
    evalSteps sources bits active env (first ++ second) =
      evalSteps sources bits active (evalSteps sources bits active env first) second := by
  induction first generalizing env with
  | nil => rfl
  | cons step rest induct => exact induct _

theorem evalSteps_length (sources : List Word) (bits : List Bool) (active : Bool) (env : Env) (steps : List Step) :
    (evalSteps sources bits active env steps).words.length = env.words.length + (steps.map Step.words).sum ∧
      (evalSteps sources bits active env steps).masks.length = env.masks.length + (steps.map Step.masks).sum := by
  induction steps generalizing env with
  | nil => exact ⟨rfl, rfl⟩
  | cons step rest induct =>
    have size := step.eval_length sources bits active env
    have rest := induct ⟨env.words ++ (step.eval sources bits active env).1,
      env.masks ++ (step.eval sources bits active env).2⟩
    simp only [List.length_append, size] at rest
    simp only [List.map_cons, List.sum_cons]
    exact ⟨rest.1.trans (Nat.add_assoc ..), rest.2.trans (Nat.add_assoc ..)⟩

/-- A list of a known length as its elements. -/
theorem list_shape {α : Type} (list : List α) (default : α) :
    list = (List.range list.length).map (list.getD · default) := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < list.length
  · simp [inside, List.getD]
  · simp [inside, List.getElem?_eq_none (Nat.le_of_not_lt inside)]

/-! ### Sums -/

/-- What four `carry` steps compute: the words and the last flag. -/
def chain (subtract : Bool) (a b c d a' b' c' d' : Word) (flag : Bool) : (Word × Word × Word × Word) × Bool :=
  let op := if subtract then Ops.subbU32 else Ops.addcU32
  let first := op a a' flag
  let second := op b b' first.2
  let third := op c c' second.2
  let fourth := op d d' third.2
  ((first.1, second.1, third.1, fourth.1), fourth.2)

def chainValue (result : (Word × Word × Word × Word) × Bool) : Nat :=
  joined [result.1.1.toNat, result.1.2.1.toNat, result.1.2.2.1.toNat, result.1.2.2.2.toNat]

theorem chain_add (a b c d a' b' c' d' : Word) (flag : Bool) :
    let sum := joined [a.toNat, b.toNat, c.toNat, d.toNat] + joined [a'.toNat, b'.toNat, c'.toNat, d'.toNat] + flag.toNat
    chainValue (chain false a b c d a' b' c' d' flag) = sum % 2 ^ 128 ∧
      (chain false a b c d a' b' c' d' flag).2 = decide (2 ^ 128 ≤ sum) := by
  intro sum
  have low := sum_wide a b a' b' flag
  have high := sum_wide c d c' d' (Ops.addcU32 b b' (Ops.addcU32 a a' flag).2).2
  dsimp only at low high
  simp only [chain, chainValue, joined, Bool.false_eq_true, ite_false, sum]
  generalize Ops.addcU32 b b' (Ops.addcU32 a a' flag).2 = second at *
  generalize Ops.addcU32 d d' (Ops.addcU32 c c' second.2).2 = fourth at *
  obtain ⟨lowValue, lowFlag⟩ := low
  obtain ⟨highValue, highFlag⟩ := high
  rw [highFlag]
  have := Bool.toNat_le flag
  have flagValue : second.2.toNat = if 2 ^ 64 ≤ a.toNat + 2 ^ 32 * b.toNat + (a'.toNat + 2 ^ 32 * b'.toNat) + flag.toNat
      then 1 else 0 := by
    rw [lowFlag]
    split_ifs with carried <;> [rw [decide_eq_true carried]; rw [decide_eq_false carried]] <;> rfl
  have := a.isLt
  have := b.isLt
  have := a'.isLt
  have := b'.isLt
  refine ⟨?_, decide_eq_decide.mpr ?_⟩ <;> split_ifs at flagValue <;> omega

theorem chain_sub (a b c d a' b' c' d' : Word) (flag : Bool) :
    let difference : Int := (joined [a.toNat, b.toNat, c.toNat, d.toNat] : Int) -
      joined [a'.toNat, b'.toNat, c'.toNat, d'.toNat] - flag.toNat
    (chainValue (chain true a b c d a' b' c' d' flag) : Int) = difference % 2 ^ 128 ∧
      (chain true a b c d a' b' c' d' flag).2 = decide (difference < 0) := by
  intro difference
  have low := difference_wide a b a' b' flag
  have high := difference_wide c d c' d' (Ops.subbU32 b b' (Ops.subbU32 a a' flag).2).2
  dsimp only at low high
  simp only [chain, chainValue, joined, ite_true, difference]
  generalize Ops.subbU32 b b' (Ops.subbU32 a a' flag).2 = second at *
  generalize Ops.subbU32 d d' (Ops.subbU32 c c' second.2).2 = fourth at *
  obtain ⟨lowValue, lowFlag⟩ := low
  obtain ⟨highValue, highFlag⟩ := high
  rw [highFlag]
  have := Bool.toNat_le flag
  have flagValue : second.2.toNat = if ((a.toNat + 2 ^ 32 * b.toNat : Nat) : Int) - (a'.toNat + 2 ^ 32 * b'.toNat : Nat) -
      flag.toNat < 0 then 1 else 0 := by
    rw [lowFlag]
    split_ifs with borrowed <;> [rw [decide_eq_true borrowed]; rw [decide_eq_false borrowed]] <;> rfl
  have := a.isLt
  have := b.isLt
  have := a'.isLt
  have := b'.isLt
  refine ⟨?_, decide_eq_decide.mpr ?_⟩ <;> split_ifs at flagValue <;> omega

theorem wrap_nat_quad (value : Nat) : wrapQuad value = value % 2 ^ 128 := by
  unfold wrapQuad
  omega

/-! ### Products -/

theorem product_words (a b : Word) : ∃ low high : Nat, (VOp2.mulLoU32.eval a b).toNat = low ∧
    (VOp2.mulHiU32.eval a b).toNat = high ∧ a.toNat * b.toNat = low + 2 ^ 32 * high ∧ low < 2 ^ 32 := by
  refine ⟨_, _, mulLo_nat a b, mulHi_nat a b, ?_, by omega⟩
  omega

theorem add3_nat (a b c : Word) : (VOp3.add3.eval a b c).toNat = (a.toNat + b.toNat + c.toNat) % 2 ^ 32 := by
  rw [VOp3.eval, BitVec.toNat_add, BitVec.toNat_add, Nat.mod_add_mod]

/-- What `quadProduct` computes. -/
def productWords (a b c d a' b' c' d' : Word) : Word × Word × Word × Word :=
  let low := VOp2.mulLoU32.eval
  let high := VOp2.mulHiU32.eval
  let p := Ops.addcU32 (low b a') (high a a') false
  let q := Ops.addcU32 (low c a') (high b a') p.2
  let r := Ops.addcU32 (low d a') (high c a') q.2
  let s := Ops.addcU32 (low b b') (high a b') false
  let t := Ops.addcU32 (low c b') (high b b') s.2
  let u := Ops.addcU32 p.1 (low a b') false
  let v := Ops.addcU32 q.1 s.1 u.2
  let w := Ops.addcU32 r.1 t.1 v.2
  let x := VOp3.add3.eval (low b c') (high a c') w.1
  let y := Ops.addcU32 v.1 (low a c') false
  let z := Ops.addcU32 x 0 y.2
  (low a a', u.1, y.1, VOp2.addU32.eval z.1 (low a d'))

/-- The state after `quadProduct`: the words of the product are among the 28 words. -/
theorem product_eval (more : List Word) (a b c d a' b' c' d' : Word) :
    let words := productWords a b c d a' b' c' d'
    [0, 17, 24, 27].map ((evalSteps ([a, b, c, d, a', b', c', d'] ++ more) [] true {} quadProduct).words.getD · 0) =
      [words.1, words.2.1, words.2.2.1, words.2.2.2] := by
  simp only [quadProduct]
  evaluate
  rfl

theorem product_value (a b c d a' b' c' d' : Word) :
    let words := productWords a b c d a' b' c' d'
    joined [words.1.toNat, words.2.1.toNat, words.2.2.1.toNat, words.2.2.2.toNat] =
      joined [a.toNat, b.toNat, c.toNat, d.toNat] * joined [a'.toNat, b'.toNat, c'.toNat, d'.toNat] % 2 ^ 128 := by
  obtain ⟨l₀₀, h₀₀, el₀₀, eh₀₀, e₀₀, s₀₀⟩ := product_words a a'
  obtain ⟨l₁₀, h₁₀, el₁₀, eh₁₀, e₁₀, s₁₀⟩ := product_words b a'
  obtain ⟨l₂₀, h₂₀, el₂₀, eh₂₀, e₂₀, s₂₀⟩ := product_words c a'
  obtain ⟨l₃₀, h₃₀, el₃₀, -, e₃₀, s₃₀⟩ := product_words d a'
  obtain ⟨l₀₁, h₀₁, el₀₁, eh₀₁, e₀₁, s₀₁⟩ := product_words a b'
  obtain ⟨l₁₁, h₁₁, el₁₁, eh₁₁, e₁₁, s₁₁⟩ := product_words b b'
  obtain ⟨l₂₁, h₂₁, el₂₁, -, e₂₁, s₂₁⟩ := product_words c b'
  obtain ⟨l₀₂, h₀₂, el₀₂, eh₀₂, e₀₂, s₀₂⟩ := product_words a c'
  obtain ⟨l₁₂, h₁₂, el₁₂, -, e₁₂, s₁₂⟩ := product_words b c'
  obtain ⟨l₀₃, h₀₃, el₀₃, -, e₀₃, s₀₃⟩ := product_words a d'
  -- The product up to multiples of `2 ^ 128`.
  have expand : ∃ rest, joined [a.toNat, b.toNat, c.toNat, d.toNat] * joined [a'.toNat, b'.toNat, c'.toNat, d'.toNat] =
      l₀₀ + 2 ^ 32 * (h₀₀ + l₁₀ + l₀₁) + 2 ^ 64 * (h₁₀ + l₂₀ + h₀₁ + l₁₁ + l₀₂) +
        2 ^ 96 * (h₂₀ + l₃₀ + h₁₁ + l₂₁ + h₀₂ + l₁₂ + l₀₃) + 2 ^ 128 * rest := by
    refine ⟨h₃₀ + h₂₁ + h₁₂ + h₀₃ + (d.toNat * b'.toNat + c.toNat * c'.toNat + b.toNat * d'.toNat) +
      2 ^ 32 * (d.toNat * c'.toNat + c.toNat * d'.toNat) + 2 ^ 64 * (d.toNat * d'.toNat), ?_⟩
    simp only [joined]
    linear_combination e₀₀ + 2 ^ 32 * (e₁₀ + e₀₁) + 2 ^ 64 * (e₂₀ + e₁₁ + e₀₂) + 2 ^ 96 * (e₃₀ + e₂₁ + e₁₂ + e₀₃)
  obtain ⟨rest, expand⟩ := expand
  intro words
  rw [expand]
  simp only [words, productWords]
  have nat : ∀ (x y : Word) (flag : Bool), (Ops.addcU32 x y flag).1.toNat + 2 ^ 32 * (Ops.addcU32 x y flag).2.toNat =
      x.toNat + y.toNat + flag.toNat := fun x y flag => (Ops.carry_expected x y flag).1
  have p := nat (VOp2.mulLoU32.eval b a') (VOp2.mulHiU32.eval a a') false
  generalize Ops.addcU32 (VOp2.mulLoU32.eval b a') (VOp2.mulHiU32.eval a a') false = P at *
  have q := nat (VOp2.mulLoU32.eval c a') (VOp2.mulHiU32.eval b a') P.2
  generalize Ops.addcU32 (VOp2.mulLoU32.eval c a') (VOp2.mulHiU32.eval b a') P.2 = Q at *
  have r := nat (VOp2.mulLoU32.eval d a') (VOp2.mulHiU32.eval c a') Q.2
  generalize Ops.addcU32 (VOp2.mulLoU32.eval d a') (VOp2.mulHiU32.eval c a') Q.2 = R at *
  have s := nat (VOp2.mulLoU32.eval b b') (VOp2.mulHiU32.eval a b') false
  generalize Ops.addcU32 (VOp2.mulLoU32.eval b b') (VOp2.mulHiU32.eval a b') false = S at *
  have t := nat (VOp2.mulLoU32.eval c b') (VOp2.mulHiU32.eval b b') S.2
  generalize Ops.addcU32 (VOp2.mulLoU32.eval c b') (VOp2.mulHiU32.eval b b') S.2 = T at *
  have u := nat P.1 (VOp2.mulLoU32.eval a b') false
  generalize Ops.addcU32 P.1 (VOp2.mulLoU32.eval a b') false = U at *
  have v := nat Q.1 S.1 U.2
  generalize Ops.addcU32 Q.1 S.1 U.2 = V at *
  have w := nat R.1 T.1 V.2
  generalize Ops.addcU32 R.1 T.1 V.2 = W at *
  have x : (VOp3.add3.eval (VOp2.mulLoU32.eval b c') (VOp2.mulHiU32.eval a c') W.1).toNat =
      (l₁₂ + h₀₂ + W.1.toNat) % 2 ^ 32 := by
    rw [add3_nat, el₁₂, eh₀₂]
  generalize VOp3.add3.eval (VOp2.mulLoU32.eval b c') (VOp2.mulHiU32.eval a c') W.1 = X at *
  have y := nat V.1 (VOp2.mulLoU32.eval a c') false
  generalize Ops.addcU32 V.1 (VOp2.mulLoU32.eval a c') false = Y at *
  have z := nat X 0 Y.2
  generalize Ops.addcU32 X 0 Y.2 = Z at *
  have last : (VOp2.addU32.eval Z.1 (VOp2.mulLoU32.eval a d')).toNat = (Z.1.toNat + l₀₃) % 2 ^ 32 := by
    rw [VOp2.eval, BitVec.toNat_add, el₀₃]
  rw [last, el₀₀]
  rw [el₁₀, eh₀₀] at p
  rw [el₂₀, eh₁₀] at q
  rw [el₃₀, eh₂₀] at r
  rw [el₁₁, eh₀₁] at s
  rw [el₂₁, eh₁₁] at t
  rw [el₀₁] at u
  rw [el₀₂] at y
  have zero : (0 : Word).toNat = 0 := rfl
  rw [zero] at z
  simp only [Bool.toNat_false, Nat.add_zero] at p q r s t u v w y z
  have top : X.toNat + 2 ^ 32 * ((l₁₂ + h₀₂ + W.1.toNat) / 2 ^ 32) = l₁₂ + h₀₂ + W.1.toNat := by
    rw [x, Nat.mod_add_div]
  have highest := Nat.mod_add_div (Z.1.toNat + l₀₃) (2 ^ 32)
  generalize (l₁₂ + h₀₂ + W.1.toNat) / 2 ^ 32 = topCarry at top
  generalize (Z.1.toNat + l₀₃) / 2 ^ 32 = highestCarry at highest
  have small := joined_small (VOp2.mulLoU32.eval a a') U.1 Y.1 (VOp2.addU32.eval Z.1 (VOp2.mulLoU32.eval a d'))
  rw [last, el₀₀] at small
  generalize (Z.1.toNat + l₀₃) % 2 ^ 32 = L at *
  have total : joined [l₀₀, U.1.toNat, Y.1.toNat, L] +
      2 ^ 128 * (R.2.toNat + T.2.toNat + W.2.toNat + topCarry + Z.2.toNat + highestCarry) =
      l₀₀ + 2 ^ 32 * (h₀₀ + l₁₀ + l₀₁) + 2 ^ 64 * (h₁₀ + l₂₀ + h₀₁ + l₁₁ + l₀₂) +
        2 ^ 96 * (h₂₀ + l₃₀ + h₁₁ + l₂₁ + h₀₂ + l₁₂ + l₀₃) := by
    simp only [joined]
    linear_combination 2 ^ 32 * (p + u) + 2 ^ 64 * (q + s + v + y) + 2 ^ 96 * (r + t + w + top + z + highest)
  rw [← total, Nat.add_assoc, ← Nat.mul_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

/-! ### The rows -/

theorem quad_sign_free_expected : QuadSignFreeExpected := by
  intro signed a b
  have same : ∀ value : Nat, readQuad signed value % 2 ^ 128 = (value : Int) % 2 ^ 128 := fun value => by
    unfold readQuad
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩ <;> unfold wrapQuad
  · rw [Int.add_emod, same, same, ← Int.add_emod]
  · rw [Int.sub_emod, same, same, ← Int.sub_emod]
  · rw [Int.mul_emod, same, same, ← Int.mul_emod]

theorem quad_bitwise (op : VOp2) (natOp : Nat → Nat → Nat) (bitOp : Bool → Bool → Bool)
    (idle : bitOp false false = false) (spec : ∀ x y i, (natOp x y).testBit i = bitOp (x.testBit i) (y.testBit i))
    (onWords : ∀ a b : Word, (op.eval a b).toNat = natOp a.toNat b.toNat) :
    QuadBinary (quadEach op) fun a b => (natOp a b : Nat) := by
  refine implements_binary (by cases op <;> first | decide | (rename_i target; cases target <;> decide)) rfl
    (by cases op <;> first | decide | (rename_i target; cases target <;> decide)) rfl
    fun a b c d a' b' c' d' => ⟨_, _, _, _, rfl, ?_⟩
  change joined [(op.eval a a').toNat, (op.eval b b').toNat, (op.eval c c').toNat, (op.eval d d').toNat] = _
  have value : joined [(op.eval a a').toNat, (op.eval b b').toNat, (op.eval c c').toNat, (op.eval d d').toNat] =
      natOp (joined [a.toNat, b.toNat, c.toNat, d.toNat]) (joined [a'.toNat, b'.toNat, c'.toNat, d'.toNat]) := by
    have zero : natOp 0 0 = 0 := Nat.eq_of_testBit_eq fun i => by rw [spec]; simp [idle]
    simp only [joined, onWords]
    rw [split_bits natOp bitOp idle spec _ _ _ _ a.isLt a'.isLt, split_bits natOp bitOp idle spec _ _ _ _ b.isLt b'.isLt,
      split_bits natOp bitOp idle spec _ _ _ _ c.isLt c'.isLt, split_bits natOp bitOp idle spec _ _ _ _ d.isLt d'.isLt, zero]
  rw [← value]
  exact (wrap_small (joined_small ..)).symm

theorem quad_plain_expected : QuadPlainExpected := by
  refine ⟨?_, ?_, ?_, quad_bitwise .and _ _ rfl (fun _ _ _ => Nat.testBit_and ..) fun _ _ => BitVec.toNat_and ..,
    quad_bitwise .or _ _ rfl (fun _ _ _ => Nat.testBit_or ..) fun _ _ => BitVec.toNat_or ..,
    quad_bitwise .xor _ _ rfl (fun _ _ _ => Nat.testBit_xor ..) fun _ _ => BitVec.toNat_xor ..⟩
  · refine implements_binary (by decide) rfl (by decide) rfl fun a b c d a' b' c' d' => ⟨_, _, _, _, rfl, ?_⟩
    refine ((chain_add a b c d a' b' c' d' false).1).trans ?_
    simp only [Bool.toNat_false, Nat.add_zero]
    rw [← Nat.cast_add, wrap_nat_quad]
  · refine implements_binary (by decide) rfl (by decide) rfl fun a b c d a' b' c' d' => ⟨_, _, _, _, rfl, ?_⟩
    have value := (chain_sub a b c d a' b' c' d' false).1
    simp only [Bool.toNat_false, Nat.cast_zero, sub_zero] at value
    unfold wrapQuad
    rw [← value]
    rfl
  · refine implements_binary (by decide) rfl (by decide) rfl fun a b c d a' b' c' d' =>
      ⟨_, _, _, _, product_eval [] a b c d a' b' c' d', ?_⟩
    refine (product_value a b c d a' b' c' d').trans ?_
    rw [← Nat.cast_mul, wrap_nat_quad]

/-! ### Order -/

def signFlip (signed : Bool) (a : Word) : Word := VOp2.xor.eval (if signed then 0x80000000 else 0) a

theorem signFlip_value (signed : Bool) (a : Word) : (signFlip signed a).toNat =
    if signed then (if 2 ^ 31 ≤ a.toNat then a.toNat - 2 ^ 31 else a.toNat + 2 ^ 31) else a.toNat := by
  have small := a.isLt
  cases signed
  · change ((0 : Word) ^^^ a).toNat = a.toNat
    exact congrArg BitVec.toNat BitVec.zero_xor
  · change ((0x80000000 : Word) ^^^ a).toNat = _
    have low : (0x80000000 ^^^ a.toNat) % 2 ^ 31 = a.toNat % 2 ^ 31 := by
      rw [Nat.xor_mod_two_pow, show 0x80000000 % 2 ^ 31 = 0 from rfl, Nat.zero_xor]
    have high : (0x80000000 ^^^ a.toNat) / 2 ^ 31 = 1 ^^^ a.toNat / 2 ^ 31 := by
      rw [Nat.xor_div_two_pow, show 0x80000000 / 2 ^ 31 = 1 from rfl]
    rw [BitVec.toNat_xor, show (0x80000000 : Word).toNat = 0x80000000 from rfl]
    generalize 0x80000000 ^^^ a.toNat = flipped at low high ⊢
    simp only [ite_true]
    split_ifs with negative
    · rw [show a.toNat / 2 ^ 31 = 1 by omega, show 1 ^^^ 1 = 0 from rfl] at high
      omega
    · rw [show a.toNat / 2 ^ 31 = 0 by omega, show 1 ^^^ 0 = 1 from rfl] at high
      omega

def lessQuad (signed : Bool) (a b c d a' b' c' d' : Word) : Bool :=
  (chain true a b c (signFlip signed d) a' b' c' (signFlip signed d') false).2

/-- The three low words are below `2 ^ 96`. -/
theorem joined_top (a b c : Word) : ∃ low < 2 ^ 96, ∀ top : Nat, joined [a.toNat, b.toNat, c.toNat, top] = low + 2 ^ 96 * top := by
  have := a.isLt
  have := b.isLt
  have := c.isLt
  refine ⟨a.toNat + 2 ^ 32 * b.toNat + 2 ^ 64 * c.toNat, by omega, fun top => ?_⟩
  simp only [joined]
  ring

theorem less_quad (signed : Bool) (a b c d a' b' c' d' : Word) :
    lessQuad signed a b c d a' b' c' d' =
      decide (readQuad signed (joined [a.toNat, b.toNat, c.toNat, d.toNat]) <
        readQuad signed (joined [a'.toNat, b'.toNat, c'.toNat, d'.toNat])) := by
  rw [lessQuad, (chain_sub ..).2]
  apply decide_eq_decide.mpr
  obtain ⟨low, small, value⟩ := joined_top a b c
  obtain ⟨low', small', value'⟩ := joined_top a' b' c'
  have := d.isLt
  have := d'.isLt
  simp only [value, value', signFlip_value, readQuad, Bool.toNat_false]
  generalize d.toNat = top at *
  generalize d'.toNat = top' at *
  cases signed
  · simp only [Bool.false_eq_true, ite_false, false_and]
    omega
  · simp only [ite_true, true_and]
    by_cases negative : 2 ^ 31 ≤ top <;> by_cases negative' : 2 ^ 31 ≤ top' <;>
      simp only [negative, negative', ite_true, ite_false] <;> split_ifs <;> omega

theorem wrap_quad_read (signed : Bool) {value : Nat} (small : value < 2 ^ 128) : wrapQuad (readQuad signed value) = value := by
  unfold wrapQuad readQuad
  split_ifs <;> omega

theorem joined_choice (mask : Bool) (a b c d a' b' c' d' : Word) :
    joined [(if mask then a' else a).toNat, (if mask then b' else b).toNat, (if mask then c' else c).toNat,
      (if mask then d' else d).toNat] =
      if mask then joined [a'.toNat, b'.toNat, c'.toNat, d'.toNat] else joined [a.toNat, b.toNat, c.toNat, d.toNat] := by
  cases mask <;> rfl

theorem below_zero (signed : Bool) (a b c d : Word) :
    ((VCmp.i32 .lt).eval d 0 && (VCmp.u32 .eq).eval 0 (if signed then 0 else 1)) =
      decide (readQuad signed (joined [a.toNat, b.toNat, c.toNat, d.toNat]) < 0) := by
  have order : (VCmp.i32 .lt).eval d 0 = decide (d.toInt < 0) := compare_reading true .lt d 0
  rw [order]
  cases signed
  · rw [show (VCmp.u32 .eq).eval 0 (if false = true then 0 else 1) = false from rfl, Bool.and_false]
    exact (decide_eq_false (by simp [readQuad])).symm
  · rw [show (VCmp.u32 .eq).eval 0 (if true = true then 0 else 1) = true from rfl, Bool.and_true]
    apply decide_eq_decide.mpr
    obtain ⟨low, small, value⟩ := joined_top a b c
    have := d.isLt
    rw [toInt_cases, value]
    simp only [readQuad, true_and]
    split_ifs <;> omega

theorem quad_min (signed : Bool) :
    QuadBinary (quadChoice false false signed) fun a b => min (readQuad signed a) (readQuad signed b) := by
  refine implements_binary (by cases signed <;> decide) rfl (by cases signed <;> decide) rfl
    fun a b c d a' b' c' d' => ?_
  let mask := lessQuad signed a b c d a' b' c' d'
  refine ⟨if mask then a else a', if mask then b else b', if mask then c else c', if mask then d else d', rfl, ?_⟩
  simp only [mask]
  rw [joined_choice, less_quad]
  have small := joined_small a b c d
  have small' := joined_small a' b' c' d'
  split_ifs with less <;> rw [decide_eq_true_eq] at less
  · rw [min_eq_left less.le, wrap_quad_read signed small]
  · rw [min_eq_right (not_lt.mp less), wrap_quad_read signed small']

/-- The words of `quadChoice true false`. -/
theorem quad_max_words (signed : Bool) (a b c d a' b' c' d' : Word) :
    let mask := lessQuad signed a b c d a' b' c' d'
    ((quadChoice true false signed).eval [a, b, c, d, a', b', c', d'] []).1 =
      [if mask then a' else a, if mask then b' else b, if mask then c' else c, if mask then d' else d] := by
  cases signed <;> rfl

theorem quad_max (signed : Bool) :
    QuadBinary (quadChoice true false signed) fun a b => max (readQuad signed a) (readQuad signed b) := by
  refine implements_binary (by cases signed <;> decide) rfl (by cases signed <;> decide) rfl
    fun a b c d a' b' c' d' => ?_
  let mask := lessQuad signed a b c d a' b' c' d'
  refine ⟨if mask then a' else a, if mask then b' else b, if mask then c' else c, if mask then d' else d, rfl, ?_⟩
  simp only [mask]
  rw [joined_choice, less_quad]
  have small := joined_small a b c d
  have small' := joined_small a' b' c' d'
  split_ifs with less <;> rw [decide_eq_true_eq] at less
  · rw [max_eq_right less.le, wrap_quad_read signed small']
  · rw [max_eq_left (not_lt.mp less), wrap_quad_read signed small]

theorem quad_relu (signed : Bool) :
    QuadBinary (quadChoice true true signed) fun a b => max (max (readQuad signed a) (readQuad signed b)) 0 := by
  refine implements_binary (by cases signed <;> decide) rfl (by cases signed <;> decide) rfl
    fun a b c d a' b' c' d' => ?_
  let mask := lessQuad signed a b c d a' b' c' d'
  let w := if mask then a' else a
  let x := if mask then b' else b
  let y := if mask then c' else c
  let z := if mask then d' else d
  let negative := (VCmp.i32 .lt).eval z 0 && (VCmp.u32 .eq).eval 0 (if signed then 0 else 1)
  refine ⟨if negative then 0 else w, if negative then 0 else x, if negative then 0 else y,
    if negative then 0 else z, ?_, ?_⟩
  · have state : ((quadChoice true false signed).eval [a, b, c, d, a', b', c', d'] []).1 = [w, x, y, z] :=
        quad_max_words signed a b c d a' b' c' d'
    simp only [quadChoice, ite_true, Bool.false_eq_true, ite_false, List.append_nil, Code.eval] at state ⊢
    rw [evalSteps_append]
    let first := quadLess signed 0 quadA quadB 0 ++ quadSelect quadA quadB (.tmp 3)
    have size := evalSteps_length [a, b, c, d, a', b', c', d'] [] true {} first
    simp only [first] at size
    generalize evalSteps [a, b, c, d, a', b', c', d'] [] true {}
      (quadLess signed 0 quadA quadB 0 ++ quadSelect quadA quadB (.tmp 3)) = env at *
    obtain ⟨words, masks⟩ := env
    obtain ⟨wordCount, maskCount⟩ := size
    have wordShape := list_shape words 0
    have maskShape := list_shape masks false
    rw [show words.length = 10 from wordCount] at wordShape
    rw [show masks.length = 4 from maskCount] at maskShape
    obtain ⟨p₀, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, rfl⟩ : ∃ p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉, words = [p₀, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉] :=
      ⟨_, _, _, _, _, _, _, _, _, _, wordShape⟩
    obtain ⟨m₀, m₁, m₂, m₃, rfl⟩ : ∃ m₀ m₁ m₂ m₃, masks = [m₀, m₁, m₂, m₃] := ⟨_, _, _, _, maskShape⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at state
    obtain ⟨first, second, third, fourth⟩ := state
    simp only [negative]
    clear_value w x y z
    subst first second third fourth
    rfl
  have most : readQuad signed (joined [w.toNat, x.toNat, y.toNat, z.toNat]) =
      max (readQuad signed (joined [a.toNat, b.toNat, c.toNat, d.toNat]))
        (readQuad signed (joined [a'.toNat, b'.toNat, c'.toNat, d'.toNat])) := by
    simp only [w, x, y, z, mask]
    rw [joined_choice, less_quad]
    split_ifs with less <;> rw [decide_eq_true_eq] at less
    · rw [max_eq_right less.le]
    · rw [max_eq_left (not_lt.mp less)]
  rw [← most, joined_choice]
  simp only [negative, below_zero signed w x y z]
  split_ifs with below <;> rw [decide_eq_true_eq] at below
  · rw [max_eq_right below.le]
    rfl
  · rw [max_eq_left (not_lt.mp below), wrap_quad_read signed (joined_small ..)]

theorem quad_choice_expected : QuadChoiceExpected := fun signed => ⟨quad_min signed, quad_max signed, quad_relu signed⟩

/-! ### One operand -/

theorem quad_negate (a b c d : Word) :
    chainValue (chain true 0 0 0 0 a b c d false) = wrapQuad (-(joined [a.toNat, b.toNat, c.toNat, d.toNat] : Int)) := by
  have value := (chain_sub 0 0 0 0 a b c d false).1
  have zero : joined [(0 : Word).toNat, (0 : Word).toNat, (0 : Word).toNat, (0 : Word).toNat] = 0 := rfl
  rw [zero] at value
  simp only [Bool.toNat_false, Nat.cast_zero, sub_zero, zero_sub] at value
  unfold wrapQuad
  rw [← value]
  rfl

theorem sign_mask (signed : Bool) (d : Word) :
    (VCmp.u32 .ne).eval (VOp2.and.eval (if signed then 0x80000000 else 0) d) 0 = (signed && decide (2 ^ 31 ≤ d.toNat)) := by
  have order : ∀ x : Word, (VCmp.u32 .ne).eval x 0 = decide ((x.toNat : Int) ≠ 0) := fun x => compare_reading false .ne x 0
  rw [order]
  cases signed
  · change decide ((((0 : Word) &&& d).toNat : Int) ≠ 0) = false
    rw [show (0 : Word) &&& d = 0 from BitVec.zero_and]
    rfl
  · change decide ((((0x80000000 : Word) &&& d).toNat : Int) ≠ 0) = _
    have small := d.isLt
    have low : (0x80000000 &&& d.toNat) % 2 ^ 31 = 0 := by
      rw [Nat.and_mod_two_pow, show 0x80000000 % 2 ^ 31 = 0 from rfl, Nat.zero_and]
    have high : (0x80000000 &&& d.toNat) / 2 ^ 31 = 1 &&& d.toNat / 2 ^ 31 := by
      rw [Nat.and_div_two_pow, show 0x80000000 / 2 ^ 31 = 1 from rfl]
    rw [Bool.true_and, BitVec.toNat_and, show (0x80000000 : Word).toNat = 0x80000000 from rfl]
    generalize 0x80000000 &&& d.toNat = masked at *
    apply decide_eq_decide.mpr
    by_cases negative : 2 ^ 31 ≤ d.toNat
    · rw [show d.toNat / 2 ^ 31 = 1 by omega, show 1 &&& 1 = 1 from rfl] at high
      omega
    · rw [show d.toNat / 2 ^ 31 = 0 by omega, show 1 &&& 0 = 0 from rfl] at high
      omega

theorem quad_unary_expected : QuadUnaryExpected := by
  refine ⟨?_, ?_, fun signed => ?_⟩
  · exact implements_unary (by decide) rfl (by decide) rfl fun a b c d => ⟨_, _, _, _, rfl, quad_negate a b c d⟩
  · refine implements_unary (by decide) rfl (by decide) rfl fun a b c d => ⟨_, _, _, _, rfl, ?_⟩
    have flipped : ∀ x : Word, (VOp1.not.eval x).toNat = 2 ^ 32 - 1 - x.toNat := fun x => BitVec.toNat_not
    have := a.isLt
    have := b.isLt
    have := c.isLt
    have := d.isLt
    change joined [(VOp1.not.eval a).toNat, (VOp1.not.eval b).toNat, (VOp1.not.eval c).toNat, (VOp1.not.eval d).toNat] = _
    simp only [flipped]
    have value : joined [2 ^ 32 - 1 - a.toNat, 2 ^ 32 - 1 - b.toNat, 2 ^ 32 - 1 - c.toNat, 2 ^ 32 - 1 - d.toNat] +
        joined [a.toNat, b.toNat, c.toNat, d.toNat] = 2 ^ 128 - 1 := by
      simp only [joined]
      omega
    generalize joined [a.toNat, b.toNat, c.toNat, d.toNat] = operand at *
    generalize joined [2 ^ 32 - 1 - a.toNat, 2 ^ 32 - 1 - b.toNat, 2 ^ 32 - 1 - c.toNat, 2 ^ 32 - 1 - d.toNat] = result at *
    unfold wrapQuad
    omega
  · refine implements_unary (by cases signed <;> decide) rfl (by cases signed <;> decide) rfl fun a b c d => ?_
    let flag := (VCmp.u32 .ne).eval (VOp2.and.eval (if signed then 0x80000000 else 0) d) 0
    let negated := (chain true 0 0 0 0 a b c d false).1
    refine ⟨if flag then negated.1 else a, if flag then negated.2.1 else b, if flag then negated.2.2.1 else c,
      if flag then negated.2.2.2 else d, rfl, ?_⟩
    rw [joined_choice]
    have value : joined [negated.1.toNat, negated.2.1.toNat, negated.2.2.1.toNat, negated.2.2.2.toNat] = _ :=
      quad_negate a b c d
    rw [value]
    simp only [flag, sign_mask]
    cases signed
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false, readQuad, false_and, Nat.abs_cast]
      exact (wrap_small (joined_small ..)).symm
    · simp only [Bool.true_and, decide_eq_true_eq, readQuad, true_and]
      obtain ⟨low, least, value⟩ := joined_top a b c
      have small := joined_small a b c d
      rw [value] at small ⊢
      generalize d.toNat = top at *
      by_cases negative : 2 ^ 31 ≤ top
      · have large : 2 ^ 127 ≤ low + 2 ^ 96 * top := by omega
        generalize low + 2 ^ 96 * top = operand at *
        rw [ite_eq_left negative, ite_eq_left large, abs_of_neg (by omega)]
        unfold wrapQuad
        omega
      · have positive : ¬2 ^ 127 ≤ low + 2 ^ 96 * top := by omega
        rw [ite_eq_right negative, ite_eq_right positive, Nat.abs_cast]
        exact (wrap_small small).symm

/-! ### `addc`, `mad.lo`, `setp`, `selp` -/

theorem quad_carry_expected : QuadCarryExpected := by
  intro subtract carryIn carryOut
  refine implements (by cases subtract <;> cases carryIn <;> cases carryOut <;> decide) rfl
    (by cases subtract <;> cases carryIn <;> cases carryOut <;> decide) fun sources bits count one expected found => ?_
  match sources, count, bits, one with
  | [a, b, c, d, a', b', c', d'], _, [flag], _ =>
    cases found
    have carry : (if (carryIn && flag) = true then (1 : Int) else 0) = ((carryIn && flag).toNat : Int) := by
      cases carryIn && flag <;> rfl
    let result := chain subtract a b c d a' b' c' d' (carryIn && flag)
    have evaluated : ((Code.eval
        { steps := quadCarry subtract 0 quadA quadB (if carryIn then some (.src 0) else none)
          words := [.tmp 0, .tmp 1, .tmp 2, .tmp 3], masks := if carryOut then [3] else [] }
        [a, b, c, d, a', b', c', d'] [flag])) =
        ([result.1.1, result.1.2.1, result.1.2.2.1, result.1.2.2.2], if carryOut then [result.2] else []) := by
      cases subtract <;> cases carryIn <;> cases carryOut <;> cases flag <;> rfl
    rw [evaluated]
    have inputs : values (quad ++ quad) [a, b, c, d, a', b', c', d'] =
        [a.toNat, b.toNat, c.toNat, d.toNat, a'.toNat, b'.toNat, c'.toNat, d'.toNat] := rfl
    simp only [inputs, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.headD_cons, carry]
    obtain ⟨carried, same⟩ : ∃ carried, (carryIn && flag) = carried := ⟨_, rfl⟩
    have value : ∀ decision : Decidable (carried = true), (@ite Int (carried = true) decision 1 0) = carried.toNat := by
      intro decision
      cases carried <;> simp
    simp only [result, same, value]
    cases subtract
    · have sum := chain_add a b c d a' b' c' d' carried
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨words_of_value (sum.1.trans ?_), ?_⟩
      · rw [← wrap_nat_quad]
        rw [Nat.cast_add, Nat.cast_add]
      · cases carryOut
        · rfl
        · simp only [ite_true, List.cons.injEq, and_true]
          refine sum.2.trans (decide_eq_decide.mpr ?_)
          generalize joined [a.toNat, b.toNat, c.toNat, d.toNat] = first
          generalize joined [a'.toNat, b'.toNat, c'.toNat, d'.toNat] = second
          generalize carried.toNat = third
          omega
    · have difference := chain_sub a b c d a' b' c' d' carried
      simp only [ite_true]
      refine ⟨words_of_value ?_, ?_⟩
      · unfold wrapQuad
        rw [← difference.1]
        rfl
      · cases carryOut
        · rfl
        · simp only [ite_true, List.cons.injEq, and_true]
          exact difference.2

theorem twelve_words {sources : List Word} (count : sources.length = 12) :
    ∃ a b c d a' b' c' d' e f g h, sources = [a, b, c, d, a', b', c', d', e, f, g, h] := by
  have shape := list_shape sources 0
  rw [count] at shape
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, shape⟩

theorem quad_mad_expected : QuadMadExpected := by
  have closed : quadMad.Closed 0 := by decide
  refine implements closed rfl (by decide) fun sources bits count none expected found => ?_
  obtain rfl := List.length_eq_zero_iff.mp none
  obtain ⟨a, b, c, d, a', b', c', d', e, f, g, h, rfl⟩ := twelve_words count
  · cases found
    refine ⟨?_, rfl⟩
    let product := productWords a b c d a' b' c' d'
    let result := (chain false product.1 product.2.1 product.2.2.1 product.2.2.2 e f g h false).1
    have evaluated : (quadMad.eval [a, b, c, d, a', b', c', d', e, f, g, h] []).1 =
        [result.1, result.2.1, result.2.2.1, result.2.2.2] := by
      have state := product_eval [e, f, g, h] a b c d a' b' c' d'
      have size := evalSteps_length ([a, b, c, d, a', b', c', d'] ++ [e, f, g, h]) [] true {} quadProduct
      simp only [List.cons_append, List.nil_append] at state size
      simp only [quadMad, Code.eval, evalSteps_append]
      generalize evalSteps [a, b, c, d, a', b', c', d', e, f, g, h] [] true {} quadProduct = env at *
      obtain ⟨words, masks⟩ := env
      obtain ⟨wordCount, maskCount⟩ := size
      have wordShape := list_shape words 0
      have maskShape := list_shape masks false
      rw [show words.length = 28 from wordCount] at wordShape
      rw [show masks.length = 10 from maskCount] at maskShape
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at state
      obtain ⟨first, second, third, fourth⟩ := state
      rw [wordShape, maskShape]
      simp only [result, product]
      rw [← first, ← second, ← third, ← fourth]
      rfl
    rw [evaluated]
    refine words_of_value ?_
    have sum := (chain_add product.1 product.2.1 product.2.2.1 product.2.2.2 e f g h false).1
    have value : joined [product.1.toNat, product.2.1.toNat, product.2.2.1.toNat, product.2.2.2.toNat] = _ :=
      product_value a b c d a' b' c' d'
    refine sum.trans ?_
    rw [value, Bool.toNat_false, Nat.add_zero, Nat.mod_add_mod, ← wrap_nat_quad]
    push_cast
    rfl

theorem quad_equal (a b c d a' b' c' d' : Word) :
    VOp2.or.eval (VOp3.or3.eval (VOp2.xor.eval a a') (VOp2.xor.eval b b') (VOp2.xor.eval c c')) (VOp2.xor.eval d d') = 0 ↔
      joined [a.toNat, b.toNat, c.toNat, d.toNat] = joined [a'.toNat, b'.toNat, c'.toNat, d'.toNat] := by
  change ((a ^^^ a') ||| (b ^^^ b') ||| (c ^^^ c')) ||| (d ^^^ d') = 0#32 ↔ _
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff,
    BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff, ← BitVec.toNat_inj, ← BitVec.toNat_inj, ← BitVec.toNat_inj,
    ← BitVec.toNat_inj]
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := a'.isLt
  have := b'.isLt
  have := c'.isLt
  simp only [joined]
  omega

theorem read_injective (signed : Bool) {a b : Nat} (smallA : a < 2 ^ 128) (smallB : b < 2 ^ 128) :
    readQuad signed a = readQuad signed b ↔ a = b := by
  unfold readQuad
  cases signed
  · simp only [Bool.false_eq_true, false_and, ite_false, Nat.cast_inj]
  · simp only [true_and]
    split_ifs <;> omega

theorem quad_predicate_expected : QuadPredicateExpected := by
  intro compare signed
  refine implements_bit (by cases compare <;> cases signed <;> decide) (by cases compare <;> rfl)
    (by cases compare <;> cases signed <;> decide) fun sources bits count none => ?_
  obtain rfl := List.length_eq_zero_iff.mp none
  match sources, count with
  | [a, b, c, d, a', b', c', d'], _ =>
    refine ⟨_, rfl, ?_⟩
    change _ = [compareValue compare (readQuad signed (joined [a.toNat, b.toNat, c.toNat, d.toNat]))
      (readQuad signed (joined [a'.toNat, b'.toNat, c'.toNat, d'.toNat]))]
    have below := less_quad signed a b c d a' b' c' d'
    have above := less_quad signed a' b' c' d' a b c d
    have same := quad_equal a b c d a' b' c' d'
    have distinct := read_injective signed (joined_small a b c d) (joined_small a' b' c' d')
    have eqZero : ∀ x : Word, (VCmp.u32 .eq).eval x 0 = decide (x = 0) := fun x =>
      (compare_reading false .eq x 0).trans (decide_eq_decide.mpr (by simp [reading, ← BitVec.toNat_inj]))
    have neZero : ∀ x : Word, (VCmp.u32 .ne).eval x 0 = decide (x ≠ 0) := fun x =>
      (compare_reading false .ne x 0).trans (decide_eq_decide.mpr (by simp [reading, ← BitVec.toNat_inj]))
    cases compare
    case lt => exact congrArg (fun value => [value]) below
    case gt => exact congrArg (fun value => [value]) above
    case le =>
      change [true ^^ lessQuad signed a' b' c' d' a b c d] = _
      rw [above, Bool.true_xor, ← decide_not]
      simp only [compareValue, not_lt]
    case ge =>
      change [true ^^ lessQuad signed a b c d a' b' c' d'] = _
      rw [below, Bool.true_xor, ← decide_not]
      simp only [compareValue, not_lt]
    case eq =>
      refine congrArg (fun value => [value]) ((eqZero _).trans (decide_eq_decide.mpr ?_))
      exact same.trans distinct.symm
    case ne =>
      refine congrArg (fun value => [value]) ((neZero _).trans (decide_eq_decide.mpr ?_))
      exact not_congr (same.trans distinct.symm)

theorem quad_select_expected : QuadSelectExpected := by
  refine implements (by decide) rfl (by decide) fun sources bits count one expected found => ?_
  match sources, count, bits, one with
  | [a, b, c, d, a', b', c', d'], _, [flag], _ =>
    cases found
    refine ⟨?_, rfl⟩
    exact words_of_value (joined_choice flag a' b' c' d' a b c d)

end AMDGPU.Lowering.Rows
