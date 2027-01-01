import AMDGPU.Lowering.Instr.GroupSteps

/-! `wgmma`: the value of the steps is the value that `GroupProduct.sum` states. -/

namespace AMDGPU.Lowering.Rows

theorem foldl_add {Item : Type} (items : List Item) (value : Item → Word) (start : Word) :
    items.foldl (fun sum item => sum + value item) start = start + (items.map value).sum := by
  induction items generalizing start with
  | nil => simp
  | cons item items step => rw [List.foldl_cons, step, List.map_cons, List.sum_cons, BitVec.add_assoc]

/-- The signed byte that a matrix instruction reads. -/
def signedByte (word : Word) : Word := (word.setWidth 8).signExtend 32

theorem byteDot_sum (pairs : List (Word × Word)) (start : Word) :
    byteDot pairs start = start + (pairs.map fun pair => signedByte pair.1 * signedByte pair.2).sum :=
  foldl_add pairs (fun pair => signedByte pair.1 * signedByte pair.2) start

/-- The parts of a byte add up to its integer. -/
theorem parts_signed : ∀ byte : BitVec 8, signedByte (byte.setWidth 32) = BitVec.ofInt 32 (FactorType.s8.integer (byte.setWidth 32)) := by
  decide +kernel

theorem parts_unsigned : ∀ byte : BitVec 8,
    signedByte (BytePart.half.ofWord (byte.setWidth 32)) + (signedByte (BytePart.half.ofWord (byte.setWidth 32)) +
      signedByte (BytePart.bit.ofWord (byte.setWidth 32))) = BitVec.ofInt 32 (FactorType.u8.integer (byte.setWidth 32)) := by
  decide +kernel

theorem parts_sum (type : FactorType) (whole : type.isInteger = true) (code : Word) (small : code.toNat < 2 ^ (8 * type.bytes)) :
    (type.parts.map fun part => signedByte (part.ofWord code)).sum = BitVec.ofInt 32 (type.integer code) := by
  cases type with
  | s8 =>
    rw [byte_code code small]
    simpa [FactorType.parts, BytePart.ofWord] using parts_signed (code.setWidth 8)
  | u8 =>
    rw [byte_code code small]
    simpa [FactorType.parts] using parts_unsigned (code.setWidth 8)
  | _ => cases whole
where
  byte_code (code : Word) (small : code.toNat < 2 ^ 8) : code = (code.setWidth 8).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega

theorem sum_mul_left (word : Word) (words : List Word) : (words.map fun other => word * other).sum = word * words.sum := by
  induction words with
  | nil => simp
  | cons other words step => rw [List.map_cons, List.sum_cons, step, List.sum_cons, BitVec.mul_add]

/-- The products of all pairs of parts are the product of the sums. -/
theorem pairs_sum {Part : Type} (first second : List Part) (left right : Part → Word) :
    ((first.flatMap fun a => second.map fun b => (a, b)).map fun pair => left pair.1 * right pair.2).sum =
      (first.map left).sum * (second.map right).sum := by
  induction first with
  | nil => simp
  | cons part first step =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, step, List.map_cons, List.sum_cons, BitVec.add_mul, List.map_map]
    refine congrArg (· + _) ?_
    have inner := sum_mul_left (left part) (second.map right)
    rw [List.map_map] at inner
    exact inner

theorem sum_add {Item : Type} (items : List Item) (first second : Item → Word) :
    (items.map fun item => first item + second item).sum = (items.map first).sum + (items.map second).sum := by
  induction items with
  | nil => simp
  | cons item items step =>
    simp only [List.map_cons, List.sum_cons, step]
    ac_rfl

theorem sum_none {Item : Type} (items : List Item) : (items.map fun _ => (0#32 : Word)).sum = 0#32 := by
  induction items with
  | nil => rfl
  | cons _ items step => rw [List.map_cons, List.sum_cons, step]; rfl

/-- Sums over two lists in either order. -/
theorem sum_swap {First Second : Type} (firsts : List First) (seconds : List Second) (value : First → Second → Word) :
    (firsts.map fun a => (seconds.map fun b => value a b).sum).sum = (seconds.map fun b => (firsts.map fun a => value a b).sum).sum := by
  induction firsts with
  | nil => exact (sum_none seconds).symm
  | cons a firsts step => simp only [List.map_cons, List.sum_cons, step, sum_add]

theorem ofInt_sum (values : List Int) : BitVec.ofInt 32 values.sum = (values.map (BitVec.ofInt 32)).sum := by
  induction values with
  | nil => rfl
  | cons value values step => rw [List.sum_cons, BitVec.ofInt_add, step, List.map_cons, List.sum_cons]

theorem sum_range_split (value : Nat → Word) (first second : Nat) :
    ((List.range (first + second)).map value).sum =
      ((List.range first).map value).sum + ((List.range second).map fun k => value (first + k)).sum := by
  rw [List.range_add, List.map_append, List.sum_append, List.map_map]
  rfl

theorem sum_zero (value : Nat → Word) (count : Nat) (zero : ∀ k < count, value k = 0#32) :
    ((List.range count).map value).sum = 0#32 := by
  induction count with
  | zero => rfl
  | succ n step =>
    rw [List.range_succ, List.map_append, List.sum_append, step fun k below => zero k (by omega)]
    simp [zero n (by omega)]

namespace GroupProduct

variable (p : GroupProduct)

theorem step_integers (whole : p.a.isInteger = true) (types : p.a.isInteger = p.b.isInteger) (left right : Nat → Word) (start : Word)
    (first : ∀ k, (left k).toNat < 2 ^ (8 * p.a.bytes)) (second : ∀ k, (right k).toNat < 2 ^ (8 * p.b.bytes)) :
    p.stepValue left right start = start + ((List.range p.form.depth).map fun k =>
      BitVec.ofInt 32 (p.a.integer (left k)) * BitVec.ofInt 32 (p.b.integer (right k))).sum := by
  have format : p.form.format = .i8 := by simp [form, whole]
  unfold stepValue
  rw [format, (device p.target).matrixBytes]
  simp only [byteDot_sum, List.map_map]
  rw [foldl_add, ← sum_swap]
  refine congrArg (start + List.sum ·) (List.map_congr_left fun k _ => ?_)
  rw [← parts_sum p.a whole _ (first k), ← parts_sum p.b (types ▸ whole) _ (second k)]
  exact pairs_sum p.a.parts p.b.parts (fun part => signedByte (part.ofWord (left k))) (fun part => signedByte (part.ofWord (right k)))

theorem convert_integer (type : FactorType) (whole : type.isInteger = true) (here : p.a.isInteger = true) (negate : Bool) (code : Word) :
    p.convert type negate code = code := by
  have format : p.form.format = .i8 := by simp [form, here]
  unfold GroupProduct.convert
  rw [format]
  cases type <;> first | (cases negate <;> rfl) | cases whole

theorem total_integers (whole : p.a.isInteger = true) (types : p.a.isInteger = p.b.isInteger) (left right : Nat → Word) (start : Word)
    (first : ∀ k, (left k).toNat < 2 ^ (8 * p.a.bytes)) (second : ∀ k, (right k).toNat < 2 ^ (8 * p.b.bytes)) (n : Nat) :
    p.total n left right start = start + ((List.range (p.form.depth * n)).map fun k =>
      BitVec.ofInt 32 (p.a.integer (left k)) * BitVec.ofInt 32 (p.b.integer (right k))).sum := by
  induction n with
  | zero => simp [total]
  | succ n step =>
    unfold total at step ⊢
    rw [List.range_succ, List.foldl_append, step, List.foldl_cons, List.foldl_nil,
      p.step_integers whole types _ _ _ (fun k => first _) (fun k => second _), Nat.mul_succ, sum_range_split, BitVec.add_assoc]

theorem steps_cover : p.depth ≤ p.form.depth * p.steps := by
  have positive : 0 < p.form.depth := by rcases p.form_cases.2.2.2.2.2 with ⟨depth, h | h | h⟩ <;> omega
  have := Nat.lt_mul_div_succ (p.depth + p.form.depth - 1) positive
  unfold steps
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-- After all steps the registers have the sum of the statement. -/
theorem total_sum (types : p.a.isInteger = p.b.isInteger) (a b : Nat → Word) (start : Word)
    (first : ∀ k < p.depth, (a k).toNat < 2 ^ (8 * p.a.bytes)) (second : ∀ k < p.depth, (b k).toNat < 2 ^ (8 * p.b.bytes)) :
    p.total p.steps (p.coded p.a p.negateA a) (p.coded p.b p.negateB b) start = p.sum start a b := by
  cases whole : p.a.isInteger with
  | false =>
    have parts : p.pairs = [(.whole, .whole)] := by
      rw [pairs, real_parts _ whole, real_parts _ (types.symm.trans whole)]
      rfl
    unfold total stepValue GroupProduct.sum deepDot
    rw [parts, whole]
    rfl
  | true =>
    have whole' := types.symm.trans whole
    have same (type : FactorType) (is : type.isInteger = true) (negate : Bool) (codes : Nat → Word) :
        p.coded type negate codes = fun k => if k < p.depth then codes k else 0 := by
      funext k
      exact p.convert_integer type is whole negate _
    rw [same _ whole, same _ whole', p.total_integers whole types]
    · unfold GroupProduct.sum
      rw [whole, ite_eq_left rfl]
      refine congrArg (start + ·) ?_
      obtain ⟨rest, covers⟩ := Nat.exists_eq_add_of_le p.steps_cover
      have zero (type : FactorType) : type.integer 0#32 = 0 := by simp [FactorType.integer]
      rw [covers, sum_range_split, sum_zero _ rest fun k _ => by simp [zero], BitVec.add_zero, ofInt_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun k member => ?_)
      have inside := List.mem_range.mp member
      simp only [inside, ite_true, Function.comp_apply, BitVec.ofInt_mul]
    · intro k
      split_ifs with inside
      · exact first k inside
      · exact Nat.two_pow_pos _
    · intro k
      split_ifs with inside
      · exact second k inside
      · exact Nat.two_pow_pos _

end GroupProduct

end AMDGPU.Lowering.Rows
