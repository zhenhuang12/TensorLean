import AMDGPU.Lowering.Instr.GroupValueSpec
import AMDGPU.Lowering.Instr.GroupSums
import AMDGPU.Reconstruct.Numerics.TensorCore

/-! Proof of the distance of a floating-point result of `wgmma` from the exact sum. -/

namespace AMDGPU.Lowering.Rows

open AMDGPU.Reconstruct.Numerics
open Spec.Numerics (FloatFormat)

theorem opposite_number (value : Value) (x : ℚ) (known : value.number? = some x) : (F32.opposite value).number? = some (-x) := by
  cases value with
  | finite negative magnitude =>
    cases known
    exact congrArg some (F32.signed_not negative magnitude)
  | _ => cases known

theorem format_width (type : FactorType) (real : type.isInteger = false) : FloatCode.width type.format = 8 * type.bytes := by
  cases type <;> first | rfl | cases real

/-- The code of a number, from a word that holds it. -/
theorem word_value (F : FloatFormat) (word : Word) (small : word.toNat < 2 ^ FloatCode.width F) :
    codeNumber? F word.toNat = (FloatCode.decode F (word.setWidth _)).number? := by
  rw [← codeValue_eq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt small]
  rfl

theorem zero_number (type : FactorType) : codeNumber? type.format (0 : Word).toNat = some 0 := by
  cases type <;> norm_num [codeNumber?, codeValue, FactorType.format, Value.number?, F32.signed,
    FloatFormat.fp16, FloatFormat.bf16, FloatFormat.fp32, FloatFormat.e4m3fn, FloatFormat.e5m2]

namespace GroupProduct

variable (p : GroupProduct)

theorem real_format (real : p.a.isInteger = false) :
    let format := (if p.form.format = .f32 then .fp32 else if p.form.format = .bf16 then .bf16 else .fp16 : FloatFormat)
    Factors.left p.target p.form.format = format ∧ Factors.right p.target p.form.format = format ∧ FloatCode.width format = p.form.itemBits ∧
      p.form.format ≠ .f32Flush ∧ p.form.format ≠ .i8 := by
  have formats : p.form.format = .bf16 ∨ p.form.format = .f16 ∨ p.form.format = .f32 := by
    simp only [form, real]
    split_ifs <;> simp_all
  rcases formats with format | format | format <;> rw [format] <;>
    simp [Factors.left, Factors.right, MatrixForm.itemBits, format] <;> rfl

theorem converted_number (realA : p.a.isInteger = false) (types : p.a.isInteger = p.b.isInteger) (type : FactorType)
    (one : type = p.a ∨ type = p.b) (real : type.isInteger = false) (negate : Bool) (code : Word) (small : code.toNat < 2 ^ (8 * type.bytes))
    (finite : (codeNumber? type.format code.toNat).isSome) :
    codeNumber? (Factors.left p.target p.form.format) (p.convert type negate code).toNat = some (type.number negate code) := by
  obtain ⟨left, -, width, -⟩ := p.real_format realA
  have number := codeNumber?_codeNumber finite
  have source := word_value type.format code (by rw [format_width type real]; exact small)
  have known : FloatCode.decode type.format (code.setWidth _) ≠ .nan := fun nan => by
    rw [source, nan] at finite
    cases finite
  have converted := factor_code_expected p type negate code types one real small known
  rw [left, word_value _ _ (by rw [width]; exact p.convert_small type negate code types one small), converted]
  rw [number] at source
  unfold FactorType.number
  cases negate with
  | false => exact source.symm
  | true => exact opposite_number _ _ source.symm

theorem pairs_chain (left right : Nat → Word) (n : Nat) :
    chainPairs (fun step => (List.range p.form.depth).map fun k => (left (p.form.depth * step + k), right (p.form.depth * step + k))) n =
      (List.range (p.form.depth * n)).map fun k => (left k, right k) := by
  induction n with
  | zero => simp [chainPairs]
  | succ n step =>
    unfold chainPairs at step ⊢
    rw [List.range_succ, List.flatMap_append, step, Nat.mul_succ, List.range_add, List.map_append, List.flatMap_singleton, List.map_map]
    rfl

theorem chain_steps (left right : Nat → Word) (start : Word) (n : Nat) :
    deepDot ((device p.target).matrix p.form.format) p.form.depth n left right start =
      chain (fun step => (device p.target).matrix p.form.format
        ((List.range p.form.depth).map fun k => (left (p.form.depth * step + k), right (p.form.depth * step + k)))) start n := by
  induction n with
  | zero => rfl
  | succ n step =>
    unfold deepDot at step ⊢
    rw [List.range_succ, List.foldl_append, step]
    rfl

end GroupProduct

open GroupProduct in
theorem group_value_expected : GroupValueExpected := by
  intro p a b start from' realA realB aligned begins first second size error range
  have types : p.a.isInteger = p.b.isInteger := realA.trans realB.symm
  obtain ⟨left, right, -, notFlush, notInteger⟩ := p.real_format realA
  let codeA (k : Nat) : Word := if k < p.depth then a k else 0
  let codeB (k : Nat) : Word := if k < p.depth then b k else 0
  have knownA : ∀ k, (codeA k).toNat < 2 ^ (8 * p.a.bytes) ∧ (codeNumber? p.a.format (codeA k).toNat).isSome := fun k => by
    simp only [codeA]
    split_ifs with inside
    · exact first k inside
    · exact ⟨Nat.two_pow_pos _, by rw [zero_number]; rfl⟩
  have knownB : ∀ k, (codeB k).toNat < 2 ^ (8 * p.b.bytes) ∧ (codeNumber? p.b.format (codeB k).toNat).isSome := fun k => by
    simp only [codeB]
    split_ifs with inside
    · exact second k inside
    · exact ⟨Nat.two_pow_pos _, by rw [zero_number]; rfl⟩
  have numberA := fun k => p.converted_number realA types p.a (.inl rfl) realA p.negateA (codeA k) (knownA k).1 (knownA k).2
  have numberB := fun k => p.converted_number realA types p.b (.inr rfl) realB p.negateB (codeB k) (knownB k).1 (knownB k).2
  have sameRight : Factors.right p.target p.form.format = Factors.left p.target p.form.format := right.trans left.symm
  have pairs := p.pairs_chain (fun k => p.convert p.a p.negateA (codeA k)) (fun k => p.convert p.b p.negateB (codeB k)) p.steps
  have count : ((List.range (p.form.depth * p.steps)).map fun k =>
      (p.convert p.a p.negateA (codeA k), p.convert p.b p.negateB (codeB k))).length = p.form.depth * p.steps := by simp
  have result := format_chain_expected p.target aligned p.form notFlush notInteger
    (fun step => (List.range p.form.depth).map fun k =>
      (p.convert p.a p.negateA (codeA (p.form.depth * step + k)), p.convert p.b p.negateB (codeB (p.form.depth * step + k)))) start from' p.steps
  simp only [pairs, count] at result
  obtain ⟨value, known, close⟩ := result (fun _ _ => by simp) begins (fun pair member => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp member
    rw [sameRight]
    exact ⟨by rw [numberA k]; rfl, by rw [numberB k]; rfl⟩) range
  have sum : p.sum start a b = chain (fun step => (device p.target).matrix p.form.format ((List.range p.form.depth).map fun k =>
      (p.convert p.a p.negateA (codeA (p.form.depth * step + k)), p.convert p.b p.negateB (codeB (p.form.depth * step + k))))) start p.steps := by
    rw [← p.chain_steps (fun k => p.convert p.a p.negateA (codeA k)) (fun k => p.convert p.b p.negateB (codeB k))]
    unfold GroupProduct.sum
    rw [realA]
    rfl
  refine ⟨value, by rw [sum]; exact known, ?_⟩
  have exactly : from' + Factors.exactSum p.target p.form.format ((List.range (p.form.depth * p.steps)).map fun k =>
      (p.convert p.a p.negateA (codeA k), p.convert p.b p.negateB (codeB k))) = p.exact from' a b := by
    unfold GroupProduct.exact Factors.exactSum
    rw [List.map_map]
    have product : (Factors.product p.target p.form.format ∘ fun k =>
        (p.convert p.a p.negateA (codeA k), p.convert p.b p.negateB (codeB k))) =
        fun k => p.a.number p.negateA (codeA k) * p.b.number p.negateB (codeB k) := by
      funext k
      simp only [Function.comp_apply, Factors.product, sameRight, codeNumber, numberA, numberB, Option.getD_some]
    rw [product]
    obtain ⟨rest, covers⟩ := Nat.exists_eq_add_of_le p.steps_cover
    rw [covers, List.range_add, List.map_append, List.sum_append, List.map_map]
    have behind : ((List.range rest).map ((fun k => p.a.number p.negateA (codeA k) * p.b.number p.negateB (codeB k)) ∘ (p.depth + ·))).sum = 0 := by
      refine List.sum_eq_zero fun value member => ?_
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp member
      have zero : p.a.number p.negateA 0 = 0 := by
        unfold FactorType.number codeNumber
        rw [zero_number]
        simp
      simp only [Function.comp_apply, codeA, show ¬p.depth + k < p.depth by omega, ite_false, zero, zero_mul]
    rw [behind, add_zero]
    refine congrArg (from' + List.sum ·) (List.map_congr_left fun k member => ?_)
    have inside := List.mem_range.mp member
    simp only [codeA, codeB, inside, ite_true]
  rw [← exactly]
  exact close

end AMDGPU.Lowering.Rows
