import AMDGPU.AITER.AttnFwdShared.Contract

/-!
What a build has to leave in memory, written out: softmax attention over the keys that a query sees and its
log-sum-exp. `exits_of` turns numbers in the output cells into the contract's postcondition.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwdShared

open Lowering AMDGPU.AITER.AttnFwd Spec Spec.Numerics AMDGPU.Shared AMDGPU.Shared.Flash2

variable {share : Sharing} {queries keys B : ℕ} {divide : Bool} {L : Dispatch}

/-- The fp32 constant that scales the dot products. -/
def scoreScale : ℝ := 11863283 / 134217728

def rowScore (input : Input share queries keys B) (b : Fin B) (i : Fin queries) (h : Fin 2) (j : Fin keys) : ℝ :=
  scoreScale * ∑ d, input.q b i (share.query h) d * input.k b j (share.key h) d

/-- The dense builds let every query see every key. -/
def allKeys (keys : ℕ) (_row key : ℕ) : Bool := key.blt keys

/-- The keys that a query sees under a causal mask: those up to its own row plus the number of keys less the number of
queries. -/
def causalKeys (queries keys row key : ℕ) : Bool := key.blt keys && (key + queries).ble (row + keys)

variable (sees : ℕ → ℕ → Bool)

/-- `e ^ score` for a key that the query sees, and 0 for another one. -/
def rowMass (input : Input share queries keys B) (b : Fin B) (i : Fin queries) (h : Fin 2) (j : Fin keys) : ℝ :=
  if sees i j = true then Real.exp (rowScore input b i h j) else 0

def rowSum (input : Input share queries keys B) (b : Fin B) (i : Fin queries) (h : Fin 2) : ℝ :=
  ∑ j, rowMass sees input b i h j

def rowOutput (input : Input share queries keys B) (b : Fin B) (i : Fin queries) (h : Fin 2) (d : Fin 128) : ℝ :=
  ∑ j, rowMass sees input b i h j / rowSum sees input b i h * input.v b j (share.key h) d

def rowMagnitude (input : Input share queries keys B) (b : Fin B) (i : Fin queries) (h : Fin 2) (d : Fin 128) : ℝ :=
  ∑ j, rowMass sees input b i h j / rowSum sees input b i h * |input.v b j (share.key h) d|

variable {sees}

theorem allKeys_sees (row : ℕ) (key : Fin keys) : allKeys keys row key = true := Nat.ble_eq.mpr key.isLt

section

variable {before : Memory} {input : Input share queries keys B} (launch : Launched L before queries keys B input)

include launch

theorem sees_all (b : Fin B) (i : Fin queries) (j : Fin keys) : Sees (input.problem b) i j := by
  constructor
  · intro wide
    exact absurd (launch.left ▸ wide : (0 : ℤ) ≤ -1) (by decide)
  · intro wide
    exact absurd (launch.right ▸ wide : (0 : ℤ) ≤ -1) (by decide)

theorem score_eq (b : Fin B) (i : Fin queries) (j : Fin keys) (h : Fin 2) :
    score (input.problem b) (share.query h) i j = rowScore input b i h j := by
  have cap : (input.problem b).softcap = 0 := launch.softcap
  have scale : (input.problem b).scale_softmax = scoreScale := launch.scale
  have slopes : (input.problem b).alibi_slopes = none := by
    have none : input.alibi_slopes = none := Option.not_isSome_iff_eq_none.mp (by simp [launch.alibi])
    simp [CUDA.flash_attention_2.src.csrc.flash_attn.src.flash.BatchAttn.problem, none]
  rw [score, softcapped, ite_eq_left cap, alibiBias, slopes, sub_zero, scale, Flash2.dotProduct, rowScore]
  rfl

theorem mass_eq (b : Fin B) (i : Fin queries) (j : Fin keys) (h : Fin 2) :
    visibleMass (Sees (input.problem b) i) (score (input.problem b) (share.query h) i) j =
      rowMass (allKeys keys) input b i h j := by
  rw [visibleMass, ite_eq_left (sees_all launch b i j), score_eq launch, rowMass, ite_eq_left (allKeys_sees _ _)]

theorem weight_eq (b : Fin B) (i : Fin queries) (j : Fin keys) (h : Fin 2) :
    attentionWeight (Sees (input.problem b) i) (score (input.problem b) (share.query h) i) j =
      rowMass (allKeys keys) input b i h j / rowSum (allKeys keys) input b i h := by
  rw [attentionWeight, mass_eq launch]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => mass_eq launch b i k h)

theorem output_eq (b : Fin B) (i : Fin queries) (h : Fin 2) (d : Fin 128) :
    ((spec (𝕜 := ℝ) B share.keyHeads share.group 128 queries keys).f_math () input).o b i (share.query h) d = rowOutput (allKeys keys) input b i h d := by
  rw [(result_expected B share.keyHeads share.group 128 queries keys input b i (share.query h)).1 d, rowOutput]
  exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (weight_eq launch b i j h)

theorem logSum_eq (someKeys : 0 < keys) (b : Fin B) (i : Fin queries) (h : Fin 2) :
    ((spec (𝕜 := ℝ) B share.keyHeads share.group 128 queries keys).f_math () input).softmax_lse b (share.query h) i =
      ((Real.log (rowSum (allKeys keys) input b i h) : ℝ) : WithBot ℝ) := by
  rw [(result_expected B share.keyHeads share.group 128 queries keys input b i (share.query h)).2, attentionLogSum,
    ite_eq_left ⟨⟨0, someKeys⟩, sees_all launch b i _⟩]
  exact congrArg (fun x : ℝ => ((Real.log x : ℝ) : WithBot ℝ))
    (Finset.sum_congr rfl fun k _ => mass_eq launch b i k h)

theorem magnitude_eq (b : Fin B) (i : Fin queries) (h : Fin 2) (d : Fin 128) :
    input.scale b i (share.query h) d = rowMagnitude (allKeys keys) input b i h d := by
  refine (outputMagnitude_eq _ _ (Sees (input.problem b) i) (share.query h) i d
    (visible_expected _ _ _ _ _ (input.problem b) (share.query h) i)).trans ?_
  rw [outputMagnitude, rowMagnitude]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weight_eq launch]
  rfl

end

/-! ### Tolerances of real entries -/

section

variable {ι : Type} [Fintype ι] {stored exact scale : ι → Option (SrcValue ℝ)} {format : ι → Option FloatFormat}

theorem scaled_holds {tol floor : ℚ}
    (each : ∀ i, ∃ x y s : ℝ, stored i = some (.real (.ofReal x)) ∧ exact i = some (.real (.ofReal y)) ∧
      scale i = some (.real (.ofReal s)) ∧ |x - y| ≤ tol * |s| + floor) :
    ToleranceHolds (some (.scaled tol floor)) stored exact scale format := by
  constructor <;> intro i <;> obtain ⟨x, y, s, h1, h2, h3, close⟩ := each i
  · simp [h1, h2, SrcValue.toReal?, ExtReal.toReal?, ExtReal.ofReal]
  · simpa [h1, h2, h3, SrcValue.toReal?, ExtReal.toReal?, ExtReal.ofReal] using close

theorem allclose_holds {atol rtol : ℚ}
    (each : ∀ i, ∃ x y : ℝ, stored i = some (.real (.ofReal x)) ∧ exact i = some (.real (.ofReal y)) ∧
      |x - y| ≤ atol + rtol * |y|) :
    ToleranceHolds (some (.allclose atol rtol)) stored exact scale format := by
  constructor <;> intro i <;> obtain ⟨x, y, h1, h2, close⟩ := each i
  · simp [h1, h2, SrcValue.toReal?, ExtReal.toReal?, ExtReal.ofReal]
  · simpa [h1, h2, SrcValue.toReal?, ExtReal.toReal?, ExtReal.ofReal] using close

end

/-- The number of `format` in `count` bytes at an address is within `bound` of `y`. -/
def Near (format : FloatFormat) (count : ℕ) (memory : Memory) (address : ℤ) (y bound : ℝ) : Prop :=
  0 ≤ address ∧ ∃ x : ℚ, floatValue format (loadNat memory address.toNat count) = some (ExtReal.ofReal x) ∧
    |(x : ℝ) - y| ≤ bound

theorem read_near {format : FloatFormat} {width : Width} (wide : floatWidth? format = some width)
    {memory : Memory} {address : ℤ} {y bound : ℝ} (near : Near format width.bytes memory address y bound) :
    ∃ x : ℝ, deref memory (some (SrcValue.pointer (𝕜 := ℝ) address (.float format))) =
      some (.real (.ofReal x)) ∧ |x - y| ≤ bound := by
  obtain ⟨positive, x, value, close⟩ := near
  exact ⟨x, (read_float_eq wide _ _ _).mpr ⟨positive, _, value, rfl⟩, close⟩

/-- Memory holds the specified output if every element is within its bound. -/
theorem exits_of (someKeys : 0 < keys) {before after : Memory} {input : Input share queries keys B} (launch : Launched L before queries keys B input)
    (o : ∀ x : Place 2 queries B, Near .bf16 2 after (oCell L x) (rowOutput (allKeys keys) input x.1 x.2.1 x.2.2.1 x.2.2.2)
      (5 / 100 * |rowMagnitude (allKeys keys) input x.1 x.2.1 x.2.2.1 x.2.2.2| + 1 / 100000))
    (l : ∀ x : Row queries B, Near .fp32 4 after (lCell L x) (Real.log (rowSum (allKeys keys) input x.1 x.2.2 x.2.1))
      (2 / 100 + 13 / 10000000 * |Real.log (rowSum (allKeys keys) input x.1 x.2.2 x.2.1)|)) :
    ExitHolds ℝ (spec (𝕜 := ℝ) B share.keyHeads share.group 128 queries keys) (bindingOf (dense share queries keys divide)) L () input after := by
  intro view member
  rcases List.mem_cons.mp (List.mem_filter.mp member).1 with rfl | second
  · refine scaled_holds (tol := 5 / 100) (floor := 1 / 100000) ?_
    rintro ⟨b, i, h', d, ⟨⟩⟩
    obtain ⟨h, rfl⟩ : ∃ h, h' = share.query h := ⟨Fin.cast share.heads h', rfl⟩
    obtain ⟨x, stored, close⟩ := read_near floatWidth_bf16 (o (b, i, h, d))
    refine ⟨x, _, _, ?_, srcValue_real _, srcValue_real _, ?_⟩
    · exact (congrArg (deref after) (eval_place (build := dense share queries keys divide) (memory := after) (tensor := "Out") (z := "stride_oz")
        (h := "stride_oh") (m := "stride_om") (d := "stride_on") rfl rfl rfl rfl rfl _ _ _ _)).trans stored
    · have value := output_eq launch b i h d
      have size := magnitude_eq launch b i h d
      refine (Eq.le ?_).trans (close.trans (Eq.le ?_))
      · exact congrArg (fun y => |x - y|) value
      · rw [← size]
        push_cast
        rfl
  · obtain rfl := List.mem_singleton.mp second
    refine allclose_holds (atol := 2 / 100) (rtol := 13 / 10000000) ?_
    rintro ⟨b, h', i, ⟨⟩⟩
    obtain ⟨h, rfl⟩ : ∃ h, h' = share.query h := ⟨Fin.cast share.heads h', rfl⟩
    obtain ⟨x, stored, close⟩ := read_near floatWidth_fp32 (l (b, h, i))
    refine ⟨x, Real.log (rowSum (allKeys keys) input b i h), ?_, ?_, ?_⟩
    · exact (congrArg (deref after) (eval_lse (build := dense share queries keys divide) (memory := after) _ _ _)).trans stored
    · refine (srcValue_extendedReal _).trans ?_
      have value := logSum_eq launch someKeys b i h
      exact congrArg (fun y : WithBot ℝ => some (SrcValue.real (WithBot.map (fun z : ℝ => (z : WithTop ℝ)) y))) value
    · refine close.trans (Eq.le ?_)
      push_cast
      rfl

end AMDGPU.AITER.AttnFwdShared
