import AMDGPU.Reconstruct.Numerics.Division
import AMDGPU.Symbolic.Softmax.Wide

/-!
A whole block-wise softmax: the induction over its blocks, the division by the sum of the weights and the
logarithm of that sum. `Loop.ok` compares the nodes with the graph.
-/

noncomputable section

namespace AMDGPU.Symbolic.Softmax

open Finset Tiles Reconstruct.Numerics

/-! ### Terms of the end of the kernel -/

section

variable (target : AMDGPU.Target) (mass : Id)

def oneTerm : Term := .app0 (.const 0x3f800000)
def scaledMass : Term := .app3 (.lanes (.divScale target)) (.ref mass) (.ref mass) oneTerm
def scaledOne : Term := .app3 (.lanes (.divScale target)) oneTerm (.ref mass) oneTerm
def lessMass : Term := .app1 (.lanes (.neg target)) (scaledMass target mass)
def fusedTerm (a b c : Term) : Term := .app3 (.lanes (.ffma target)) a b c
def firstReciprocal : Term := .app1 (.lanes (.approx target .rcp)) (scaledMass target mass)
def reciprocalTerm : Term := fusedTerm target (fusedTerm target (lessMass target mass) (firstReciprocal target mass)
  oneTerm) (firstReciprocal target mass) (firstReciprocal target mass)
def quotientTerm : Term := .app2 (.lanes (.fmul target)) (scaledOne target mass) (reciprocalTerm target mass)
def refinedTerm : Term := fusedTerm target (fusedTerm target (lessMass target mass) (quotientTerm target mass)
  (scaledOne target mass)) (reciprocalTerm target mass) (quotientTerm target mass)

/-- `1 / mass` as compiled, or 1 for a row without keys. -/
def factorTerm (mask : Id) : Term := .app3 (.lanes .select) (.ref mask) oneTerm (.app3 (.lanes (.divFixup target))
  (.app4 (.lanes (.divFmas target)) (.app3 (.lanes (.divScaled target)) oneTerm (.ref mass) oneTerm)
    (fusedTerm target (lessMass target mass) (refinedTerm target mass) (scaledOne target mass))
    (reciprocalTerm target mass) (refinedTerm target mass)) (.ref mass) oneTerm)

/-- The sum of the weights is below the normal range. -/
def smallMass : Term := .app2 (.lanes (.vcmp .gtF32)) (.app0 (.const 0x00800000)) (.ref mass)

/-- `ln 2 * (log₂ e * m + log₂ mass)`, or `-∞` for a row without keys. `left` and `right` are `log₂ e` and `m`, in
either order. -/
def logTerm (mask : Id) (left right : Term) : Term := .app3 (.lanes .select) (.ref mask) negInfTerm
  (.app2 (.lanes (.fmul target)) (.app0 (.const 0x3f317218)) (.app3 (.lanes (.ffma target)) left right
    (.app2 (.lanes (.fadd target))
      (.app1 (.lanes (.approx target .log)) (.app2 (.lanes (.fop2 target .ldexp)) (.ref mass)
        (.app3 (.lanes .select) (smallMass mass) (.app0 (.const 32)) (.app0 (.const 0)))))
      (.app1 (.lanes (.neg target)) (.app3 (.lanes .select) (smallMass mass) (.app0 (.const 0x42000000))
        (.app0 (.const 0)))))))

def logTerms (mask top : Id) : List Term :=
  [logTerm target mass mask (.app0 (.const 0x3fb8aa3b)) (.ref top),
    logTerm target mass mask (.ref top) (.app0 (.const 0x3fb8aa3b))]

end

/-- Column `g` of a group before it is rounded to bf16. The order of the operands differs between code objects. -/
def shareTerm (target : AMDGPU.Target) (swapped : Bool) (factor : Id) (sums : List Id) (g : ℕ) : Term :=
  if swapped then .app2 (.lanes (.fmul target)) (.ref (nth sums g)) (.ref factor)
  else .app2 (.lanes (.fmul target)) (.ref factor) (.ref (nth sums g))

/-- Two neighbouring columns of the output in one register. -/
def pairTerm (target : AMDGPU.Target) (swapped : Bool) (factor : Id) (sums : List Id) (g : ℕ) : Term :=
  .app2 (.lanes (.vop2 (.cvtPkBf16 target)))
    (shareTerm target swapped factor sums g) (shareTerm target swapped factor sums (g + 1))

/-- Words 0 and 1 of store `k` come from the lower lane of a row, words 2 and 3 from the upper one. -/
def outputTerm (target : AMDGPU.Target) (swapped : Bool) (factor : Id) (sums : List Id) (k j : ℕ) : Term :=
  let own := pairTerm target swapped factor sums (8 * k + 2 * (j % 2))
  let other := pairTerm target swapped factor sums (8 * k + (4 + 2 * (j % 2)))
  if j < 2 then .app3 (.lanes .select) (.app2 (.lanes .slt) (.app0 .lane) (.app0 (.const 32))) own
    (.app1 .swapHalves other)
  else .app3 (.lanes .select) (.app2 (.lanes .slt) (.app0 .lane) (.app0 (.const 32))) (.app1 .swapHalves own) other

/-- The nodes of a whole softmax that do not depend on the instruction shapes. -/
structure BlockLoop where
  blocks : List Block
  last : Block
  /-- The first key of the first block. No row sees a key before it. -/
  origin : ℕ := 0
  factor : Id
  /-- The logarithm of the sum of the weights, before the lanes are rearranged. -/
  logSum : Id
  /-- The test for a row without keys that the factor and the logarithm use. -/
  mask : Id := last.mask

/-- The nodes of a whole softmax on gfx950. -/
structure Loop extends BlockLoop where
  shared : Shared
  /-- Whether the kernel multiplies a sum by the factor or the factor by a sum. -/
  swapped : Bool := false
  /-- Word `j` of store `k` of the output, at `4 * k + j`. -/
  outputs : List Id

/-- Each block starts from the nodes that the one before leaves. -/
def linked : Id → Id → List Id → List Block → Bool
  | _, _, _, [] => true
  | top, mass, sums, block :: rest =>
    block.before.beq top && (block.massBefore.beq mass && (decide (block.sumsBefore = sums) &&
      linked block.top block.mass block.sums rest))

/-- What the first block starts from: `-∞`, a sum of 0 or 1 and accumulators of 0. -/
def startOk (G : Graph) (block : Block) : Bool :=
  G.matches negInfTerm block.before &&
    ((G.matches oneTerm block.massBefore || G.matches (.app0 (.const 0)) block.massBefore) &&
      (List.range 64).all fun k => G.matches (.app0 (.const 0)) (nth block.sumsBefore k))

namespace BlockLoop

def firstBlock (loop : BlockLoop) : Block := loop.blocks.headD loop.last

def all (loop : BlockLoop) : List Block := loop.blocks ++ [loop.last]

/-- The first key behind the last block. -/
def reach (loop : BlockLoop) : ℕ := loop.origin + (loop.all.map Block.size).sum

/-- The sequence of blocks, the factor and the logarithm. No instruction shape occurs. -/
def valuesOk (loop : BlockLoop) (target : AMDGPU.Target) (G : Graph) : Bool :=
  startOk G loop.firstBlock &&
    (linked loop.firstBlock.before loop.firstBlock.massBefore loop.firstBlock.sumsBefore loop.all &&
      (G.matches (factorTerm target loop.last.mass loop.mask) loop.factor &&
        (isOne G (logTerms target loop.last.mass loop.mask loop.last.top) loop.logSum &&
          isOne G (maskTerms loop.last.top) loop.mask)))

end BlockLoop

namespace Loop

def ok (loop : Loop) (target : AMDGPU.Target) (G : Graph) : Bool :=
  loop.valuesOk target G && (loop.shared.ok G &&
    ((loop.all.all fun block => block.ok target G loop.shared) &&
      (List.range 8).all fun k => (List.range 4).all fun j =>
        G.matches (outputTerm target loop.swapped loop.factor loop.last.sums k j) (nth loop.outputs (4 * k + j))))

def outputsOk (loop : Loop) (target : AMDGPU.Target) (G : Graph) : Bool :=
  (List.range 8).all fun k => (List.range 4).all fun j =>
    G.matches (outputTerm target loop.swapped loop.factor loop.last.sums k j) (nth loop.outputs (4 * k + j))

theorem ok_of_parts {loop : Loop} {target : AMDGPU.Target} {G : Graph} (values : loop.valuesOk target G = true)
    (shared : loop.shared.ok G = true) (blocks : (loop.all.all fun block => block.ok target G loop.shared) = true)
    (outputs : loop.outputsOk target G = true) : loop.ok target G = true := by
  unfold ok
  unfold outputsOk at outputs
  simp only [values, shared, blocks, outputs, Bool.and_self]

end Loop

/-! ### The induction -/

variable {target : AMDGPU.Target} {G : Graph} {env : Env} {S : ℕ → ℝ} {V : Rows} {sees : ℕ → Bool} {line : ℕ}

/-- The number of keys of all blocks of a list, seen or not. -/
def sizeOf (blocks : List Block) : ℕ := (blocks.map Block.size).sum

theorem sizeOf_append (prior rest : List Block) : sizeOf (prior ++ rest) = sizeOf prior + sizeOf rest := by simp [sizeOf]

/-- The state before each block, for a kernel that processes `prior ++ block :: rest`. -/
theorem linked_state (accurate : Approximate (device target)) : ∀ (prior : List Block) (count n : ℕ)
    (top massId : Id) (sums : List Id) (block : Block) (rest : List Block),
    linked top massId sums (prior ++ block :: rest) = true →
    count + prior.length < 32 → (seenKeys sees (n + sizeOf prior)).card ≤ 2048 →
    (∀ (before after : List Block) (block' : Block), prior ++ block :: rest = before ++ block' :: after →
      BlockRow target block' G env S V sees (n + sizeOf before) line) →
    (∃ m, State G env S V line count (seenKeys sees n) top massId sums m) →
    ∃ m, State G env S V line (count + prior.length) (seenKeys sees (n + sizeOf prior)) block.before block.massBefore
      block.sumsBefore m
  | [], count, n, top, massId, sums, block, rest, link, few, small, rows, state => by
    simp only [List.nil_append, linked, Bool.and_eq_true] at link
    cases Nat.eq_of_beq_eq_true link.1
    cases Nat.eq_of_beq_eq_true link.2.1
    cases of_decide_eq_true link.2.2.1
    simpa [sizeOf] using state
  | first :: prior, count, n, top, massId, sums, block, rest, link, few, small, rows, ⟨m, state⟩ => by
    simp only [List.cons_append, linked, Bool.and_eq_true] at link
    cases Nat.eq_of_beq_eq_true link.1
    cases Nat.eq_of_beq_eq_true link.2.1
    cases of_decide_eq_true link.2.2.1
    have size (blocks : List Block) : n + sizeOf (first :: blocks) = n + first.size + sizeOf blocks := by
      simp [sizeOf, Nat.add_assoc]
    have row := rows [] (prior ++ block :: rest) first rfl
    rw [size] at small ⊢
    simp only [List.length_cons] at few ⊢
    have less : (seenKeys sees n).card ≤ 2048 := (Finset.card_le_card (seenKeys_mono (by omega))).trans small
    obtain ⟨m', next⟩ := row.step accurate (blocks := count) (by omega) less state
    obtain ⟨m'', final⟩ := linked_state accurate prior (count + 1) (n + first.size) first.top
      first.mass first.sums block rest link.2.2.2 (by omega) small
      (fun before after block' equal => size before ▸ rows (first :: before) after block' (by
        rw [List.cons_append, equal, List.cons_append]))
      ⟨_, next⟩
    exact ⟨m'', by rwa [show count + 1 + prior.length = count + (prior.length + 1) by omega] at final⟩

/-- What holds before the first block. -/
theorem start_state (wf : G.Wf) {block : Block} (ok : startOk G block = true) (S : ℕ → ℝ) {origin : ℕ}
    (unseen : ∀ key < origin, sees key = false) :
    State G env S V line 0 (seenKeys sees origin) block.before block.massBefore block.sumsBefore ⊥ := by
  unfold startOk at ok
  simp only [Bool.and_eq_true] at ok
  refine ⟨(fun key inside => by
    obtain ⟨small, seen⟩ := mem_seenKeys.mp inside
    rw [unseen key small] at seen
    cases seen), fun lane _ => ?_, fun lane _ => ?_, fun lane _ k hk g hg => ?_⟩
  · rw [Graph.matches_sound wf env _ _ ok.1]
    exact BlockRow.negInf_level env lane
  · rcases Bool.or_eq_true_iff.mp ok.2.1 with one | zero
    · refine ⟨1, ?_, by simp [MassNear]⟩
      rw [Graph.matches_sound wf env _ _ one]
      simp [oneTerm, Term.eval, Op.eval, F32.number?, F32.decode, F32.signed]
    · refine ⟨0, ?_, by simp [MassNear]⟩
      rw [Graph.matches_sound wf env _ _ zero]
      simp [Term.eval, Op.eval, F32.number?, F32.decode, F32.signed]
  · refine ⟨0, ?_, by simp [ColumnNear]⟩
    rw [Graph.matches_sound wf env _ _ (List.all_eq_true.mp ok.2.2 (16 * k + g) (List.mem_range.mpr (by omega)))]
    simp [Term.eval, Op.eval, F32.number?, F32.decode, F32.signed]

/-! ### The division -/

theorem one_number : F32.number? (0x3f800000 : Word) = some 1 := by
  simp [F32.number?, F32.decode, F32.signed]

theorem zero_number : F32.number? (0 : Word) = some 0 := by simp [F32.number?, F32.decode, F32.signed]

theorem flag_bit (b : Bool) : (flag b != 0) = b := by cases b <;> rfl

theorem factor_eq (wf : G.Wf) {mass mask factor : Id} (ok : G.matches (factorTerm target mass mask) factor = true)
    (lane : Fin 64) (open_ : G.value env mask lane = 0) :
    G.value env factor lane = divisionSequence target 0x3f800000 (G.value env mass lane) := by
  rw [Graph.matches_sound wf env _ _ ok]
  simp only [factorTerm, refinedTerm, quotientTerm, reciprocalTerm, firstReciprocal, fusedTerm, lessMass, scaledOne,
    scaledMass, oneTerm, Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil, open_, flag_bit]
  rfl

/-- Every rounding between the two sums and the stored number. -/
theorem quotient_near {P S M p l c r b e e' : ℝ} (PS : |P| ≤ S) (SM : S ≤ 6 * M) (M1 : 99 / 100 ≤ M)
    (e0 : 0 ≤ e) (e1 : e ≤ 19 / 1000) (e0' : 0 ≤ e') (e1' : e' ≤ 12 / 1000)
    (hp : |p - P| ≤ e * S + 1 / 10 ^ 9) (hl : |l - M| ≤ e' * M) (hc : |c - 1 / l| ≤ 1 / 10 ^ 6 * |1 / l|)
    (hr : |r - c * p| ≤ 1 / 10 ^ 6 * |c * p| + 1 / 10 ^ 20) (hb : |b - r| ≤ 1 / 256 * |r| + 1 / 10 ^ 20) :
    |b - P / M| ≤ 5 / 100 * (S / M) + 1 / 100000 := by
  have Mpos : 0 < M := by linarith
  have hl : |l - M| ≤ 12 / 1000 * M := hl.trans (mul_le_mul_of_nonneg_right e1' Mpos.le)
  have hp : |p - P| ≤ 19 / 1000 * S + 1 / 10 ^ 9 :=
    hp.trans (add_le_add (mul_le_mul_of_nonneg_right e1 ((abs_nonneg _).trans PS)) le_rfl)
  have lBounds := abs_le.mp hl
  have lpos : 0 < l := by linarith
  have inv : |1 / l| = 1 / l := abs_of_pos (by positivity)
  rw [inv] at hc
  -- `c * M` is almost 1
  have ratio : |c * M - 1| ≤ 125 / 10000 := by
    have first : |c * M - M / l| ≤ 1 / 10 ^ 6 * (M / l) := by
      rw [show c * M - M / l = (c - 1 / l) * M by ring, abs_mul, abs_of_pos Mpos]
      refine (mul_le_mul_of_nonneg_right hc Mpos.le).trans (le_of_eq (by ring))
    have upper : M / l ≤ 10122 / 10000 := by rw [div_le_iff₀ lpos]; linarith
    have lower : 9880 / 10000 ≤ M / l := by rw [le_div_iff₀ lpos]; linarith
    rw [abs_le] at *
    constructor <;> linarith [first.1, first.2]
  have s0 : |P / M| ≤ S / M := by
    rw [abs_div, abs_of_pos Mpos]
    exact div_le_div_of_nonneg_right PS Mpos.le
  have d0 : |p / M - P / M| ≤ 19 / 1000 * (S / M) + 2 / 10 ^ 9 := by
    rw [← sub_div, abs_div, abs_of_pos Mpos, div_le_iff₀ Mpos]
    have : (19 / 1000 * (S / M) + 2 / 10 ^ 9) * M = 19 / 1000 * S + 2 / 10 ^ 9 * M := by field_simp
    rw [this]
    linarith
  have cp : c * p = (c * M) * (p / M) := by field_simp
  set x := P / M
  set y := p / M
  set s := S / M
  set q := c * M
  have snn : 0 ≤ s := (abs_nonneg _).trans s0
  have ySize : |y| ≤ 1019 / 1000 * s + 2 / 10 ^ 9 := by
    have := abs_sub_abs_le_abs_sub y x
    linarith
  have move : |q * y - y| ≤ 125 / 10000 * |y| := by
    rw [show q * y - y = (q - 1) * y by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right ratio (abs_nonneg _)
  rw [cp] at hr
  have cpSize : |q * y| ≤ 10125 / 10000 * |y| := by
    have := abs_sub_abs_le_abs_sub (q * y) y
    linarith
  have rSize : |r| ≤ 1001 / 1000 * |q * y| + 1 / 10 ^ 20 := by
    have := abs_sub_abs_le_abs_sub r (q * y)
    have := abs_nonneg (q * y)
    linarith
  have a1 := abs_sub_le b r x
  have a2 := abs_sub_le r (q * y) x
  have a3 := abs_sub_le (q * y) y x
  norm_num at *
  linarith

/-! ### The logarithm -/

/-- A scaling by `2 ^ 0` is a multiplication by 1. -/
theorem ldexp_zero {a : Word} {x : ℚ} (number : F32.number? a = some x) (size : |x| ≤ 10000) :
    ∃ r : ℚ, F32.number? (F32.ldexp target a 0) = some r ∧ |r - x| ≤ unit32 * |x| + eta32 := by
  obtain ⟨r, value, close⟩ := (operation_error_expected target a 0x3f800000 0 x 1 0 number one_number zero_number).2.1
    (noOverflow_of_real (by rw [mul_one]; exact size.trans (by norm_num)))
  rw [mul_one] at close
  refine ⟨r, (number_congr ?_).trans value, close⟩
  obtain ⟨s, q, decoded, -⟩ := decode_of_number number
  have one : F32.decode (0x3f800000 : Word) = .finite false 1 := by simp [F32.decode]
  rw [F32.ldexp_expected, F32.mul_expected, decoded, one]
  simp [F32.mulExpected, F32.signed]

theorem ln2_number : F32.number? (0x3f317218 : Word) = some (11629080 / 2 ^ 24) := by
  simp [F32.number?, F32.decode, F32.signed]
  norm_num

/-- Every rounding between the sum of the weights and its logarithm. -/
theorem logarithm_near {M l g h r s m : ℝ} (M1 : 99 / 100 ≤ M) (M2 : M ≤ 2100) (size : |m| ≤ 410)
    (hl : |l - M| ≤ 121 / 10000 * M) (hg : |g - Real.logb 2 l| ≤ 1 / 10 ^ 6 * |Real.logb 2 l| + 1 / 10 ^ 10)
    (hh : |h - g| ≤ 1 / 10 ^ 6 * |g| + 1 / 10 ^ 10)
    (hr : |r - (12102203 / 2 ^ 23 * m + h)| ≤ 1 / 10 ^ 7 * |12102203 / 2 ^ 23 * m + h| + 1 / 10 ^ 10)
    (hs : |s - 11629080 / 2 ^ 24 * r| ≤ 1 / 10 ^ 7 * |11629080 / 2 ^ 24 * r| + 1 / 10 ^ 10) :
    |s - (m + Real.log M)| ≤ 2 / 100 ∧ |g| ≤ 14 ∧ |h| ≤ 15 ∧ |12102203 / 2 ^ 23 * m + h| ≤ 700 ∧
      |11629080 / 2 ^ 24 * r| ≤ 700 := by
  have two1 := Real.log_two_gt_d9
  have two2 := Real.log_two_lt_d9
  have Mpos : 0 < M := by linarith
  have lBounds := abs_le.mp hl
  have lpos : 0 < l := by linarith
  -- the logarithm of `l`
  have upper : Real.log l - Real.log M ≤ 125 / 10000 := by
    rw [← Real.log_div lpos.ne' Mpos.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have : l / M ≤ 10121 / 10000 := by rw [div_le_iff₀ Mpos]; linarith
    linarith
  have lower : Real.log M - Real.log l ≤ 125 / 10000 := by
    rw [← Real.log_div Mpos.ne' lpos.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have : M / l ≤ 10125 / 10000 := by rw [div_le_iff₀ lpos]; linarith
    linarith
  have least : -(3 / 100) ≤ Real.log l := by
    have := Real.one_sub_inv_le_log_of_pos lpos
    have : l⁻¹ ≤ 103 / 100 := by rw [inv_le_comm₀ lpos (by norm_num)]; linarith
    linarith
  have most : Real.log l ≤ 12 * Real.log 2 := by
    have : Real.log l ≤ Real.log (2 ^ (12 : ℕ)) := Real.log_le_log lpos (by linarith)
    rwa [Real.log_pow] at this
  have product : Real.log 2 * Real.logb 2 l = Real.log l := by
    rw [Real.logb]
    field_simp
  set L := Real.logb 2 l
  have LSize : |L| ≤ 12 := by
    rw [abs_le]
    constructor
    · by_contra less
      push Not at less
      have := mul_lt_mul_of_pos_left less (show 0 < Real.log 2 by linarith)
      linarith
    · by_contra more
      push Not at more
      have := mul_lt_mul_of_pos_left more (show 0 < Real.log 2 by linarith)
      linarith
  have gSize : |g| ≤ 13 := by
    have := abs_sub_abs_le_abs_sub g L
    norm_num at *
    linarith
  have hSize : |h| ≤ 14 := by
    have := abs_sub_abs_le_abs_sub h g
    norm_num at *
    linarith
  have zSize : |12102203 / 2 ^ 23 * m + h| ≤ 620 := by
    have := abs_add_le (12102203 / 2 ^ 23 * m) h
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 12102203 / 2 ^ 23 by norm_num)] at this
    norm_num at *
    linarith
  have rSize : |r| ≤ 621 := by
    have := abs_sub_abs_le_abs_sub r (12102203 / 2 ^ 23 * m + h)
    norm_num at *
    linarith
  have wSize : |11629080 / 2 ^ 24 * r| ≤ 500 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 11629080 / 2 ^ 24 by norm_num)]
    norm_num
    linarith
  refine ⟨?_, by linarith, by linarith, by linarith, by linarith⟩
  have e1 : |s - 11629080 / 2 ^ 24 * r| ≤ 1 / 1000 := by norm_num at *; linarith
  have e2 : |r - (12102203 / 2 ^ 23 * m + h)| ≤ 1 / 1000 := by norm_num at *; linarith
  have e3 : |h - L| ≤ 1 / 1000 := by
    have := abs_sub_le h g L
    norm_num at *
    linarith
  have e4 : |(11629080 / 2 ^ 24 - Real.log 2) * L| ≤ 12 / 10000 := by
    rw [abs_mul]
    have : |11629080 / 2 ^ 24 - Real.log 2| ≤ 1 / 10000 := by
      rw [abs_le]
      constructor <;> norm_num at * <;> linarith
    have := mul_le_mul this LSize (abs_nonneg _) (by norm_num)
    linarith
  have key : s - (m + Real.log M) = (s - 11629080 / 2 ^ 24 * r) + 11629080 / 2 ^ 24 * (r - (12102203 / 2 ^ 23 * m + h)) +
      (11629080 / 2 ^ 24 * (12102203 / 2 ^ 23) - 1) * m + 11629080 / 2 ^ 24 * (h - L) +
        (11629080 / 2 ^ 24 - Real.log 2) * L + (Real.log l - Real.log M) := by
    rw [← product]
    ring
  rw [key]
  rw [abs_le] at *
  norm_num at *
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, size.1, size.2]

end AMDGPU.Symbolic.Softmax
