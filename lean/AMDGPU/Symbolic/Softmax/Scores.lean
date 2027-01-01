import AMDGPU.Symbolic.Softmax.Hidden

/-!
The scores of a block, the largest score so far and the weights. Every bound is relative to the exact score, so
it does not depend on the number of blocks.
-/

noncomputable section

namespace AMDGPU.Symbolic

open Reconstruct.Numerics

/-- What the proofs need of the rounding of the matrix products. Up to 128 products of bf16 numbers, added to a
number in steps of `depth`, err by 2 parts in a million of their magnitudes. -/
def ChainCloseBy (device : Device) (depth : ℕ) : Prop :=
  ∀ (count : ℕ) (a b : ℕ → ℕ → Half) (x y : ℕ → ℕ → ℝ) (init : Word) (first : ℚ) (size : ℝ), depth * count ≤ 128 →
    F32.number? init = some first →
    (∀ s < count, ∀ k < depth, IsCode (a s k) (x s k)) → (∀ s < count, ∀ k < depth, IsCode (b s k) (y s k)) →
    ∑ s ∈ Finset.range count, ∑ k ∈ Finset.range depth,
      (|x s k| + 2 ^ (-126 : ℤ)) * (|y s k| + 2 ^ (-126 : ℤ)) ≤ size → |(first : ℝ)| + size ≤ 2 ^ (100 : ℕ) →
    ∃ r : ℚ, F32.number? (chain (fun s => device.dot ((List.range depth).map fun k => (a s k, b s k))) init count) =
        some r ∧
      |(r : ℝ) - (first + ∑ s ∈ Finset.range count, ∑ k ∈ Finset.range depth, x s k * y s k)| ≤
        2 / 1000000 * (|(first : ℝ)| + size) + 2 ^ (-140 : ℤ)

/-- The rule for the shapes with 16 products for each element. -/
abbrev ChainClose (device : Device) : Prop := ChainCloseBy device 16

/-- The rounding rule measured on both targets is precise enough for every bf16 shape with 8 or 16 products. -/
theorem chainCloseBy_of_aligned {device : Device} (aligned : AlignedDot device) {depth : ℕ}
    (shape : depth ∈ [8, 16]) : ChainCloseBy device depth := by
  intro count a b x y init first size few start left right sizes small
  let pairs := chainPairs (fun s => (List.range depth).map fun k => (a s k, b s k)) count
  have length : pairs.length = depth * count := by
    simp [pairs, chainPairs, List.length_flatMap, mul_comm]
  have total : ((exactSum pairs : ℚ) : ℝ) =
      ∑ s ∈ Finset.range count, ∑ k ∈ Finset.range depth, x s k * y s k := by
    rw [exactSum, chain_sum]
    push_cast
    exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun k hk =>
      halfProduct_of (left s (Finset.mem_range.mp hs) k (Finset.mem_range.mp hk))
        (right s (Finset.mem_range.mp hs) k (Finset.mem_range.mp hk))
  have bounded : ((sizeSum pairs : ℚ) : ℝ) ≤ size := by
    refine le_trans ?_ sizes
    rw [sizeSum, chain_sum]
    push_cast
    exact Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun k hk =>
      productSize_le (left s (Finset.mem_range.mp hs) k (Finset.mem_range.mp hk))
        (right s (Finset.mem_range.mp hs) k (Finset.mem_range.mp hk))
  have nonneg : 0 ≤ sizeSum pairs := sizeSum_nonneg _
  have firstNonneg := abs_nonneg first
  have groups : pairs.length / Grouping.whole.size ≤ 16 := by
    rw [length]
    simp only [Grouping.size]
    omega
  have error : halvesError pairs.length |first| (sizeSum pairs) ≤
      2 / 1000000 * (|first| + sizeSum pairs) + 2 ^ (-140 : ℤ) := by
    rw [halvesError, alignedError]
    generalize pairs.length / Grouping.whole.size = n at groups
    have grown : addendGrowth ^ n ≤ 1 + 1 / 1000000 := by
      refine (pow_le_pow_right₀ addendGrowth_ge groups).trans ?_
      norm_num [addendGrowth, unit32, addendLoss]
    have product : productGrowth .whole - 1 ≤ 8 / 10000000 := by
      norm_num [productGrowth, productLoss, Grouping.places, unit32]
    have ge : 1 ≤ addendGrowth ^ n := one_le_pow₀ addendGrowth_ge
    have ge' := productGrowth_ge .whole
    have tail : (n : ℚ) * addendGrowth ^ n * eta32 ≤ 2 ^ (-140 : ℤ) := by
      have : (n : ℚ) ≤ 16 := by exact_mod_cast groups
      calc _ ≤ 16 * (1 + 1 / 1000000 : ℚ) * eta32 := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num [eta32])
            exact mul_le_mul this grown (by linarith) (by norm_num)
        _ ≤ _ := by norm_num [eta32]
    have one := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr grown) (add_nonneg firstNonneg nonneg)
    have two : (productGrowth .whole - 1) * addendGrowth ^ n * sizeSum pairs ≤
        8 / 10000000 * (1 + 1 / 1000000) * sizeSum pairs :=
      mul_le_mul_of_nonneg_right (mul_le_mul product grown (by linarith) (by norm_num)) nonneg
    refine (add_le_add (add_le_add one two) tail).trans ?_
    linarith
  have finite : FiniteHalves pairs := by
    intro pair member
    obtain ⟨s, hs, member⟩ := List.mem_flatMap.mp member
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
    obtain ⟨p, hp, -⟩ := left s (List.mem_range.mp hs) k (List.mem_range.mp hk)
    obtain ⟨q, hq, -⟩ := right s (List.mem_range.mp hs) k (List.mem_range.mp hk)
    exact ⟨by rw [hp]; rfl, by rw [hq]; rfl⟩
  have below : |first| + sizeSum pairs ≤ 2 ^ (100 : ℕ) := by
    have : ((|first| + sizeSum pairs : ℚ) : ℝ) ≤ 2 ^ (100 : ℕ) := by
      push_cast
      linarith
    exact_mod_cast this
  have positive : 0 ≤ halvesError pairs.length |first| (sizeSum pairs) := alignedError_nonneg _ _ firstNonneg nonneg
  have range : F32.NoOverflow (|first| + sizeSum pairs + halvesError pairs.length |first| (sizeSum pairs)) := by
    refine noOverflow_of_le ?_
    rw [abs_of_nonneg (add_nonneg (add_nonneg firstNonneg nonneg) positive)]
    refine (add_le_add below (error.trans (add_le_add (mul_le_mul_of_nonneg_left below (by norm_num)) le_rfl))).trans ?_
    norm_num
  obtain ⟨r, number, close⟩ := chain_expected device aligned (fun s => (List.range depth).map fun k => (a s k, b s k))
    init first count (fun _ _ => by simpa using shape) start finite range
  refine ⟨r, number, ?_⟩
  have real : |(r : ℝ) - ((first + exactSum pairs : ℚ) : ℝ)| ≤
      ((2 / 1000000 * (|first| + sizeSum pairs) + 2 ^ (-140 : ℤ) : ℚ) : ℝ) := by
    exact_mod_cast close.trans error
  push_cast at real
  rw [total] at real
  refine real.trans ?_
  linarith

theorem chainClose_of_aligned {device : Device} (aligned : AlignedDot device) : ChainClose device :=
  chainCloseBy_of_aligned aligned (by simp)

namespace Softmax

open Finset Tiles

variable {target : AMDGPU.Target} {G : Graph} {env : Env} {S : ℕ → ℝ} {Q K V : Rows} {block : Block} {first keys line : ℕ}

/-! ### Constants and halves -/

theorem scale_number : F32.number? (0x3db504f3 : Word) = some (11863283 / 134217728) := by
  simp [F32.number?, F32.decode, F32.signed]
  norm_num

/-- The two lanes that work on one row. -/
def lowerLane (lane : Fin 64) : Fin 64 := Fin.ofNat 64 (lane % 32)
def upperLane (lane : Fin 64) : Fin 64 := Fin.ofNat 64 (lane % 32 + 32)

theorem lowerLane_val (lane : Fin 64) : (lowerLane lane).val = lane % 32 := by simp [lowerLane]; omega
theorem upperLane_val (lane : Fin 64) : (upperLane lane).val = lane % 32 + 32 := by simp [upperLane]; omega

theorem low_flag : ∀ lane : Fin 64, flag ((BitVec.ofNat 32 lane.val).slt 32) = if lane.val < 32 then 1 else 0 := by
  decide +kernel

theorem lower_value (env : Env) (lane : Fin 64) (value : Id) :
    (lowerTerm value).eval env (G.value env) lane = G.value env value (lowerLane lane) := by
  simp only [lowerTerm, Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil,
    show BitVec.ofNat 32 32 = (32 : Word) from rfl]
  rw [low_flag]
  by_cases first : lane.val < 32
  · simp only [first, ite_true, lowerLane]
    rw [ite_eq_right (by decide)]
    exact congrArg _ (Fin.ext (by simp; omega))
  · simp only [first, ite_false, lowerLane, ite_true]
    exact congrArg _ (Fin.ext (by simp; omega))

theorem upper_value (env : Env) (lane : Fin 64) (value : Id) :
    (upperTerm value).eval env (G.value env) lane = G.value env value (upperLane lane) := by
  simp only [upperTerm, Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil,
    show BitVec.ofNat 32 32 = (32 : Word) from rfl]
  rw [low_flag]
  by_cases first : lane.val < 32
  · simp only [first, ite_true, upperLane]
    rw [ite_eq_right (by decide)]
    exact congrArg _ (Fin.ext (by simp; omega))
  · simp only [first, ite_false, upperLane, ite_true]
    exact congrArg _ (Fin.ext (by simp; omega))

theorem isOne_sound {terms : List Term} {id : Id} (wf : G.Wf) (env : Env) (ok : isOne G terms id = true) :
    ∃ term ∈ terms, G.value env id = term.eval env (G.value env) := by
  obtain ⟨term, member, fits⟩ := List.any_eq_true.mp ok
  exact ⟨term, member, Graph.matches_sound wf env _ _ fits⟩

/-! ### Bounds in the reals -/

theorem cast_close {r x e : ℚ} (close : |r - x| ≤ e) : |(r : ℝ) - x| ≤ e := by exact_mod_cast close

/-- One rounding of a number below `size`. -/
theorem rounded_below {r x size e : ℚ} (close : |r - x| ≤ unit32 * |x| + eta32) (below : |x| ≤ size)
    (bound : unit32 * size + eta32 ≤ e) : |r - x| ≤ e := by
  have := mul_le_mul_of_nonneg_left below (show 0 ≤ unit32 by norm_num [unit32])
  linarith

/-- One rounding of a number of moderate size. -/
theorem rounding_small {r x : ℚ} (close : |r - x| ≤ unit32 * |x| + eta32) (size : |x| ≤ 900) :
    |((r : ℚ) : ℝ) - x| ≤ 55 / 1000000 := by
  exact (cast_close (rounded_below close size (e := 55 / 1000000) (by norm_num [unit32, eta32]))).trans (by norm_num)

/-! ### Scores -/

/-- The number by which the kernel multiplies the products. -/
def scoreScale : ℝ := 11863283 / 134217728

def rawScore (Q K : Rows) (row key : ℕ) : ℝ := ∑ c ∈ range 128, K key c * Q row c
def score (Q K : Rows) (row key : ℕ) : ℝ := scoreScale * rawScore Q K row key

theorem sum_steps (f : ℕ → ℝ) (count : ℕ) :
    ∑ s ∈ range count, ∑ k ∈ range 16, f (16 * s + k) = ∑ c ∈ range (16 * count), f c := by
  induction count with
  | zero => simp
  | succ count ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]

theorem rawScore_size (sizeQ : ∀ r c, |Q r c| ≤ 6) (sizeK : ∀ r c, |K r c| ≤ 6) (row key : ℕ) :
    |rawScore Q K row key| ≤ 4608 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (36 : ℝ)) fun c _ => ?_).trans ?_)
  · rw [abs_mul]
    have := mul_le_mul (sizeK key c) (sizeQ row c) (abs_nonneg _) (by norm_num)
    linarith
  · simp
    norm_num

theorem score_size (sizeQ : ∀ r c, |Q r c| ≤ 6) (sizeK : ∀ r c, |K r c| ≤ 6) (row key : ℕ) :
    |score Q K row key| ≤ 408 := by
  have := rawScore_size sizeQ sizeK row key
  rw [score, abs_mul, abs_of_nonneg (by norm_num [scoreScale])]
  unfold scoreScale
  linarith

/-- The product with the scale, before it is rounded. -/
theorem scaled_near {row key : ℕ} {r : ℚ} (close : |(r : ℝ) - rawScore Q K row key| ≤ 1 / 100) :
    |((r * (11863283 / 134217728) : ℚ) : ℝ) - score Q K row key| ≤ 885 / 1000000 := by
  rw [show ((r * (11863283 / 134217728) : ℚ) : ℝ) - score Q K row key = scoreScale * ((r : ℝ) - rawScore Q K row key) by
    rw [score, scoreScale]; push_cast; ring, abs_mul, abs_of_nonneg (by norm_num [scoreScale])]
  unfold scoreScale
  linarith

/-- The order of three numbers does not change their maximum. -/
theorem level_max3_perm {a b c a' b' c' : Word} {x y z : WithBot ℚ} (order : [a, b, c].Perm [a', b', c'])
    (hx : Level a' x) (hy : Level b' y) (hz : Level c' z) : Level (F32.max3 target a b c) (max (max x y) z) := by
  classical
  have each : ∀ w ∈ [a, b, c], ∃ v, Level w v := fun w member => by
    have member := order.mem_iff.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    exacts [⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩]
  let level (w : Word) : WithBot ℚ := if h : ∃ v, Level w v then h.choose else ⊥
  have named {w : Word} {v : WithBot ℚ} (h : Level w v) : level w = v := by
    simp only [level]
    rw [dite_eq_left (⟨v, h⟩ : ∃ v, Level w v)]
    exact Level.unique (Exists.choose_spec (⟨v, h⟩ : ∃ v, Level w v)) h
  obtain ⟨u, hu⟩ := each a (by simp)
  obtain ⟨v, hv⟩ := each b (by simp)
  obtain ⟨w, hw⟩ := each c (by simp)
  have same := (order.map level).foldr_eq (f := max) (b := ⊥)
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, named hu, named hv, named hw, named hx,
    named hy, named hz, max_bot_right, ← max_assoc] at same
  exact same ▸ level_max3 hu hv hw

/-! ### The keys of a block -/

/-- The keys below `n` that a row sees. -/
def seenKeys (sees : ℕ → Bool) (n : ℕ) : Finset ℕ := (range n).filter (sees · = true)

/-- The keys of a block that a row sees. The block has `size` keys from `first` on. -/
def blockKeys (sees : ℕ → Bool) (first size : ℕ) : Finset ℕ := (Ico first (first + size)).filter (sees · = true)

variable {sees : ℕ → Bool} {size : ℕ}

theorem mem_seenKeys {n key : ℕ} : key ∈ seenKeys sees n ↔ key < n ∧ sees key = true := by simp [seenKeys]

theorem mem_blockKeys {key : ℕ} : key ∈ blockKeys sees first size ↔ (first ≤ key ∧ key < first + size) ∧ sees key = true := by
  simp [blockKeys]

theorem seenKeys_add : seenKeys sees (first + size) = seenKeys sees first ∪ blockKeys sees first size := by
  ext key
  simp only [mem_union, mem_seenKeys, mem_blockKeys]
  by_cases sees key = true <;> simp_all <;> omega

theorem seenKeys_apart : Disjoint (seenKeys sees first) (blockKeys sees first size) :=
  Finset.disjoint_left.mpr fun _ old new => by
    have := (mem_seenKeys.mp old).1
    have := (mem_blockKeys.mp new).1.1
    omega

theorem seenKeys_mono {n n' : ℕ} (le : n ≤ n') : seenKeys sees n ⊆ seenKeys sees n' := fun _ member =>
  mem_seenKeys.mpr ⟨(mem_seenKeys.mp member).1.trans_le le, (mem_seenKeys.mp member).2⟩

/-- The weight of a key of the block, or 0 if the row does not see it. -/
def blockWeight (S : ℕ → ℝ) (sees : ℕ → Bool) (first : ℕ) (m : ℚ) (key : ℕ) : ℝ :=
  if sees (first + key) = true then weight S m (first + key) else 0

/-- No weight of the block is much above 1. -/
def Light (S : ℕ → ℝ) (sees : ℕ → Bool) (first size : ℕ) (m : ℚ) : Prop :=
  ∀ key < size, blockWeight S sees first m key ≤ 101 / 100

theorem blockWeight_nonneg (S : ℕ → ℝ) (sees : ℕ → Bool) (first : ℕ) (m : ℚ) (key : ℕ) :
    0 ≤ blockWeight S sees first m key := by
  unfold blockWeight
  split
  · exact (weight_pos _ _ _).le
  · exact le_rfl

theorem light_of_best {m : ℚ} (best : Best S (· ∈ seenKeys sees (first + size)) m) : Light S sees first size m := by
  intro key small
  unfold blockWeight
  split
  · rename_i seen
    exact weight_le best (mem_seenKeys.mpr ⟨by omega, seen⟩)
  · norm_num

theorem sum_seen (f : ℕ → ℝ) :
    ∑ key ∈ range size, (if sees (first + key) = true then f (first + key) else 0) = ∑ key ∈ blockKeys sees first size, f key := by
  rw [blockKeys, sum_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- Each weight that the block computes is close to the weight of its key. -/
def WeightsNear (block : Block) (G : Graph) (env : Env) (S : ℕ → ℝ) (sees : ℕ → Bool) (first line : ℕ) (m : ℚ) : Prop :=
  ∀ a < 16 * block.groups, ∀ lane : Fin 64, lane.val % 32 = line →
    ∃ p : ℚ, F32.number? (G.value env (nth block.weights a) lane) = some p ∧
      |(p : ℝ) - blockWeight S sees first m (keyOf a (lane / 32))| ≤
        13 / 10000 * blockWeight S sees first m (keyOf a (lane / 32)) + 2 ^ (-126 : ℤ)

/-- One row of a wave and one block, by what the instructions of the target compute. `S` are the exact scores of
the row and `V` the values. Key `key` of the block is key `first + key` of the tensor, and `sees` says which keys the
row sees. Rows of one wave may see different keys. -/
structure BlockRow (target : AMDGPU.Target) (block : Block) (G : Graph) (env : Env) (S : ℕ → ℝ) (V : Rows)
    (sees : ℕ → Bool) (first line : ℕ) : Prop where
  wf : G.Wf
  ok : block.valuesOk target G = true
  lineSmall : line < 32
  few : ∀ key < block.size, block.keys ≤ key → sees (first + key) = false
  /-- A score without a condition belongs to keys that the row sees. -/
  full : ∀ a < 16 * block.groups, ∀ raw, block.score a = .seen raw → ∀ upper < 2, sees (first + keyOf a upper) = true
  sizeS : ∀ key, |S key| ≤ 408
  sizeV : ∀ r c, |V r c| ≤ 6
  /-- Where the kernel tests whether a key is seen, the test holds if it is. If the test holds for another key, the
  matrix product is `-∞`. -/
  gates : ∀ a < 16 * block.groups, ∀ raw condition, block.score a = .gated raw condition →
    ∀ lane : Fin 64, lane.val % 32 = line →
      G.value env condition lane = 1 ∧ (sees (first + keyOf a (lane / 32)) = true ∨ F32.decode (G.value env raw lane) = .inf true) ∨
        G.value env condition lane = 0 ∧ sees (first + keyOf a (lane / 32)) = false
  /-- Products that start at `-∞` in the lanes that do not see the key stay there. -/
  closed : ∀ a < 16 * block.groups, ∀ raw, block.score a = .started raw → ∀ lane : Fin 64, lane.val % 32 = line →
    sees (first + keyOf a (lane / 32)) = false → F32.decode (G.value env raw lane) = .inf true
  /-- The matrix product of a query and a key, before the scale. -/
  raw : ∀ a < 16 * block.groups, ∀ id, (block.score a).raw? = some id → ∀ lane : Fin 64, lane.val % 32 = line →
    sees (first + keyOf a (lane / 32)) = true → ∃ r : ℚ, F32.number? (G.value env id lane) = some r ∧
      |((r * (11863283 / 134217728) : ℚ) : ℝ) - S (first + keyOf a (lane / 32))| ≤ 885 / 1000000
  /-- Each lane of a row takes the maximum of the same three numbers, in some order. -/
  topValue : ∀ lane : Fin 64, lane.val % 32 = line → ∃ a b c, G.value env block.top lane = F32.max3 target a b c ∧
    [a, b, c].Perm [G.value env block.before lane, G.value env block.own (lowerLane lane),
      G.value env block.own (upperLane lane)]
  massValue : ∀ lane : Fin 64, lane.val % 32 = line → ∃ a b, F32.number? (G.value env block.mass lane) =
      F32.number? (F32.fma target (G.value env block.massBefore lane) (G.value env block.decay lane) (F32.add target a b)) ∧
    (a = G.value env block.ownMass (lowerLane lane) ∧ b = G.value env block.ownMass (upperLane lane) ∨
      a = G.value env block.ownMass (upperLane lane) ∧ b = G.value env block.ownMass (lowerLane lane))
  /-- The products of the block, added to the scaled accumulator. -/
  products : ∀ n < 4, ∀ g < 16, ∀ m : ℚ, Light S sees first block.size m →
    WeightsNear block G env S sees first line m → ∀ lane : Fin 64, lane.val % 32 = line → ∀ b : ℚ,
      F32.number? (G.value env (nth block.decayed (16 * n + g)) lane) = some b → |(b : ℝ)| ≤ 100000 →
      ∃ r : ℚ, F32.number? (G.value env (nth block.sums (16 * n + g)) lane) = some r ∧
        |(r : ℝ) - (b + column S (fun key => V key (32 * n + (8 * (g / 4) + 4 * (lane / 32) + g % 4))) m
            (blockKeys sees first block.size))| ≤
          54 / 10000 * columnSize S (fun key => V key (32 * n + (8 * (g / 4) + 4 * (lane / 32) + g % 4))) m
            (blockKeys sees first block.size) + 2 / 10 ^ 6 * |(b : ℝ)| + 1 / 10 ^ 20

/-- A score without a condition belongs to keys below `block.keys`. -/
theorem full_of_ok (ok : block.valuesOk target G = true) :
    ∀ a < 16 * block.groups, ∀ raw, block.score a = .seen raw → keyOf a 1 < block.keys := by
  intro a ha raw kind
  unfold Block.valuesOk at ok
  simp only [Bool.and_eq_true] at ok
  have score := List.all_eq_true.mp ok.2.2.2.1 a (List.mem_range.mpr ha)
  unfold Block.scoreOk at score
  rw [kind, Bool.and_eq_true] at score
  exact Nat.le_of_ble_eq_true score.2

theorem keyOf_lt {groups a upper : ℕ} (ha : a < 16 * groups) (hu : upper < 2) : keyOf a upper < 32 * groups := by
  unfold keyOf; omega


namespace BlockRow

variable (row : BlockRow target block G env S V sees first line)

include row

theorem parts : block.weights.length = 16 * block.groups ∧ block.keys ≤ block.size ∧
    (∀ a < 16 * block.groups, block.scoreOk target G a = true) ∧
    block.leavesOk target G = true ∧ block.weightsOk target G = true ∧ block.decayedOk target G = true := by
  have h := row.ok
  unfold Block.valuesOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨Nat.eq_of_beq_eq_true h1, Nat.le_of_ble_eq_true h2, h3, h4, h5, h6⟩

theorem groups_eq : block.groups = 2 ∨ block.groups = 4 := by
  have h := row.ok
  unfold Block.valuesOk at h
  rw [Bool.and_eq_true] at h
  exact (Bool.or_eq_true_iff.mp h.1).imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true

/-- The product with the scale, before it is rounded. -/
theorem scaled_size {key : ℕ} {x : ℚ} (near : |(x : ℝ) - S key| ≤ 885 / 1000000) : |x| ≤ 409 := by
  have size := row.sizeS key
  have := abs_sub_abs_le_abs_sub (x : ℝ) (S key)
  have real : |(x : ℝ)| ≤ 409 := by linarith
  exact_mod_cast real

theorem scaled_value {a : ℕ} (ha : a < 16 * block.groups) {raw : Id}
    (product : (block.score a).raw? = some raw) {lane : Fin 64} (here : lane.val % 32 = line)
    (seen : sees (first + keyOf a (lane / 32)) = true) {term : Term} (fits : term ∈ scaledTerms target raw) :
    ∃ t : ℚ, F32.number? (term.eval env (G.value env) lane) = some t ∧
      |(t : ℝ) - S (first + keyOf a (lane / 32))| ≤ scoreError := by
  obtain ⟨r, number, near⟩ := row.raw a ha raw product lane here seen
  have size := row.scaled_size near
  have both : ∃ t : ℚ, F32.number? (term.eval env (G.value env) lane) = some t ∧
      |t - r * (11863283 / 134217728)| ≤ unit32 * |r * (11863283 / 134217728)| + eta32 := by
    simp only [scaledTerms, List.mem_cons, List.not_mem_nil, or_false] at fits
    rcases fits with rfl | rfl
    · simp only [scaleTerm, Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil]
      exact (operation_error_expected target _ _ _ _ _ _ number scale_number scale_number).2.1
        (noOverflow_of_real (size.trans (by norm_num)))
    · simp only [scaleTerm, Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil]
      rw [mul_comm r]
      exact (operation_error_expected target _ _ _ _ _ _ scale_number number scale_number).2.1
        (noOverflow_of_real (by rw [mul_comm]; exact size.trans (by norm_num)))
  obtain ⟨t, value, rounded⟩ := both
  refine ⟨t, value, ?_⟩
  have small : |(t : ℝ) - ((r * (11863283 / 134217728) : ℚ) : ℝ)| ≤ 26 / 1000000 :=
    (cast_close (rounded_below rounded size (e := 26 / 1000000) (by norm_num [unit32, eta32]))).trans (by norm_num)
  have := abs_sub_le (t : ℝ) ((r * (11863283 / 134217728) : ℚ) : ℝ)
    (S (first + keyOf a (lane / 32)))
  unfold scoreError
  linarith

omit row in
/-- The product of `-∞` with the scale. -/
theorem scaled_hidden {raw : Id} {lane : Fin 64} (low : F32.decode (G.value env raw lane) = .inf true) {term : Term}
    (fits : term ∈ scaledTerms target raw) : Level (term.eval env (G.value env) lane) ⊥ := by
  obtain ⟨negative, magnitude, scale, number⟩ := decode_of_number scale_number
  cases negative with
  | true =>
    have : F32.decode (0x3db504f3 : Word) = .finite false (11863283 / 134217728) := by
      simp [F32.decode]; norm_num
    rw [this] at scale
    cases scale
  | false =>
    have positive : magnitude ≠ 0 := by
      rintro rfl
      simp [F32.signed] at number
      norm_num at number
    simp only [scaledTerms, List.mem_cons, List.not_mem_nil, or_false] at fits
    rcases fits with rfl | rfl <;>
      simp only [scaleTerm, Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil, Level] <;>
      rw [F32.mul_expected, low, show BitVec.ofNat 32 0x3db504f3 = (0x3db504f3 : Word) from rfl, scale] <;>
      simp [F32.mulExpected, positive]

omit row in
theorem negInf_level (env : Env) (lane : Fin 64) : Level (negInfTerm.eval env (G.value env) lane) ⊥ := decode_bottom

/-- An entry is the score of its key, or `-∞` if the row does not see the key. -/
theorem entry_value {a : ℕ} (ha : a < 16 * block.groups) {lane : Fin 64}
    (here : lane.val % 32 = line) {id : Id} (fits : isOne G ((block.score a).terms target) id = true) :
    if sees (first + keyOf a (lane / 32)) = true then
      ∃ t : ℚ, F32.number? (G.value env id lane) = some t ∧
        |(t : ℝ) - S (first + keyOf a (lane / 32))| ≤ scoreError
    else Level (G.value env id lane) ⊥ := by
  obtain ⟨term, member, value⟩ := isOne_sound row.wf env fits
  have ok := row.parts.2.2.1 a ha
  unfold Block.scoreOk at ok
  rw [Bool.and_eq_true] at ok
  have half : lane.val / 32 < 2 := by omega
  rw [value]
  cases kind : block.score a with
  | seen raw =>
    rw [kind] at ok member
    simp only [Bool.and_eq_true] at ok
    have seen := row.full a ha raw kind _ half
    rw [ite_eq_left seen]
    exact row.scaled_value ha (by rw [kind]; rfl) here seen member
  | gated raw condition =>
    rw [kind] at ok member
    simp only at ok
    obtain ⟨scaled, inner, rfl⟩ := List.mem_map.mp member
    simp only [Term.eval, Op.eval, LaneOp.eval, List.map_cons, List.map_nil]
    rcases row.gates a ha raw condition kind lane here with ⟨open_, seen⟩ | ⟨shut, unseen⟩
    · rw [open_, ite_eq_right (c := (1 : Word) = 0) (by decide)]
      split
      · rename_i seen
        exact row.scaled_value ha (by rw [kind]; rfl) here seen inner
      · rename_i unseen
        exact scaled_hidden (seen.resolve_left unseen) inner
    · rw [shut, ite_eq_left (c := (0 : Word) = 0) rfl, ite_eq_right (by rw [unseen]; decide)]
      exact negInf_level env lane
  | started raw =>
    rw [kind] at member
    split
    · rename_i seen
      exact row.scaled_value ha (by rw [kind]; rfl) here seen member
    · rename_i unseen
      exact scaled_hidden (row.closed a ha raw kind lane here (Bool.eq_false_iff.mpr unseen)) member
  | hidden =>
    rw [kind] at ok member
    simp only at ok
    have above := Nat.le_of_ble_eq_true ok.2
    have unseen := row.few (keyOf a (lane / 32)) (keyOf_lt ha half) (by unfold keyOf at above ⊢; omega)
    rw [ite_eq_right (by rw [unseen]; decide)]
    cases List.mem_singleton.mp member
    exact negInf_level env lane

/-! ### The largest score -/

/-- The largest score that a lane finds in the block. -/
theorem own_best {lane : Fin 64} (here : lane.val % 32 = line) :
    ∃ x, Level (G.value env block.own lane) x ∧ Best S
      (fun key => ∃ a < 16 * block.groups, sees (first + keyOf a (lane / 32)) = true ∧ key = first + keyOf a (lane / 32)) x := by
  have ok := row.parts.2.2.2.1
  unfold Block.leavesOk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨each, all, -⟩ := ok
  let of (leaf : Id) (key : ℕ) : Prop := ∃ a < 16 * block.groups,
    isOne G ((block.score a).terms target) leaf = true ∧ sees (first + keyOf a (lane / 32)) = true ∧ key = first + keyOf a (lane / 32)
  obtain ⟨x, level, best⟩ := Graph.max_best (e := scoreError) (score := S) (of := of)
    (target := target) (env := env) (lane := lane) row.wf 6 block.own fun leaf member => by
      obtain ⟨a, small, fits⟩ := List.any_eq_true.mp (List.all_eq_true.mp each leaf member)
      have small := List.mem_range.mp small
      have value := row.entry_value small here fits
      split at value
      · rename_i seen
        obtain ⟨t, number, near⟩ := value
        refine ⟨(t : ℚ), number, ⟨_, ⟨a, small, fits, seen, rfl⟩, near⟩, ?_⟩
        rintro _ ⟨b, small', fits', seen', rfl⟩
        have other := row.entry_value small' here fits'
        rw [ite_eq_left seen'] at other
        obtain ⟨t', number', near'⟩ := other
        rw [number] at number'
        cases number'
        have := neg_abs_le ((t : ℝ) - S (first + keyOf b (lane / 32)))
        linarith
      · refine ⟨⊥, value, ?_⟩
        rintro _ ⟨b, small', fits', seen', rfl⟩
        have other := row.entry_value small' here fits'
        rw [ite_eq_left seen'] at other
        obtain ⟨t', number', -⟩ := other
        exact absurd (Level.unique (x := (t' : ℚ)) (y := ⊥) number' value) (by simp)
  refine ⟨x, level, best.congr fun key => ⟨?_, ?_⟩⟩
  · rintro ⟨leaf, -, a, small, -, seen, rfl⟩
    exact ⟨a, small, seen, rfl⟩
  · rintro ⟨a, small, seen, rfl⟩
    have found := List.all_eq_true.mp all a (List.mem_range.mpr small)
    rcases Bool.or_eq_true_iff.mp found with above | found
    · have above := Nat.le_of_ble_eq_true above
      have half : lane.val / 32 < 2 := by omega
      rw [row.few _ (keyOf_lt small half) (by unfold keyOf at above ⊢; omega)] at seen
      cases seen
    · obtain ⟨leaf, member, fits⟩ := List.any_eq_true.mp found
      exact ⟨leaf, member, a, small, fits, seen, rfl⟩

omit row in
theorem key_split {groups key : ℕ} (small : key < 32 * groups) :
    ∃ a < 16 * groups, keyOf a 0 = key ∨ keyOf a 1 = key := by
  refine ⟨16 * (key / 32) + 4 * (key % 32 / 8) + key % 4, by omega, ?_⟩
  unfold keyOf
  omega

/-- Both lanes of a row find the same largest score of all keys so far. -/
theorem top_best {old : WithBot ℚ}
    (before : ∀ lane : Fin 64, lane.val % 32 = line → Level (G.value env block.before lane) old)
    (best : Best S (· ∈ seenKeys sees first) old) :
    ∃ x, (∀ lane : Fin 64, lane.val % 32 = line → Level (G.value env block.top lane) x) ∧
      Best S (· ∈ seenKeys sees (first + block.size)) x ∧ old ≤ x := by
  have lineSmall := row.lineSmall
  let low : Fin 64 := ⟨line, by omega⟩
  let high : Fin 64 := ⟨line + 32, by omega⟩
  obtain ⟨x, lx, bx⟩ := row.own_best (lane := low) (by simp only [low]; omega)
  obtain ⟨y, ly, by_⟩ := row.own_best (lane := high) (by simp only [high]; omega)
  rw [show low.val / 32 = 0 by simp only [low]; omega] at bx
  rw [show high.val / 32 = 1 by simp only [high]; omega] at by_
  refine ⟨max (max old x) y, fun lane same => ?_, ((best.or bx).or by_).congr fun key => ⟨?_, fun inside => ?_⟩,
    (le_max_left _ _).trans (le_max_left _ _)⟩
  · have first' : lowerLane lane = low := Fin.ext (by rw [lowerLane_val, same])
    have second : upperLane lane = high := Fin.ext (by rw [upperLane_val, same])
    obtain ⟨a, b, c, value, order⟩ := row.topValue lane same
    rw [first', second] at order
    rw [value]
    exact level_max3_perm order (before lane same) lx ly
  · rintro ((old | ⟨a, small, seen, rfl⟩) | ⟨a, small, seen, rfl⟩)
    · exact seenKeys_mono (Nat.le_add_right _ _) old
    · exact mem_seenKeys.mpr ⟨Nat.add_lt_add_left (keyOf_lt small (by decide)) _, seen⟩
    · exact mem_seenKeys.mpr ⟨Nat.add_lt_add_left (keyOf_lt small (by decide)) _, seen⟩
  · obtain ⟨below, seen⟩ := mem_seenKeys.mp inside
    by_cases old : key < first
    · exact .inl (.inl (mem_seenKeys.mpr ⟨old, seen⟩))
    · unfold Block.size at below
      obtain ⟨a, small, h | h⟩ := key_split (groups := block.groups) (key := key - first) (by omega)
      · have same : first + keyOf a 0 = key := by omega
        exact .inl (.inr ⟨a, small, by rw [same]; exact seen, same.symm⟩)
      · have same : first + keyOf a 1 = key := by omega
        exact .inr ⟨a, small, by rw [same]; exact seen, same.symm⟩

end BlockRow

end Softmax

end AMDGPU.Symbolic
