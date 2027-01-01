import AMDGPU.Symbolic.Softmax.Weighted

/-!
Blocks of gfx950: 8 steps of `32 x 32 x 16` products for the scores, 4 for the values, which are loaded
transposed, and lanes that are exchanged with `V_PERMLANE`.
-/

noncomputable section

namespace AMDGPU.Symbolic.Softmax

open Finset Tiles Reconstruct.Numerics

variable {target : AMDGPU.Target} {G : Graph} {env : Env} {i : ℕ} {Q K V : Rows} {shared : Shared} {block : Block}
  {sees : ℕ → Bool} {first line : ℕ}

/-- A product with 1 is exact, so the fused operation is a sum. -/
theorem number_fma_one (target : AMDGPU.Target) (a b : Word) :
    F32.number? (F32.fma target 0x3f800000 a b) = F32.number? (F32.add target b a) := by
  have one : F32.decode (0x3f800000 : Word) = .finite false 1 := by simp [F32.decode]
  unfold F32.number?
  rw [F32.fma_expected, F32.add_expected, one]
  generalize F32.decode a = a
  generalize F32.decode b = b
  rcases a with _ | a | ⟨a, x⟩ <;> rcases b with _ | b | ⟨b, y⟩ <;>
    simp [F32.fmaExpected, F32.fmaExpected.infPlus, F32.addExpected, F32.signed]
  · by_cases same : a = b
    · simp [same]
    · simp [same, Ne.symm same]
  · rw [add_comm, Bool.and_comm]

/-- A row of a wave with the keys and values of one block. Key `key` of the block is key `first + key` of the
tensor, and `sees` says which keys the row sees. -/
structure Row (target : AMDGPU.Target) (shared : Shared) (block : Block) (G : Graph) (env : Env) (i : ℕ)
    (Q K V : Rows) (sees : ℕ → Bool) (first line : ℕ) : Prop where
  wf : G.Wf
  sharedOk : shared.ok G = true
  ok : block.ok target G shared = true
  wave : Wave shared G env i Q
  lineSmall : line < 32
  few : ∀ key < block.size, block.keys ≤ key → sees (first + key) = false
  full : ∀ a < 16 * block.groups, ∀ raw, block.score a = .seen raw → ∀ upper < 2, sees (first + keyOf a upper) = true
  k : Holds (env.lds block.kInterval) block.size 8 fun r => K (first + r)
  v : Holds (env.lds block.vInterval) block.size 4 fun r => V (first + r)
  sizeK : ∀ r c, |K r c| ≤ 6
  sizeV : ∀ r c, |V r c| ≤ 6
  /-- Where the kernel tests whether a key is seen, it finds what `sees` says. -/
  gates : ∀ a < 16 * block.groups, ∀ raw condition, block.score a = .gated raw condition →
    ∀ lane : Fin 64, lane.val % 32 = line →
      G.value env condition lane = if sees (first + keyOf a (lane / 32)) = true then 1 else 0
  zeros : ∀ a < 16 * block.groups, ∀ lane : Fin 64, lane.val % 32 = line → sees (first + keyOf a (lane / 32)) = true →
    G.value env (nth block.zeros a) lane = 0


theorem stepKey_split : ∀ s < 8, ∀ k < 16, stepKey s k < 128 ∧ stepKey s k / 16 = s ∧
    8 * (stepKey s k % 8 / 4) + 4 * (stepKey s k % 16 / 8) + stepKey s k % 4 = k := by decide +kernel

theorem stepKey_join : ∀ key < 128, key / 16 < 8 ∧ 8 * (key % 8 / 4) + 4 * (key % 16 / 8) + key % 4 < 16 ∧
    stepKey (key / 16) (8 * (key % 8 / 4) + 4 * (key % 16 / 8) + key % 4) = key := by decide +kernel

theorem stepKey_inside {groups : ℕ} (few : groups ≤ 4) : ∀ s < 2 * groups, ∀ k < 16, stepKey s k < 32 * groups := by
  intro s hs k hk
  have := (stepKey_split s (by omega) k hk).2.1
  omega

theorem sum_stepKeys {groups : ℕ} (few : groups ≤ 4) (f : ℕ → ℝ) :
    ∑ s ∈ range (2 * groups), ∑ k ∈ range 16, f (stepKey s k) = ∑ key ∈ range (32 * groups), f key := by
  rw [← sum_product']
  refine sum_nbij' (fun x => stepKey x.1 x.2)
    (fun key => (key / 16, 8 * (key % 8 / 4) + 4 * (key % 16 / 8) + key % 4)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_product, mem_range] at hx ⊢
    exact stepKey_inside few _ hx.1 _ hx.2
  · intro key hk
    simp only [mem_product, mem_range] at hk ⊢
    exact ⟨by omega, (stepKey_join key (by omega)).2.1⟩
  · intro x hx
    simp only [mem_product, mem_range] at hx
    have split := stepKey_split x.1 (by omega) x.2 hx.2
    exact Prod.ext split.2.1 split.2.2
  · intro key hk
    exact (stepKey_join key (by have := mem_range.mp hk; omega)).2.2
  · intro x _
    rfl

theorem values_of_ok (ok : block.ok target G shared = true) : block.valuesOk target G = true := by
  unfold Block.ok at ok
  exact (Bool.and_eq_true_iff.mp ok).1

namespace Row

variable (row : Row target shared block G env i Q K V sees first line)

include row

theorem parts : block.valuesOk target G = true ∧ block.readsOk target G shared = true ∧
    block.rawsOk (block.rawOk target G shared) = true ∧ block.topOk target G = true ∧
      block.massOk target G = true ∧ block.sumsOk target G = true ∧ block.noneStarted 0 (16 * block.groups) = true := by
  have h := row.ok
  unfold Block.ok at h
  simpa only [Bool.and_eq_true] using h

theorem groups_few : block.groups ≤ 4 := by
  have h := row.parts.1
  unfold Block.valuesOk at h
  rw [Bool.and_eq_true] at h
  rcases Bool.or_eq_true_iff.mp h.1 with two | four <;> [rw [Nat.eq_of_beq_eq_true two]; rw [Nat.eq_of_beq_eq_true four]]
  decide

/-- A chain of matrix products is within a hundredth of the exact product. -/
theorem raw_value (close : ChainClose (device target)) {a : ℕ} (ha : a < 16 * block.groups) {raw : Id}
    (ok : block.rawOk target G shared a raw = true) {lane : Fin 64} (here : lane.val % 32 = line)
    (seen : sees (first + keyOf a (lane / 32)) = true) :
    ∃ r : ℚ, F32.number? (G.value env raw lane) = some r ∧
      |(r : ℝ) - rawScore Q K (32 * i + line) (first + keyOf a (lane / 32))| ≤ 1 / 100 := by
  have small := row.wave.small
  have lineSmall := row.lineSmall
  rw [Graph.chain_sound row.wf env lane 8 _ ok]
  have key : 32 * (a / 16) + MfmaShape.m32x32x16.row (a % 16) lane = keyOf a (lane / 32) := by
    simp only [MfmaShape.row, MfmaShape.side, keyOf]
    omega
  have inner : MfmaShape.m32x32x16.row (a % 16) lane < 32 := by
    simp only [MfmaShape.row, MfmaShape.side]
    omega
  obtain ⟨r, number, near⟩ := close 8
    (fun s => G.half env (four (nth block.kRegs (8 * (a / 16) + s))) (MfmaShape.m32x32x16.row (a % 16) lane))
    (fun s => G.half env (four (nth shared.qRegs s)) (lane % 32))
    (fun s k => K (first + keyOf a (lane / 32)) (16 * s + k)) (fun s k => Q (32 * i + line) (16 * s + k))
    (G.value env (nth block.zeros a) lane) 0 4609 le_rfl
    (by rw [row.zeros a ha lane here seen]; simp [F32.number?, F32.decode, F32.signed])
    (fun s hs k hk => key ▸ k_factor row.wf row.wave row.parts.2.1 row.k (by omega)
      (by
        by_contra above
        rw [row.few _ (keyOf_lt ha (by omega)) (by unfold keyOf; omega)] at seen
        cases seen) hs inner hk)
    (fun s hs k hk => here ▸ q_factor row.wf row.wave row.sharedOk hs (by omega) hk)
    (by
      have each : ∀ s ∈ range 8, ∀ k ∈ range 16,
          (|K (first + keyOf a (lane / 32)) (16 * s + k)| + 2 ^ (-126 : ℤ)) *
            (|Q (32 * i + line) (16 * s + k)| + 2 ^ (-126 : ℤ)) ≤ ((6 + 1 / 10000) * (6 + 1 / 10000) : ℝ) := by
        intro s _ k _
        have tiny : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 10000 := by norm_num
        have := row.sizeK (first + keyOf a (lane / 32)) (16 * s + k)
        have := row.wave.sizeQ (32 * i + line) (16 * s + k)
        gcongr
      refine (sum_le_sum fun s hs => sum_le_sum (each s hs)).trans ?_
      norm_num)
    (by norm_num)
  refine ⟨r, number, ?_⟩
  beta_reduce at near
  rw [sum_steps (fun c => K (first + keyOf a (lane / 32)) c * Q (32 * i + line) c) 8] at near
  norm_num at near ⊢
  exact near.trans (by norm_num)

/-- The weight in one half of a packed register. -/
theorem p_factor {S : ℕ → ℝ} {s k : ℕ}
    (hs : s < 2 * block.groups) (hk : k < 16) {m : ℚ}
    (light : Light S sees first block.size m) (weights : WeightsNear block G env S sees first line m) :
    ∃ x : ℝ, IsCode (G.half env (block.packed.getD s []) line k) x ∧
      |x - blockWeight S sees first m (stepKey s k)| ≤
        53 / 10000 * blockWeight S sees first m (stepKey s k) + 2 ^ (-125 : ℤ) := by
  have lineSmall := row.lineSmall
  have r : k % 8 / 2 < 4 := by omega
  have ok := row.parts.2.2.2.2.2.1
  unfold Block.sumsOk at ok
  rw [Bool.and_eq_true] at ok
  have found := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok.1 s (List.mem_range.mpr hs))
    (k % 8 / 2) (List.mem_range.mpr r))
  set lane : Fin 64 := Fin.ofNat 64 (line + 32 * (k / 8)) with lane_eq
  have laneValue : lane.val = line + 32 * (k / 8) := lane_of lineSmall hk
  have here : lane.val % 32 = line := by omega
  have code : G.half env (block.packed.getD s []) line k =
      F32.toBf16 target (G.value env (nth block.weights (8 * s + k % 8)) lane) := by
    unfold Graph.half
    rw [Graph.value_of_get env row.wf found]
    simp only [List.map_cons, List.map_nil, Op.eval, LaneOp.eval, VOp2.eval]
    rcases Nat.mod_two_eq_zero_or_one (k % 8) with even | odd
    · rw [even, show 8 * s + 2 * (k % 8 / 2) = 8 * s + k % 8 by omega]
      exact low_append _ _
    · rw [odd, show 8 * s + 2 * (k % 8 / 2) + 1 = 8 * s + k % 8 by omega]
      exact high_append _ _
  have found := weight_code (target := target) light weights (a := 8 * s + k % 8) (by omega) here
  rwa [show lane.val / 32 = k / 8 by omega, ← stepKey_eq hk, ← code] at found

/-- What the induction over the blocks needs. -/
theorem values (close : ChainClose (device target)) (transpose : BlockTranspose (device target)) :
    BlockRow target block G env (score Q K (32 * i + line)) V sees first line where
  wf := row.wf
  ok := row.parts.1
  lineSmall := row.lineSmall
  few := row.few
  full := row.full
  sizeS := score_size row.wave.sizeQ row.sizeK _
  sizeV := row.sizeV
  gates a ha raw condition kind lane here := by
    have gate := row.gates a ha raw condition kind lane here
    cases seen : sees (first + keyOf a (lane / 32)) with
    | true => exact .inl ⟨gate.trans (ite_eq_left seen), .inl rfl⟩
    | false => exact .inr ⟨gate.trans (ite_eq_right (by rw [seen]; decide)), rfl⟩
  closed a ha raw kind := by
    have none_ := List.all_eq_true.mp row.parts.2.2.2.2.2.2 a (List.mem_range.mpr ha)
    rw [Nat.zero_add, kind] at none_
    cases none_
  raw a ha id product lane here seen := by
    have ok := List.all_eq_true.mp row.parts.2.2.1 a (List.mem_range.mpr ha)
    rw [product] at ok
    obtain ⟨r, number, near⟩ := row.raw_value close ha ok here seen
    exact ⟨r, number, scaled_near near⟩
  topValue lane here := by
    obtain ⟨term, member, value⟩ := isOne_sound row.wf env row.parts.2.2.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · refine ⟨G.value env block.before lane, (lowerTerm block.own).eval env (G.value env) lane,
        (upperTerm block.own).eval env (G.value env) lane, congrFun value lane, ?_⟩
      rw [lower_value env lane, upper_value env lane]
    · refine ⟨(lowerTerm block.own).eval env (G.value env) lane, (upperTerm block.own).eval env (G.value env) lane,
        G.value env block.before lane, congrFun value lane, ?_⟩
      rw [lower_value env lane, upper_value env lane]
      exact List.perm_append_comm (l₁ := [_, _]) (l₂ := [_])
  massValue lane here := by
    refine ⟨(lowerTerm block.ownMass).eval env (G.value env) lane, (upperTerm block.ownMass).eval env (G.value env) lane, ?_,
      .inl ⟨lower_value env lane _, upper_value env lane _⟩⟩
    rcases Bool.or_eq_true_iff.mp row.parts.2.2.2.2.1 with fused | added
    · exact congrArg F32.number? (congrFun (Graph.matches_sound row.wf env _ _ fused) lane)
    · rw [Bool.and_eq_true] at added
      have one : G.value env block.massBefore lane = 0x3f800000 := congrFun (Graph.matches_sound row.wf env _ _ added.1) lane
      rw [one, number_fma_one]
      exact congrArg F32.number? (congrFun (Graph.matches_sound row.wf env _ _ added.2) lane)
  products n hn g hg m light weights lane here b start small := by
    have ok := row.parts.2.2.2.2.2.1
    unfold Block.sumsOk at ok
    rw [Bool.and_eq_true] at ok
    have ok := List.all_eq_true.mp (List.all_eq_true.mp ok.2 n (List.mem_range.mpr hn)) g (List.mem_range.mpr hg)
    have rowEq : MfmaShape.m32x32x16.row g lane = 8 * (g / 4) + 4 * (lane.val / 32) + g % 4 := by
      simp only [MfmaShape.row, MfmaShape.side]
    rw [Graph.chain_sound row.wf env lane (2 * block.groups) _ ok, rowEq, here]
    choose! p code near using fun s (hs : s < 2 * block.groups) k (hk : k < 16) => row.p_factor hs hk light weights
    have few := row.groups_few
    exact products_near close (steps := 2 * block.groups) (by ring) (by omega)
      (sum_stepKeys few) (stepKey_inside few) row.sizeV light
      (fun s hs k hk => v_factor row.wf row.wave transpose row.parts.2.1 row.v hn hs (by omega) hk) code near start small

end Row

end AMDGPU.Symbolic.Softmax
