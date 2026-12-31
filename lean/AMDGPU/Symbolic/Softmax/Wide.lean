import AMDGPU.Symbolic.Softmax.Weighted

/-!
Blocks of gfx950: 8 steps of `32 x 32 x 16` products for the scores, 4 for the values, which are loaded
transposed, and lanes that are exchanged with `V_PERMLANE`.
-/

noncomputable section

namespace AMDGPU.Symbolic.Softmax

open Finset Tiles Reconstruct.Numerics

variable {target : AMDGPU.Target} {G : Graph} {env : Env} {i : ℕ} {Q K V : Rows} {shared : Shared} {block : Block}
  {first keys line : ℕ}

/-- A row of a wave with the keys and values of one block. Key `key` of the block is key `first + key` of the
tensor, and the block hides the keys from `block.keys` on. -/
structure Row (target : AMDGPU.Target) (shared : Shared) (block : Block) (G : Graph) (env : Env) (i : ℕ)
    (Q K V : Rows) (first keys line : ℕ) : Prop where
  wf : G.Wf
  sharedOk : shared.ok G = true
  ok : block.ok target G shared = true
  wave : Wave shared G env i Q
  lineSmall : line < 32
  few : keys ≤ block.keys
  full : ∀ a < 32, ∀ raw, block.score a = .seen raw → keyOf a 1 < keys
  k : Holds (env.lds block.kInterval) 64 8 fun r => K (first + r)
  v : Holds (env.lds block.vInterval) 64 4 fun r => V (first + r)
  sizeK : ∀ r c, |K r c| ≤ 6
  sizeV : ∀ r c, |V r c| ≤ 6
  /-- Where the kernel tests whether a key is seen, it finds what `keys` says. -/
  gates : ∀ a raw condition, block.score a = .gated raw condition → ∀ lane : Fin 64, lane.val % 32 = line →
    G.value env condition lane = if keyOf a (lane / 32) < keys then 1 else 0
  zeros : ∀ a < 32, ∀ lane : Fin 64, lane.val % 32 = line → keyOf a (lane / 32) < keys →
    G.value env (nth block.zeros a) lane = 0


theorem stepKey_split : ∀ s < 4, ∀ k < 16, stepKey s k < 64 ∧ stepKey s k / 16 = s ∧
    8 * (stepKey s k % 8 / 4) + 4 * (stepKey s k % 16 / 8) + stepKey s k % 4 = k := by decide +kernel

theorem stepKey_join : ∀ key < 64, key / 16 < 4 ∧ 8 * (key % 8 / 4) + 4 * (key % 16 / 8) + key % 4 < 16 ∧
    stepKey (key / 16) (8 * (key % 8 / 4) + 4 * (key % 16 / 8) + key % 4) = key := by decide +kernel

theorem sum_stepKeys (f : ℕ → ℝ) :
    ∑ s ∈ range 4, ∑ k ∈ range 16, f (stepKey s k) = ∑ key ∈ range 64, f key := by
  rw [← sum_product']
  refine sum_nbij' (fun x => stepKey x.1 x.2)
    (fun key => (key / 16, 8 * (key % 8 / 4) + 4 * (key % 16 / 8) + key % 4)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_product, mem_range] at hx ⊢
    exact (stepKey_split _ hx.1 _ hx.2).1
  · intro key hk
    simp only [mem_product, mem_range] at hk ⊢
    exact ⟨(stepKey_join key hk).1, (stepKey_join key hk).2.1⟩
  · intro x hx
    simp only [mem_product, mem_range] at hx
    exact Prod.ext (stepKey_split _ hx.1 _ hx.2).2.1 (stepKey_split _ hx.1 _ hx.2).2.2
  · intro key hk
    exact (stepKey_join key (mem_range.mp hk)).2.2
  · intro x _
    rfl

theorem values_of_ok (ok : block.ok target G shared = true) : block.valuesOk target G = true := by
  unfold Block.ok at ok
  exact (Bool.and_eq_true_iff.mp ok).1

namespace Row

variable (row : Row target shared block G env i Q K V first keys line)

include row

theorem parts : block.valuesOk target G = true ∧ block.readsOk target G shared = true ∧
    block.rawsOk (block.rawOk target G shared) = true ∧ block.topOk target G = true ∧
      block.massOk target G = true ∧ block.sumsOk target G = true ∧ block.noneStarted 0 32 = true := by
  have h := row.ok
  unfold Block.ok at h
  simpa only [Bool.and_eq_true] using h

theorem keysSmall : keys ≤ 64 := by
  refine row.few.trans ?_
  have h := row.parts.1
  unfold Block.valuesOk at h
  simp only [Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.2.1

/-- A chain of matrix products is within a hundredth of the exact product. -/
theorem raw_value (close : ChainClose (device target)) {a : ℕ} (ha : a < 32) {raw : Id}
    (ok : block.rawOk target G shared a raw = true) {lane : Fin 64} (here : lane.val % 32 = line)
    (sees : keyOf a (lane / 32) < keys) :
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
    (by rw [row.zeros a ha lane here sees]; simp [F32.number?, F32.decode, F32.signed])
    (fun s hs k hk => key ▸ k_factor row.wf row.wave row.parts.2.1 row.k (by omega)
      (by have := row.few; unfold keyOf at sees; omega) hs inner hk)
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
    (hs : s < 4) (hk : k < 16) {m : ℚ}
    (best : Best S (· < first + keys) m) (weights : WeightsNear block G env S first keys line m) :
    ∃ x : ℝ, IsCode (G.half env (block.packed.getD s []) line k) x ∧
      |x - blockWeight S first keys m (stepKey s k)| ≤
        53 / 10000 * blockWeight S first keys m (stepKey s k) + 2 ^ (-125 : ℤ) := by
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
  have found := weight_code (target := target) best weights (a := 8 * s + k % 8) (by omega) here
  rwa [show lane.val / 32 = k / 8 by omega, ← stepKey_eq hk, ← code] at found

/-- What the induction over the blocks needs. -/
theorem values (close : ChainClose (device target)) (transpose : BlockTranspose (device target)) :
    BlockRow target block G env (score Q K (32 * i + line)) V first keys line where
  wf := row.wf
  ok := row.parts.1
  lineSmall := row.lineSmall
  few := row.few
  full := row.full
  sizeS := score_size row.wave.sizeQ row.sizeK _
  sizeV := row.sizeV
  gates := row.gates
  closed a ha raw kind := by
    have none_ := List.all_eq_true.mp row.parts.2.2.2.2.2.2 a (List.mem_range.mpr ha)
    rw [Nat.zero_add, kind] at none_
    cases none_
  raw a ha id product lane here sees := by
    have ok := List.all_eq_true.mp row.parts.2.2.1 a (List.mem_range.mpr ha)
    rw [product] at ok
    obtain ⟨r, number, near⟩ := row.raw_value close ha ok here sees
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
  massValue lane here := ⟨(lowerTerm block.ownMass).eval env (G.value env) lane,
    (upperTerm block.ownMass).eval env (G.value env) lane,
    congrFun (Graph.matches_sound row.wf env _ _ row.parts.2.2.2.2.1) lane,
    .inl ⟨lower_value env lane _, upper_value env lane _⟩⟩
  products n hn g hg m best weights lane here b start small := by
    have ok := row.parts.2.2.2.2.2.1
    unfold Block.sumsOk at ok
    rw [Bool.and_eq_true] at ok
    have ok := List.all_eq_true.mp (List.all_eq_true.mp ok.2 n (List.mem_range.mpr hn)) g (List.mem_range.mpr hg)
    have rowEq : MfmaShape.m32x32x16.row g lane = 8 * (g / 4) + 4 * (lane.val / 32) + g % 4 := by
      simp only [MfmaShape.row, MfmaShape.side]
    rw [Graph.chain_sound row.wf env lane 4 _ ok, rowEq, here]
    choose! p code near using fun s (hs : s < 4) k (hk : k < 16) => row.p_factor hs hk best weights
    exact products_near close (steps := 4) (by norm_num) sum_stepKeys row.keysSmall row.sizeV best
      (fun s hs k hk => v_factor row.wf row.wave transpose row.parts.2.1 row.v hn hs (by omega) hk) code near start small

end Row

end AMDGPU.Symbolic.Softmax
