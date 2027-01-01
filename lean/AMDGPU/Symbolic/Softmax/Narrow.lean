import AMDGPU.Symbolic.MetaTheory.PackHalves
import AMDGPU.Symbolic.MetaTheory.SwappedHalves
import AMDGPU.Symbolic.Softmax.Result

/-!
Blocks of gfx942: 16 steps of `32 x 32 x 8` products for the scores and 8 for the values, weights that are packed
by integer instructions, and lanes that read the other half of the wave with a fetch. The
values lie in LDS by column, because the kernel transposes them before it stores them.
-/

noncomputable section

namespace AMDGPU.Symbolic.Softmax

open Finset Tiles Reconstruct.Numerics

/-! ### Where the numbers lie in LDS -/

/-- Byte address of 4 neighbouring numbers of a row of 128. -/
def rowPlace (row block : ℕ) : ℕ := 256 * row + 8 * (block ^^^ (row % 16))

/-- Byte address of the numbers of 4 neighbouring keys in a column of 64. -/
def columnPlace (column block : ℕ) : ℕ := 128 * column + 8 * (block ^^^ ((column % 16) ^^^ (column / 16)))

/-- LDS holds the numbers of a tile, 4 at a time at the addresses `place`. -/
def Stored (lds : Memory) (place : ℕ → ℕ → ℕ) (rows columns : ℕ) (tile : Rows) : Prop :=
  ∀ row column : ℕ, row < rows → column < columns →
    IsCode ((lds.read (place row (column / 4) + 4 * (column % 4 / 2))).extractLsb' (16 * (column % 2)) 16)
      (tile row column)

/-! ### Checks -/

/-- The nodes that all blocks share. `places` has the address nodes with their numbers by wave and lane. -/
structure NarrowShared where
  qInterval : ℕ
  /-- The first of the two registers of each step's queries. -/
  qRegs : List Id
  places : Places

/-- The node loads the word at `want wave lane` in every lane of the 4 waves. -/
def readsAt (G : Graph) (places : Places) (interval : ℕ) (want : ℕ → ℕ → ℕ) (id : Id) : Bool :=
  match G.get id with
  | some ⟨.readLds interval' delta, [offset]⟩ => interval'.beq interval &&
      (List.range 4).all fun wave => (List.range 64).all fun lane =>
        match places.at_ offset wave lane with
        | some place => (place + delta).beq (want wave lane)
        | none => false
  | _ => false

/-- The node has the value that `own` has in the other lane of the same row. -/
def crossOk (G : Graph) (places : Places) (own id : Id) : Bool :=
  match G.get id with
  | some ⟨.fetch delta, [low, high, address, a]⟩ =>
    decide (G.const? low = some 0xffffffff) && (decide (G.const? high = some 0xffffffff) && (a.beq own &&
      (List.range 4).all fun wave => (List.range 64).all fun lane =>
        match places.at_ address wave lane with
        | some place => ((place + delta) / 4 % 64).beq ((lane + 32) % 64)
        | none => false))
  | _ => false

def two (first : Id) : List Id := [first, first + 1]

def NarrowShared.ok (shared : NarrowShared) (G : Graph) : Bool :=
  (List.range 16).all fun s => (List.range 2).all fun r =>
    readsAt G shared.places shared.qInterval
      (fun wave lane => rowPlace (32 * wave + lane % 32) (2 * s + lane / 32) + 4 * r) (nth shared.qRegs s + r)

namespace Block

def narrowReadsOk (block : Block) (G : Graph) (shared : NarrowShared) : Bool :=
  ((List.range 2).all fun n => (block.keys.ble (32 * n) && block.noneStarted (16 * n) 16) || (List.range 16).all fun s => (List.range 2).all fun r =>
    readsAt G shared.places block.kInterval
      (fun _ lane => rowPlace (32 * n + lane % 32) (2 * s + lane / 32) + 4 * r) (nth block.kRegs (16 * n + s) + r)) &&
  (List.range 4).all fun n => (List.range 8).all fun s => (List.range 2).all fun r =>
    readsAt G shared.places block.vInterval
      (fun _ lane => columnPlace (32 * n + lane % 32) (2 * s + lane / 32) + 4 * r)
      ((block.vRegs.getD (8 * n + s) []).getD r 0)

def narrowRawOk (block : Block) (target : AMDGPU.Target) (G : Graph) (shared : NarrowShared) (a : ℕ) (raw : Id) : Bool :=
  G.shortChainOk target (a % 16)
    (fun s => (two (nth block.kRegs (16 * (a / 16) + s)), two (nth shared.qRegs s))) (nth block.zeros a) 16 raw

def narrowTopOk (block : Block) (target : AMDGPU.Target) (G : Graph) (shared : NarrowShared) : Bool :=
  match G.get block.top with
  | some ⟨.lanes (.fop3 target' .max3), [a, b, c]⟩ => decide (target' = target) && (a.beq block.before &&
      (b.beq block.own && crossOk G shared.places block.own c))
  | _ => false

def narrowMassOk (block : Block) (target : AMDGPU.Target) (G : Graph) (shared : NarrowShared) : Bool :=
  match G.get block.mass with
  | some ⟨.lanes (.ffma target'), [a, b, sum]⟩ => decide (target' = target) && (a.beq block.massBefore &&
      (b.beq block.decay && match G.get sum with
        | some ⟨.lanes (.fadd target'), [x, y]⟩ => decide (target' = target) &&
            (x.beq block.ownMass && crossOk G shared.places block.ownMass y)
        | _ => false))
  | _ => false

def narrowSumsOk (block : Block) (target : AMDGPU.Target) (G : Graph) : Bool :=
  ((List.range 8).all fun s => (List.range 2).all fun r =>
    G.matches (packHalvesTerm (.ref (nth block.weights (4 * s + 2 * r))) (.ref (nth block.weights (4 * s + 2 * r + 1))))
      ((block.packed.getD s []).getD r 0)) &&
  (List.range 4).all fun n => (List.range 16).all fun g =>
    G.shortChainOk target g (fun s => (block.vRegs.getD (8 * n + s) [], block.packed.getD s []))
      (nth block.decayed (16 * n + g)) 8 (nth block.sums (16 * n + g))

def narrowOk (block : Block) (target : AMDGPU.Target) (G : Graph) (shared : NarrowShared) : Bool :=
  block.valuesOk target G && (block.narrowReadsOk G shared && (block.rawsOk (block.narrowRawOk target G shared) &&
    (block.narrowTopOk target G shared && (block.narrowMassOk target G shared && block.narrowSumsOk target G))))

end Block

/-! ### Loads -/

/-- What wave `i` works with: rows of queries from LDS, and the numbers of the address nodes. -/
structure NarrowWave (shared : NarrowShared) (G : Graph) (env : Env) (i : ℕ) (Q : Rows) : Prop where
  start : env.start = 0
  small : i < 4
  place : ∀ (lane : Fin 64), ∀ entry ∈ shared.places, (G.value env entry.1 lane).toNat = entry.2 i lane
  q : Stored (env.lds shared.qInterval) rowPlace 128 128 Q
  sizeQ : ∀ r c, |Q r c| ≤ 6

variable {target : AMDGPU.Target} {G : Graph} {env : Env} {i : ℕ} {Q K V : Rows} {shared : NarrowShared} {block : Block}
  {first keys line : ℕ}

theorem NarrowWave.number (wave : NarrowWave shared G env i Q) {id : Id} {lane : Fin 64} {place : ℕ}
    (found : shared.places.at_ id i lane = some place) : (G.value env id lane).toNat = place := by
  unfold Places.at_ at found
  split at found
  · rename_i entry there
    cases found
    have same := List.find?_some there
    rw [← wave.place lane entry (List.mem_of_find?_eq_some there), Nat.eq_of_beq_eq_true same]
  · cases found

theorem readsAt_value (wf : G.Wf) (wave : NarrowWave shared G env i Q) {interval : ℕ} {want : ℕ → ℕ → ℕ} {id : Id}
    (ok : readsAt G shared.places interval want id = true) (lane : Fin 64) :
    G.value env id lane = (env.lds interval).read (want i lane) := by
  unfold readsAt at ok
  split at ok
  · rename_i found
    rw [Bool.and_eq_true] at ok
    cases Nat.eq_of_beq_eq_true ok.1
    have ok := List.all_eq_true.mp (List.all_eq_true.mp ok.2 i (List.mem_range.mpr wave.small)) lane
      (List.mem_range.mpr lane.isLt)
    split at ok
    · rename_i place there
      rw [Graph.value_of_get env wf found]
      simp only [List.map_cons, List.map_nil, Op.eval, wave.start, Nat.zero_add]
      rw [wave.number there, Nat.eq_of_beq_eq_true ok]
    · cases ok
  · cases ok

/-- The other lane of the same row. -/
def otherLane (lane : Fin 64) : Fin 64 := Fin.ofNat 64 (lane + 32)

theorem crossOk_value (wf : G.Wf) (wave : NarrowWave shared G env i Q) {own id : Id}
    (ok : crossOk G shared.places own id = true) (lane : Fin 64) :
    G.value env id lane = G.value env own (otherLane lane) := by
  unfold crossOk at ok
  split at ok
  · rename_i delta low high address a found
    simp only [Bool.and_eq_true] at ok
    obtain ⟨first, second, same, places⟩ := ok
    cases Nat.eq_of_beq_eq_true same
    have ok := List.all_eq_true.mp (List.all_eq_true.mp places i (List.mem_range.mpr wave.small)) lane
      (List.mem_range.mpr lane.isLt)
    split at ok
    · rename_i place there
      have ones := Graph.value_of_get env wf (Graph.const?_get (of_decide_eq_true first))
      have ones' := Graph.value_of_get env wf (Graph.const?_get (of_decide_eq_true second))
      have source : Fin.ofNat 64 ((place + delta) / 4) = otherLane lane :=
        Fin.ext (Nat.eq_of_beq_eq_true ok)
      rw [Graph.value_of_get env wf found]
      simp only [Op.eval, List.map, ones, ones', Simplify.maskOf_ones, wave.number there, source, ite_true]
    · cases ok
  · cases ok

/-- The two lanes of a row, seen from one of them. -/
theorem halves_of_row (lane : Fin 64) : lane = lowerLane lane ∧ otherLane lane = upperLane lane ∨
    lane = upperLane lane ∧ otherLane lane = lowerLane lane := by
  by_cases first : lane.val < 32
  · refine .inl ⟨Fin.ext ?_, Fin.ext ?_⟩
    · rw [lowerLane_val]; omega
    · rw [upperLane_val]; simp [otherLane]; omega
  · refine .inr ⟨Fin.ext ?_, Fin.ext ?_⟩
    · rw [upperLane_val]; omega
    · rw [lowerLane_val]; simp [otherLane]; omega

theorem short_lane {line k : ℕ} (small : line < 32) (deep : k < 8) :
    (Fin.ofNat 64 (line + 32 * (k / 4))).val = line + 32 * (k / 4) := Nat.mod_eq_of_lt (by omega)

/-- One factor of a product whose registers hold 4 neighbouring numbers in each lane. -/
theorem short_factor {ids : List Id} {lds : Memory} {place : ℕ → ℕ → ℕ} {rows columns row s line k : ℕ} {tile : Rows}
    (stored : Stored lds place rows columns tile) (inside : row < rows) (deep : 8 * s + k < columns)
    (hline : line < 32) (hk : k < 8)
    (reads : ∀ r < 2, G.value env (ids.getD r 0) (Fin.ofNat 64 (line + 32 * (k / 4))) =
      lds.read (place row (2 * s + (Fin.ofNat 64 (line + 32 * (k / 4))).val / 32) + 4 * r)) :
    IsCode (G.shortHalf env ids line k) (tile row (8 * s + k)) := by
  have there := stored row (8 * s + k) inside deep
  unfold Graph.shortHalf
  rw [reads _ (by omega), short_lane hline hk]
  rw [show (8 * s + k) / 4 = 2 * s + k / 4 by omega, show (8 * s + k) % 4 = k % 4 by omega,
    show (8 * s + k) % 2 = k % 4 % 2 by omega] at there
  rw [show (line + 32 * (k / 4)) / 32 = k / 4 by omega]
  exact there

theorem two_get (first : Id) {r : ℕ} (small : r < 2) : (two first).getD r 0 = first + r := by
  interval_cases r <;> rfl

theorem narrow_q (wf : G.Wf) (wave : NarrowWave shared G env i Q) (ok : shared.ok G = true) {s line k : ℕ}
    (hs : s < 16) (hline : line < 32) (hk : k < 8) :
    IsCode (G.shortHalf env (two (nth shared.qRegs s)) line k) (Q (32 * i + line) (8 * s + k)) := by
  have small := wave.small
  refine short_factor wave.q (by omega) (by omega) hline hk fun r hr => ?_
  rw [two_get _ hr, readsAt_value wf wave (List.all_eq_true.mp (List.all_eq_true.mp ok s (List.mem_range.mpr hs)) r
    (List.mem_range.mpr hr)), short_lane hline hk, show (line + 32 * (k / 4)) % 32 = line by omega]

theorem narrow_k (wf : G.Wf) (wave : NarrowWave shared G env i Q) (ok : block.narrowReadsOk G shared = true)
    (tile : Stored (env.lds block.kInterval) rowPlace 64 128 K) {n s line k : ℕ} (hn : n < 2)
    (needed : 32 * n < block.keys ∨ block.noneStarted (16 * n) 16 = false) (hs : s < 16) (hline : line < 32) (hk : k < 8) :
    IsCode (G.shortHalf env (two (nth block.kRegs (16 * n + s))) line k) (K (32 * n + line) (8 * s + k)) := by
  have listed := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 n
    (List.mem_range.mpr hn))).resolve_left fun skipped => by
    rw [Bool.and_eq_true] at skipped
    rcases needed with seen | started
    · exact Nat.not_le_of_lt seen (Nat.le_of_ble_eq_true skipped.1)
    · rw [skipped.2] at started; cases started
  refine short_factor tile (by omega) (by omega) hline hk fun r hr => ?_
  rw [two_get _ hr, readsAt_value wf wave (List.all_eq_true.mp (List.all_eq_true.mp listed s (List.mem_range.mpr hs)) r
    (List.mem_range.mpr hr)), short_lane hline hk, show (line + 32 * (k / 4)) % 32 = line by omega]

theorem narrow_v (wf : G.Wf) (wave : NarrowWave shared G env i Q) (ok : block.narrowReadsOk G shared = true)
    (tile : Stored (env.lds block.vInterval) columnPlace 128 64 fun c key => V key c) {n s line k : ℕ} (hn : n < 4)
    (hs : s < 8) (hline : line < 32) (hk : k < 8) :
    IsCode (G.shortHalf env (block.vRegs.getD (8 * n + s) []) line k) (V (8 * s + k) (32 * n + line)) := by
  have listed := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 n (List.mem_range.mpr hn)) s
    (List.mem_range.mpr hs)
  refine short_factor (tile := fun c key => V key c) tile (by omega) (by omega) hline hk fun r hr => ?_
  rw [readsAt_value wf wave (List.all_eq_true.mp listed r (List.mem_range.mpr hr)), short_lane hline hk,
    show (line + 32 * (k / 4)) % 32 = line by omega]

theorem sum_narrowSteps (depth : ℕ) (f : ℕ → ℝ) (count : ℕ) :
    ∑ s ∈ range count, ∑ k ∈ range depth, f (depth * s + k) = ∑ c ∈ range (depth * count), f c := by
  induction count with
  | zero => simp
  | succ count ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]

/-- One half of a register that the integer sequence packs from two numbers. -/
theorem narrow_pack (wf : G.Wf) (env : Env) (target : AMDGPU.Target) {low high id : Id} (lane : Fin 64)
    (ok : G.matches (packHalvesTerm (.ref low) (.ref high)) id = true)
    (lowNumber : F32.isNaN (G.value env low lane) = false) (highNumber : F32.isNaN (G.value env high lane) = false) :
    (G.value env id lane).extractLsb' 0 16 = F32.toBf16 target (G.value env low lane) ∧
      (G.value env id lane).extractLsb' 16 16 = F32.toBf16 target (G.value env high lane) := by
  have value := congrFun (Graph.matches_sound wf env _ _ ok) lane
  have packed := pack_halves_value env (G.value env) (.ref low) (.ref high) lane target lowNumber highNumber
  rw [value, packed]
  exact ⟨low_append _ _, high_append _ _⟩

/-! ### A row -/

/-- A row of a wave with the keys and values of one block, as `Row` has it for gfx950. -/
structure NarrowRow (target : AMDGPU.Target) (shared : NarrowShared) (block : Block) (G : Graph) (env : Env) (i : ℕ)
    (Q K V : Rows) (first keys line : ℕ) : Prop where
  wf : G.Wf
  sharedOk : shared.ok G = true
  ok : block.narrowOk target G shared = true
  wave : NarrowWave shared G env i Q
  lineSmall : line < 32
  few : keys ≤ block.keys
  full : ∀ a < 32, ∀ raw, block.score a = .seen raw → keyOf a 1 < keys
  k : Stored (env.lds block.kInterval) rowPlace 64 128 fun r => K (first + r)
  v : Stored (env.lds block.vInterval) columnPlace 128 64 fun c key => V (first + key) c
  sizeK : ∀ r c, |K r c| ≤ 6
  sizeV : ∀ r c, |V r c| ≤ 6
  gates : ∀ a raw condition, block.score a = .gated raw condition → ∀ lane : Fin 64, lane.val % 32 = line →
    G.value env condition lane = if keyOf a (lane / 32) < keys then 1 else 0
  zeros : ∀ a < 32, ∀ lane : Fin 64, lane.val % 32 = line → keyOf a (lane / 32) < keys →
    G.value env (nth block.zeros a) lane = 0
  starts : ∀ a < 32, ∀ raw, block.score a = .started raw → ∀ lane : Fin 64, lane.val % 32 = line →
    ¬ keyOf a (lane / 32) < keys → F32.decode (G.value env (nth block.zeros a) lane) = .inf true

namespace NarrowRow

variable (row : NarrowRow target shared block G env i Q K V first keys line)

include row

theorem parts : block.valuesOk target G = true ∧ block.narrowReadsOk G shared = true ∧
    block.rawsOk (block.narrowRawOk target G shared) = true ∧ block.narrowTopOk target G shared = true ∧
      block.narrowMassOk target G shared = true ∧ block.narrowSumsOk target G = true := by
  have h := row.ok
  unfold Block.narrowOk at h
  simpa only [Bool.and_eq_true] using h

theorem keysSmall : keys ≤ 64 := by
  refine row.few.trans ?_
  have h := row.parts.1
  unfold Block.valuesOk at h
  simp only [Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.2.1

/-- A chain of matrix products is within a hundredth of the exact product. -/
theorem raw_value (close : ChainCloseBy (device target) 8) {a : ℕ} (ha : a < 32) {raw : Id}
    (ok : block.narrowRawOk target G shared a raw = true) {lane : Fin 64} (here : lane.val % 32 = line)
    (sees : keyOf a (lane / 32) < keys) :
    ∃ r : ℚ, F32.number? (G.value env raw lane) = some r ∧
      |(r : ℝ) - rawScore Q K (32 * i + line) (first + keyOf a (lane / 32))| ≤ 1 / 100 := by
  have small := row.wave.small
  have lineSmall := row.lineSmall
  rw [Graph.shortChain_sound row.wf env lane 16 _ ok]
  have key : 32 * (a / 16) + MfmaShape.m32x32x8.row (a % 16) lane = keyOf a (lane / 32) := by
    simp only [MfmaShape.row, MfmaShape.side, keyOf]
    omega
  have inner : MfmaShape.m32x32x8.row (a % 16) lane < 32 := by
    simp only [MfmaShape.row, MfmaShape.side]
    omega
  obtain ⟨r, number, near⟩ := close 16
    (fun s => G.shortHalf env (two (nth block.kRegs (16 * (a / 16) + s))) (MfmaShape.m32x32x8.row (a % 16) lane))
    (fun s => G.shortHalf env (two (nth shared.qRegs s)) (lane % 32))
    (fun s k => K (first + keyOf a (lane / 32)) (8 * s + k)) (fun s k => Q (32 * i + line) (8 * s + k))
    (G.value env (nth block.zeros a) lane) 0 4609 le_rfl
    (by rw [row.zeros a ha lane here sees]; simp [F32.number?, F32.decode, F32.signed])
    (fun s hs k hk => key ▸ narrow_k row.wf row.wave row.parts.2.1 row.k (by omega)
      (.inl (by have := row.few; unfold keyOf at sees; omega)) hs inner hk)
    (fun s hs k hk => here ▸ narrow_q row.wf row.wave row.sharedOk hs (by omega) hk)
    (by
      have each : ∀ s ∈ range 16, ∀ k ∈ range 8,
          (|K (first + keyOf a (lane / 32)) (8 * s + k)| + 2 ^ (-126 : ℤ)) *
            (|Q (32 * i + line) (8 * s + k)| + 2 ^ (-126 : ℤ)) ≤ ((6 + 1 / 10000) * (6 + 1 / 10000) : ℝ) := by
        intro s _ k _
        have tiny : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 10000 := by norm_num
        have := row.sizeK (first + keyOf a (lane / 32)) (8 * s + k)
        have := row.wave.sizeQ (32 * i + line) (8 * s + k)
        gcongr
      refine (sum_le_sum fun s hs => sum_le_sum (each s hs)).trans ?_
      norm_num)
    (by norm_num)
  refine ⟨r, number, ?_⟩
  beta_reduce at near
  rw [sum_narrowSteps 8 (fun c => K (first + keyOf a (lane / 32)) c * Q (32 * i + line) c) 16] at near
  norm_num at near ⊢
  exact near.trans (by norm_num)

/-- Products that start at `-∞` stay there. -/
theorem raw_hidden (hides : ChainHides (device target) 8) {a : ℕ} (ha : a < 32) {raw : Id}
    (kind : block.score a = .started raw) {lane : Fin 64} (here : lane.val % 32 = line)
    (unseen : ¬ keyOf a (lane / 32) < keys) : F32.decode (G.value env raw lane) = .inf true := by
  have small := row.wave.small
  have lineSmall := row.lineSmall
  have ok := List.all_eq_true.mp row.parts.2.2.1 a (List.mem_range.mpr ha)
  rw [kind] at ok
  rw [Graph.shortChain_sound row.wf env lane 16 _ ok]
  have inner : MfmaShape.m32x32x8.row (a % 16) lane < 32 := by
    simp only [MfmaShape.row, MfmaShape.side]
    omega
  have started : block.noneStarted (16 * (a / 16)) 16 = false := by
    rw [Block.noneStarted, List.all_eq_false]
    refine ⟨a % 16, List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    rw [Nat.div_add_mod, kind]
    exact Bool.false_ne_true
  exact hides 16
    (fun s => G.shortHalf env (two (nth block.kRegs (16 * (a / 16) + s))) (MfmaShape.m32x32x8.row (a % 16) lane))
    (fun s => G.shortHalf env (two (nth shared.qRegs s)) (lane % 32)) _ _ _ (row.starts a ha raw kind lane here unseen)
    (fun s hs k hk => ⟨narrow_k row.wf row.wave row.parts.2.1 row.k (by omega) (.inr started) hs inner hk,
      (row.sizeK _ _).trans (by norm_num)⟩)
    (fun s hs k hk => ⟨narrow_q row.wf row.wave row.sharedOk hs (by omega) hk,
      (row.wave.sizeQ _ _).trans (by norm_num)⟩)

/-- The weight in one half of a packed register. -/
theorem p_factor {S : ℕ → ℝ} {s k : ℕ} (hs : s < 8) (hk : k < 8) {m : ℚ} (best : Best S (· < first + keys) m)
    (weights : WeightsNear block G env S first keys line m) :
    ∃ x : ℝ, IsCode (G.shortHalf env (block.packed.getD s []) line k) x ∧
      |x - blockWeight S first keys m (8 * s + k)| ≤
        53 / 10000 * blockWeight S first keys m (8 * s + k) + 2 ^ (-125 : ℤ) := by
  have lineSmall := row.lineSmall
  have r : k % 4 / 2 < 2 := by omega
  have ok := row.parts.2.2.2.2.2
  unfold Block.narrowSumsOk at ok
  rw [Bool.and_eq_true] at ok
  have found := List.all_eq_true.mp (List.all_eq_true.mp ok.1 s (List.mem_range.mpr hs)) (k % 4 / 2)
    (List.mem_range.mpr r)
  set lane : Fin 64 := Fin.ofNat 64 (line + 32 * (k / 4)) with lane_eq
  have laneValue : lane.val = line + 32 * (k / 4) := short_lane lineSmall hk
  have here : lane.val % 32 = line := by omega
  have number {a : ℕ} (ha : a < 32) : F32.isNaN (G.value env (nth block.weights a) lane) = false := by
    obtain ⟨_, number, -⟩ := weights a ha lane here
    exact number_not_nan number
  obtain ⟨low, high⟩ := narrow_pack row.wf env target lane found (number (by omega)) (number (by omega))
  have code : G.shortHalf env (block.packed.getD s []) line k =
      F32.toBf16 target (G.value env (nth block.weights (4 * s + k % 4)) lane) := by
    unfold Graph.shortHalf
    rcases Nat.mod_two_eq_zero_or_one (k % 4) with even | odd
    · rw [show 4 * s + 2 * (k % 4 / 2) = 4 * s + k % 4 by omega] at low
      rw [even]
      exact low
    · rw [show 4 * s + 2 * (k % 4 / 2) + 1 = 4 * s + k % 4 by omega] at high
      rw [odd]
      exact high
  have found := weight_code (target := target) best weights (a := 4 * s + k % 4) (by omega) here
  rwa [show keyOf (4 * s + k % 4) (lane.val / 32) = 8 * s + k by unfold keyOf; omega, ← code] at found

/-- What the induction over the blocks needs. -/
theorem values (close : ChainCloseBy (device target) 8) (hides : ChainHides (device target) 8) :
    BlockRow target block G env (score Q K (32 * i + line)) V first keys line where
  wf := row.wf
  ok := row.parts.1
  lineSmall := row.lineSmall
  few := row.few
  full := row.full
  sizeS := score_size row.wave.sizeQ row.sizeK _
  sizeV := row.sizeV
  gates := row.gates
  closed _ ha _ kind _ here unseen := row.raw_hidden hides ha kind here unseen
  raw a ha id product lane here sees := by
    have ok := List.all_eq_true.mp row.parts.2.2.1 a (List.mem_range.mpr ha)
    rw [product] at ok
    obtain ⟨r, number, near⟩ := row.raw_value close ha ok here sees
    exact ⟨r, number, scaled_near near⟩
  topValue lane here := by
    have ok := row.parts.2.2.2.1
    unfold Block.narrowTopOk at ok
    split at ok
    · rename_i target' a b c found
      simp only [Bool.and_eq_true] at ok
      cases of_decide_eq_true ok.1
      cases Nat.eq_of_beq_eq_true ok.2.1
      cases Nat.eq_of_beq_eq_true ok.2.2.1
      refine ⟨_, _, _, by rw [Graph.value_of_get env row.wf found]; rfl, ?_⟩
      beta_reduce
      rw [crossOk_value row.wf row.wave ok.2.2.2 lane]
      rcases halves_of_row lane with ⟨own, other⟩ | ⟨own, other⟩
      · rw [other, ← own]
      · rw [other, ← own]
        exact .cons _ (.swap _ _ _)
    · cases ok
  massValue lane here := by
    have ok := row.parts.2.2.2.2.1
    unfold Block.narrowMassOk at ok
    split at ok
    · rename_i target' a b sum found
      simp only [Bool.and_eq_true] at ok
      obtain ⟨same, first', second, ok⟩ := ok
      cases of_decide_eq_true same
      cases Nat.eq_of_beq_eq_true first'
      cases Nat.eq_of_beq_eq_true second
      split at ok
      · rename_i target'' x y inner
        simp only [Bool.and_eq_true] at ok
        cases of_decide_eq_true ok.1
        cases Nat.eq_of_beq_eq_true ok.2.1
        refine ⟨G.value env block.ownMass lane, G.value env y lane, ?_, ?_⟩
        · rw [Graph.value_of_get env row.wf found]
          simp only [Op.eval, LaneOp.eval, List.map_cons, List.map_nil]
          rw [Graph.value_of_get env row.wf inner]
          rfl
        · rw [crossOk_value row.wf row.wave ok.2.2 lane]
          rcases halves_of_row lane with ⟨own, other⟩ | ⟨own, other⟩
          · exact .inl ⟨by rw [← own], by rw [other]⟩
          · exact .inr ⟨by rw [← own], by rw [other]⟩
      · cases ok
    · cases ok
  products n hn g hg m best weights lane here b start small := by
    have ok := row.parts.2.2.2.2.2
    unfold Block.narrowSumsOk at ok
    rw [Bool.and_eq_true] at ok
    have ok := List.all_eq_true.mp (List.all_eq_true.mp ok.2 n (List.mem_range.mpr hn)) g (List.mem_range.mpr hg)
    have rowEq : MfmaShape.m32x32x8.row g lane = 8 * (g / 4) + 4 * (lane.val / 32) + g % 4 := by
      simp only [MfmaShape.row, MfmaShape.side]
    rw [Graph.shortChain_sound row.wf env lane 8 _ ok, rowEq, here]
    choose! p code near using fun s (hs : s < 8) k (hk : k < 8) => row.p_factor hs hk best weights
    exact products_near close (steps := 8) (key := fun s k => 8 * s + k) (by norm_num)
      (fun f => sum_narrowSteps 8 f 8) row.keysSmall row.sizeV best
      (fun s hs k hk => narrow_v (V := fun key => V (first + key)) row.wf row.wave row.parts.2.1 row.v hn hs
        (by omega) hk) code near start small

end NarrowRow

end AMDGPU.Symbolic.Softmax
