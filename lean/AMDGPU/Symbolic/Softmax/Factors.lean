import AMDGPU.Reconstruct.Numerics.Gemm
import AMDGPU.Reconstruct.Numerics.Widening
import AMDGPU.Symbolic.Softmax.Block

/-!
The factors of the matrix products of a block. LDS holds tiles of queries, keys and values in the layouts of
`Tiles`, and the registers of each product are the elements that the source multiplies.
-/

noncomputable section

namespace AMDGPU.Symbolic.Softmax

open Tiles Reconstruct.Numerics

/-- The elements of a tensor, by row and column. -/
abbrev Rows := ℕ → ℕ → ℝ

/-- LDS holds the first `count` rows of 128 numbers. Each row has 256 bytes, in blocks of `2 * size` bytes whose
order depends on the row. -/
def Holds (lds : Memory) (count size : ℕ) (tile : Rows) : Prop :=
  ∀ row column : ℕ, row < count → column < 128 →
    IsCode ((lds.read (256 * row + 2 * size * ((column / size) ^^^ (row % 16)) + 4 * (column % size / 2))).extractLsb'
      (16 * (column % 2)) 16) (tile row column)

/-- What wave `i` works with: rows of queries from LDS, and the numbers of the address nodes. -/
structure Wave (shared : Shared) (G : Graph) (env : Env) (i : ℕ) (Q : Rows) : Prop where
  start : env.start = 0
  small : i < 4
  place : ∀ (lane : Fin 64), ∀ entry ∈ places shared.lds, (G.value env entry.1 lane).toNat = entry.2 i lane
  own : shared.lds.own.length = 8
  common : ∀ k, (shared.lds.group k).common.length = 8
  q : Holds (env.lds shared.qInterval) 128 8 Q
  sizeQ : ∀ r c, |Q r c| ≤ 6

variable {G : Graph} {env : Env} {i : ℕ} {Q K V : Rows} {shared : Shared}

theorem readsLds_value (wf : G.Wf) (start : env.start = 0) {interval delta : ℕ} {place id : Id}
    (ok : readsLds G interval delta place id = true) (lane : Fin 64) :
    G.value env id lane = (env.lds interval).read ((G.value env place lane).toNat + delta) := by
  unfold readsLds at ok
  split at ok
  · rename_i found
    simp only [Bool.and_eq_true] at ok
    cases Nat.eq_of_beq_eq_true ok.1
    cases Nat.eq_of_beq_eq_true ok.2.1
    cases Nat.eq_of_beq_eq_true ok.2.2
    rw [Graph.value_of_get env wf found]
    simp only [List.map_cons, List.map_nil, Op.eval, start, Nat.zero_add]
  · cases ok

theorem four_get (first : Id) {r : ℕ} (small : r < 4) : (four first).getD r 0 = first + r := by
  interval_cases r <;> rfl

theorem lane_of {line k : ℕ} (small : line < 32) (deep : k < 16) :
    (Fin.ofNat 64 (line + 32 * (k / 8))).val = line + 32 * (k / 8) := Nat.mod_eq_of_lt (by omega)

theorem mem_nth {list : List Id} {s : ℕ} (small : s < list.length) : (nth list s, s) ∈ list.zipIdx := by
  rw [List.mem_zipIdx_iff_getElem?, nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem small]
  rfl

theorem Wave.own_place (wave : Wave shared G env i Q) {s : ℕ} (small : s < 8) (lane : Fin 64) :
    (G.value env (nth shared.lds.own s) lane).toNat = readPlace s i lane :=
  wave.place lane (nth shared.lds.own s, readPlace s)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨_, mem_nth (wave.own ▸ small), rfl⟩)))))

theorem Wave.common_place (wave : Wave shared G env i Q) (group : ℕ) {s : ℕ} (small : s < 8) (lane : Fin 64) :
    (G.value env (nth (shared.lds.group group).common s) lane).toNat = readPlace s 0 lane :=
  wave.place lane (nth (shared.lds.group group).common s, fun _ => readPlace s 0)
    (group_places _ group (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨_, mem_nth (wave.common group ▸ small), rfl⟩)))))

theorem q_factor (wf : G.Wf) (wave : Wave shared G env i Q) (ok : shared.ok G = true) {s line k : ℕ} (hs : s < 8)
    (hline : line < 32) (hk : k < 16) :
    IsCode (G.half env (four (nth shared.qRegs s)) line k) (Q (32 * i + line) (16 * s + k)) := by
  have small := wave.small
  have r : k % 8 / 2 < 4 := by omega
  have reads := readsLds_value wf wave.start (List.all_eq_true.mp (List.all_eq_true.mp ok s (List.mem_range.mpr hs))
    (k % 8 / 2) (List.mem_range.mpr r)) (Fin.ofNat 64 (line + 32 * (k / 8)))
  have address := wave.own_place hs (Fin.ofNat 64 (line + 32 * (k / 8)))
  rw [lane_of hline hk] at address
  unfold Graph.half
  rw [four_get _ r, reads, address]
  have there := wave.q (32 * i + line) (16 * s + k) (by omega) (by omega)
  rw [show (16 * s + k) / 8 = 2 * s + k / 8 by omega, show (16 * s + k) % 8 = k % 8 by omega,
    show (16 * s + k) % 2 = k % 8 % 2 by omega] at there
  unfold readPlace swizzled
  rw [show (line + 32 * (k / 8)) % 32 = line by omega, show (line + 32 * (k / 8)) / 32 = k / 8 by omega]
  exact there

variable {target : AMDGPU.Target} {block : Block}

theorem k_factor (wf : G.Wf) (wave : Wave shared G env i Q) (ok : block.readsOk target G shared = true)
    (tile : Holds (env.lds block.kInterval) block.size 8 K) {n s line k : ℕ} (hn : n < block.groups)
    (seen : 32 * n < block.keys) (hs : s < 8) (hline : line < 32) (hk : k < 16) :
    IsCode (G.half env (four (nth block.kRegs (8 * n + s))) line k) (K (32 * n + line) (16 * s + k)) := by
  have r : k % 8 / 2 < 4 := by omega
  have listed := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 n
    (List.mem_range.mpr hn))).resolve_left fun above => Nat.not_le_of_lt seen (Nat.le_of_ble_eq_true above)
  have reads := readsLds_value wf wave.start (List.all_eq_true.mp (List.all_eq_true.mp listed s
    (List.mem_range.mpr hs)) (k % 8 / 2) (List.mem_range.mpr r)) (Fin.ofNat 64 (line + 32 * (k / 8)))
  have address := wave.common_place block.addresses hs (Fin.ofNat 64 (line + 32 * (k / 8)))
  rw [lane_of hline hk] at address
  unfold Graph.half
  rw [four_get _ r, reads, address]
  have there := tile (32 * n + line) (16 * s + k) (by unfold Block.size; omega) (by omega)
  rw [show (16 * s + k) / 8 = 2 * s + k / 8 by omega, show (16 * s + k) % 8 = k % 8 by omega,
    show (16 * s + k) % 2 = k % 8 % 2 by omega, show (32 * n + line) % 16 = line % 16 by omega] at there
  unfold readPlace swizzled
  rw [show (line + 32 * (k / 8)) % 32 = line by omega, show (line + 32 * (k / 8)) / 32 = k / 8 by omega]
  rw [show 256 * (32 * 0 + line) + 16 * ((2 * s + k / 8) ^^^ ((32 * 0 + line) % 16)) + (8192 * n + 4 * (k % 8 / 2)) =
    256 * (32 * n + line) + 2 * 8 * ((2 * s + k / 8) ^^^ (line % 16)) + 4 * (k % 8 / 2) by
      rw [show 32 * 0 + line = line by omega]; omega]
  exact there

/-! ### Values, which are read transposed -/

/-- The key of product `k` of a step. -/
def stepKey (s k : ℕ) : ℕ := 16 * s + 8 * (k % 8 / 4) + 4 * (k / 8) + k % 4

theorem stepKey_eq {s k : ℕ} (hk : k < 16) : stepKey s k = keyOf (8 * s + k % 8) (k / 8) := by
  unfold stepKey keyOf
  omega

theorem block_xor : ∀ n < 4, ∀ b < 8, ∀ p < 2, ∀ u < 8,
    (8 * n + b) ^^^ (8 * p + u) = 16 * (n / 2) + 8 * ((n + p) % 2) + (b ^^^ u) := by decide +kernel

/-- One half of a transposed load is one item of a lane. -/
theorem transposed_half (transpose : BlockTranspose (device target)) (memory : Memory) (addresses : Lanes ℕ)
    (lane : Fin 64) {r e : ℕ} (hr : r < 2) (he : e < 2) :
    ((Pending.transposed memory addresses (device target).transpose16 (decide (r = 1)))[lane]).extractLsb' (16 * e) 16 =
      Pending.item memory addresses[(transposedItem lane (Fin.ofNat 4 (2 * r + e))).1]
        (transposedItem lane (Fin.ofNat 4 (2 * r + e))).2 := by
  have h := transpose lane
  interval_cases r <;> interval_cases e <;>
    simp only [Pending.transposed, Pending.transposedFrom, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, h] <;>
    first
      | exact low_append _ _
      | exact high_append _ _

theorem item_word (memory : Memory) (address : ℕ) {c : ℕ} (small : c < 4) :
    Pending.item memory address (Fin.ofNat 4 c) = (memory.read (address + 4 * (c / 2))).extractLsb' (16 * (c % 2)) 16 := by
  unfold Pending.item
  rw [show (Fin.ofNat 4 c).val = c from Nat.mod_eq_of_lt small]

theorem v_factor (wf : G.Wf) (wave : Wave shared G env i Q) (transpose : BlockTranspose (device target))
    (ok : block.readsOk target G shared = true) (tile : Holds (env.lds block.vInterval) block.size 4 V) {n s line k : ℕ}
    (hn : n < 4) (hs : s < 2 * block.groups) (hline : line < 32) (hk : k < 16) :
    IsCode (G.half env (block.vRegs.getD (2 * block.groups * n + s) []) line k) (V (stepKey s k) (32 * n + line)) := by
  have r : k % 8 / 2 < 4 := by omega
  have found := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp ok).2 n (List.mem_range.mpr hn)) s (List.mem_range.mpr hs)) (k % 8 / 2)
      (List.mem_range.mpr r))
  unfold Graph.half
  rw [Graph.value_of_get env wf found]
  simp only [List.map_cons, List.map_nil, Op.eval, wave.start, Nat.zero_add]
  rw [transposed_half transpose _ _ _ (by omega) (by omega)]
  set lane : Fin 64 := Fin.ofNat 64 (line + 32 * (k / 8)) with lane_eq
  have laneValue : lane.val = line + 32 * (k / 8) := lane_of hline hk
  have index : (Fin.ofNat 4 (2 * (k % 8 / 2 % 2) + k % 8 % 2)).val = k % 4 := by simp; omega
  have source : (transposedItem lane (Fin.ofNat 4 (2 * (k % 8 / 2 % 2) + k % 8 % 2))).1.val =
      line / 16 * 16 + 32 * (k / 8) + line % 16 / 4 + 4 * (k % 4) := by
    simp only [transposedItem, index, laneValue]
    change (_ : ℕ) % 64 = _
    omega
  have column : (transposedItem lane (Fin.ofNat 4 (2 * (k % 8 / 2 % 2) + k % 8 % 2))).2 = Fin.ofNat 4 (line % 4) := by
    simp only [transposedItem, laneValue]
    exact Fin.ext (by simp; omega)
  have address := wave.place (transposedItem lane (Fin.ofNat 4 (2 * (k % 8 / 2 % 2) + k % 8 % 2))).1
    ((shared.lds.group block.addresses).transposed, fun _ lane => swizzled8 (lane % 16 / 4 + 4 * (lane / 32)) (lane % 4 + 4 * (lane / 16 % 2)))
    (group_places _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
  rw [address, column, item_word _ _ (by omega), source]
  have there := tile (stepKey s k) (32 * n + line) (by unfold stepKey Block.size; omega) (by omega)
  have row : stepKey s k % 16 = 8 * (k % 8 / 4) + (4 * (k / 8) + k % 4) := by unfold stepKey; omega
  rw [show (32 * n + line) / 4 = 8 * n + line / 4 by omega, row, block_xor n hn _ (by omega) _ (by omega) _ (by omega),
    show (32 * n + line) % 4 = line % 4 by omega, show (32 * n + line) % 2 = line % 4 % 2 by omega] at there
  unfold swizzled8
  dsimp only
  rw [show (line / 16 * 16 + 32 * (k / 8) + line % 16 / 4 + 4 * (k % 4)) % 16 / 4 +
      4 * ((line / 16 * 16 + 32 * (k / 8) + line % 16 / 4 + 4 * (k % 4)) / 32) = 4 * (k / 8) + k % 4 by omega,
    show (line / 16 * 16 + 32 * (k / 8) + line % 16 / 4 + 4 * (k % 4)) % 4 +
      4 * ((line / 16 * 16 + 32 * (k / 8) + line % 16 / 4 + 4 * (k % 4)) / 16 % 2) = line / 4 by omega,
    show (4 * (k / 8) + k % 4) % 16 = 4 * (k / 8) + k % 4 by omega,
    show 256 * (4 * (k / 8) + k % 4) + 8 * (line / 4 ^^^ (4 * (k / 8) + k % 4)) + valueDelta n s (k % 8 / 2 / 2) +
        4 * (line % 4 / 2) = 256 * stepKey s k + 2 * 4 * (16 * (n / 2) + 8 * ((n + k % 8 / 4) % 2) +
          (line / 4 ^^^ (4 * (k / 8) + k % 4))) + 4 * (line % 4 / 2) by
      unfold valueDelta stepKey
      rw [show k % 8 / 2 / 2 = k % 8 / 4 by omega]
      omega]
  exact there

end AMDGPU.Symbolic.Softmax
