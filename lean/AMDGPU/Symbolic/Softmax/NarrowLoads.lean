import AMDGPU.Symbolic.Softmax.NarrowTiles

/-!
The tiles of a gfx942 softmax come from loads of 16 bytes by 256 lanes. A load of queries or keys gives lane `l` of
wave `w` row `4 * w + l / 16` of 16 rows, and columns `8 * (l % 16)` to `8 * (l % 16) + 7`. Four loads of values
give it one row each out of every 4, and each stored word joins two of them. The checks compare the writers of all
words with these rules.
-/

noncomputable section

namespace AMDGPU.Symbolic.Softmax

open Reconstruct.Numerics

variable {tables : LdsTables} {G : Graph} {envs : Fin tables.waves → Env}

/-- Register `j` of load `k` in lane `lane` of wave `i` holds two neighbouring numbers. -/
def RowsLoaded {waves : ℕ} (G : Graph) (envs : Fin waves → Env) (count : ℕ) (words : ℕ → ℕ → Id) (rows : Rows) : Prop :=
  ∀ (i : Fin waves) (lane : Fin 64) (k j e : ℕ), k < count → j < 4 → e < 2 →
    IsCode ((G.value (envs i) (words k j) lane).extractLsb' (16 * e) 16)
      (rows (16 * k + (4 * i + lane / 16)) (8 * (lane % 16) + 2 * j + e))

/-- The same for the loads of values, whose rows are 4 apart. -/
def ValuesLoaded {waves : ℕ} (G : Graph) (envs : Fin waves → Env) (words : ℕ → ℕ → Id) (rows : Rows) : Prop :=
  ∀ (i : Fin waves) (lane : Fin 64) (k j e : ℕ), k < 4 → j < 4 → e < 2 →
    IsCode ((G.value (envs i) (words k j) lane).extractLsb' (16 * e) 16)
      (rows (4 * (4 * i + lane / 16) + k) (8 * (lane % 16) + 2 * j + e))

/-- The writer is lane `lane` of wave `wave`. -/
def writtenBy (site : Site) (wave lane : ℕ) : Bool := site.wave.beq wave && site.lane.beq lane

/-- Each word of a tile by rows is the register that was loaded. -/
def rowsWritten (tables : LdsTables) (interval count : ℕ) (words : ℕ → ℕ → Id) : Bool :=
  (List.range (16 * count)).all fun row => (List.range 64).all fun half =>
    let site := tables.writer interval (tileWord rowPlace row (2 * half))
    writtenBy site (row % 16 / 4) (16 * (row % 4) + half / 4) && site.id.beq (words (row / 16) (half % 4))

/-- Each word of the transposed values joins a key with the next one. -/
def valuesWritten (tables : LdsTables) (G : Graph) (interval : ℕ) (words : ℕ → ℕ → Id) : Bool :=
  (List.range 128).all fun column => (List.range 32).all fun pair =>
    let site := tables.writer interval (tileWord columnPlace column (2 * pair))
    writtenBy site (pair / 8) (16 * (pair / 2 % 4) + column / 8) &&
      sideOk G (column % 2) (words (2 * (pair % 2) + 1) (column % 8 / 2)) (words (2 * (pair % 2)) (column % 8 / 2)) site.id

theorem written_value (four : tables.waves = 4) {site : Site} {wave lane : ℕ} (by_ : writtenBy site wave lane = true)
    (small : wave < 4) : ∃ inside : wave < tables.waves,
      site.value G envs = G.value (envs ⟨wave, inside⟩) site.id (Fin.ofNat 64 lane) := by
  rw [writtenBy, Bool.and_eq_true] at by_
  refine ⟨by omega, ?_⟩
  obtain ⟨wave', lane', offset, delta, id⟩ := site
  cases Nat.eq_of_beq_eq_true by_.1
  cases Nat.eq_of_beq_eq_true by_.2
  exact dite_eq_left (by omega)

/-- Loaded queries or keys become a tile by rows. -/
theorem rows_written (four : tables.waves = 4) {interval count : ℕ} {words : ℕ → ℕ → Id} {rows : Rows}
    (ok : rowsWritten tables interval count words = true) (loaded : RowsLoaded G envs count words rows) :
    TileWritten tables interval G envs rowPlace (16 * count) 128 rows := by
  intro row rowSmall column columnSmall
  have here := List.all_eq_true.mp (List.all_eq_true.mp ok row (List.mem_range.mpr rowSmall)) (column / 2)
    (List.mem_range.mpr (by omega))
  have same : tileWord rowPlace row (2 * (column / 2)) = tileWord rowPlace row column := by
    unfold tileWord
    rw [show 2 * (column / 2) / 4 = column / 4 by omega, show 2 * (column / 2) % 4 / 2 = column % 4 / 2 by omega]
  dsimp only at here
  rw [same, Bool.and_eq_true] at here
  obtain ⟨inside, value⟩ := written_value (G := G) (envs := envs) four here.1 (by omega)
  rw [value, Nat.eq_of_beq_eq_true here.2]
  have lane : (Fin.ofNat 64 (16 * (row % 4) + column / 2 / 4)).val = 16 * (row % 4) + column / 2 / 4 :=
    Nat.mod_eq_of_lt (by omega)
  have there := loaded ⟨row % 16 / 4, inside⟩ (Fin.ofNat 64 (16 * (row % 4) + column / 2 / 4)) (row / 16) (column / 2 % 4)
    (column % 2) (by omega) (by omega) (by omega)
  rw [lane, show 16 * (row / 16) + (4 * (row % 16 / 4) + (16 * (row % 4) + column / 2 / 4) / 16) = row by omega,
    show 8 * ((16 * (row % 4) + column / 2 / 4) % 16) + 2 * (column / 2 % 4) + column % 2 = column by omega] at there
  exact there

/-- Loaded values become a tile by columns. -/
theorem values_written (wf : G.Wf) (four : tables.waves = 4) {interval : ℕ} {words : ℕ → ℕ → Id} {rows : Rows}
    (ok : valuesWritten tables G interval words = true) (loaded : ValuesLoaded G envs words rows) :
    TileWritten tables interval G envs columnPlace 128 64 fun column key => rows key column := by
  intro column columnSmall key keySmall
  have here := List.all_eq_true.mp (List.all_eq_true.mp ok column (List.mem_range.mpr columnSmall)) (key / 2)
    (List.mem_range.mpr (by omega))
  have same : tileWord columnPlace column (2 * (key / 2)) = tileWord columnPlace column key := by
    unfold tileWord
    rw [show 2 * (key / 2) / 4 = key / 4 by omega, show 2 * (key / 2) % 4 / 2 = key % 4 / 2 by omega]
  dsimp only at here
  rw [same, Bool.and_eq_true] at here
  obtain ⟨inside, value⟩ := written_value (G := G) (envs := envs) four here.1 (by omega)
  rw [value]
  beta_reduce
  generalize (tables.writer interval (tileWord columnPlace column key)).id = id at here ⊢
  have lane : (Fin.ofNat 64 (16 * (key / 2 / 2 % 4) + column / 8)).val = 16 * (key / 2 / 2 % 4) + column / 8 :=
    Nat.mod_eq_of_lt (by omega)
  have there (s : ℕ) (hs : s < 2) := loaded ⟨key / 2 / 8, inside⟩ (Fin.ofNat 64 (16 * (key / 2 / 2 % 4) + column / 8))
    (2 * (key / 2 % 2) + s) (column % 8 / 2) (column % 2) (by omega) (by omega) (by omega)
  have place (s : ℕ) : 4 * (4 * (key / 2 / 8) + (16 * (key / 2 / 2 % 4) + column / 8) / 16) + (2 * (key / 2 % 2) + s) =
      2 * (key / 2) + s := by omega
  simp only [lane, place, show 8 * ((16 * (key / 2 / 2 % 4) + column / 8) % 16) + 2 * (column % 8 / 2) + column % 2 =
    column by omega] at there
  have two : column % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨low, high⟩ := side_value wf (envs ⟨key / 2 / 8, inside⟩) two here.2
    (Fin.ofNat 64 (16 * (key / 2 / 2 % 4) + column / 8)) (there 0 (by decide)) (there 1 (by decide))
  rcases Nat.mod_two_eq_zero_or_one key with even | odd
  · rw [even, Nat.mul_zero]
    rw [show 2 * (key / 2) + 0 = key by omega] at low
    exact low
  · rw [odd, Nat.mul_one]
    rw [show 2 * (key / 2) + 1 = key by omega] at high
    exact high

end AMDGPU.Symbolic.Softmax
