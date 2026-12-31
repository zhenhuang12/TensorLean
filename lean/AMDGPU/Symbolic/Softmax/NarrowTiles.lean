import AMDGPU.Symbolic.MetaTheory.LdsTables
import AMDGPU.Symbolic.Softmax.NarrowLoop

/-!
From the tables of the stores to the tiles that `NarrowRow` reads. `LdsTables.Before` names the writer of each word.
If the writers of a tile hold its numbers, LDS holds the tile in the next interval. These facts do not depend on the
intervals in which two lanes store the same word, so they may be used to show that those stores agree.
-/

noncomputable section

namespace AMDGPU.Symbolic.Softmax

open Reconstruct.Numerics

variable {Group : Type} {tables : LdsTables} {G : Graph} {events : List Event} {launch : Launch Group tables.waves}
  {access : Access} {g : Group}

/-- The word with numbers `column` and its neighbour of a row. -/
def tileWord (place : ℕ → ℕ → ℕ) (row column : ℕ) : ℕ := place row (column / 4) / 4 + column % 4 / 2

/-- The words of the tile lie in the part of LDS that the interval stores. -/
def tileInside (tables : LdsTables) (interval : ℕ) (place : ℕ → ℕ → ℕ) (rows columns : ℕ) : Prop :=
  ∀ row < rows, ∀ column < columns, 4 ∣ place row (column / 4) ∧ tileWord place row column < tables.words interval

/-- What the four waves hold when they store the tile. -/
def TileWritten (tables : LdsTables) (interval : ℕ) (G : Graph) (envs : Fin tables.waves → Env) (place : ℕ → ℕ → ℕ)
    (rows columns : ℕ) (tile : Rows) : Prop :=
  ∀ row < rows, ∀ column < columns,
    IsCode (((tables.writer interval (tileWord place row column)).value G envs).extractLsb' (16 * (column % 2)) 16)
      (tile row column)

theorem stored_of_before (before : tables.Before G events launch access g) {interval rows columns : ℕ}
    {place : ℕ → ℕ → ℕ} {tile : Rows} (listed : interval ∈ tables.storing)
    (fixed : tables.swapped.contains interval = false) (inside : tileInside tables interval place rows columns)
    (written : TileWritten tables interval G (storedEnv launch G events g) place rows columns tile)
    (i : Fin tables.waves) :
    Stored ((storedEnv launch G events g i).lds (interval + 1)) place rows columns tile := by
  intro row column rowSmall columnSmall
  obtain ⟨aligned, small⟩ := inside row rowSmall column columnSmall
  have stored := before.stored interval listed fixed _ small
  have address : place row (column / 4) + 4 * (column % 4 / 2) = 4 * tileWord place row column := by
    unfold tileWord
    omega
  rw [address]
  change IsCode (((ldsAt launch.global G events (launch.regs g) (launch.lds g) (interval + 1)).read _).extractLsb' _ _) _
  rw [stored]
  exact written row rowSmall column columnSmall

/-- The tiles of 128 rows and those of 64 rows by rows, and the values by columns, are aligned and have no gap. -/
theorem rowPlace_inside {interval rows : ℕ} (size : 64 * rows ≤ tables.words interval) :
    tileInside tables interval rowPlace rows 128 := by
  intro row rowSmall column columnSmall
  have block : (column / 4) ^^^ (row % 16) < 32 :=
    Nat.xor_lt_two_pow (n := 5) (show column / 4 < 32 by omega) (by omega)
  unfold tileWord rowPlace
  omega

theorem columnPlace_inside {interval columns : ℕ} (few : columns ≤ 256) (size : 32 * columns ≤ tables.words interval) :
    tileInside tables interval columnPlace columns 64 := by
  intro column columnSmall key keySmall
  have block : (key / 4) ^^^ ((column % 16) ^^^ (column / 16)) < 16 :=
    Nat.xor_lt_two_pow (n := 4) (show key / 4 < 16 by omega)
      (Nat.xor_lt_two_pow (n := 4) (show column % 16 < 16 by omega) (show column / 16 < 16 by omega))
  unfold tileWord columnPlace
  omega

/-! ### The software transposition of the values -/

/-- The selector of `V_PERM_B32` that joins half `e` of two words. -/
def sideSelect (e : ℕ) : ℕ := if e = 0 then 0x05040100 else 0x07060302

theorem perm_side (high low : Word) {e : ℕ} (two : e < 2) :
    (perm high low (BitVec.ofNat 32 (sideSelect e))).extractLsb' 0 16 = low.extractLsb' (16 * e) 16 ∧
      (perm high low (BitVec.ofNat 32 (sideSelect e))).extractLsb' 16 16 = high.extractLsb' (16 * e) 16 := by
  interval_cases e <;> constructor <;> ext bit small <;>
    simp [perm, permByte, sideSelect, BitVec.getElem_append, BitVec.getLsbD_append] <;> grind

/-- A word with half `e` of `low` below half `e` of `high`. -/
def sideOk (G : Graph) (e : ℕ) (high low id : Id) : Bool :=
  G.matches (.app3 (.lanes (.vop3 .perm)) (.ref high) (.ref low) (.app0 (.const (sideSelect e)))) id

/-- Two keys of one column, from the loads of their rows. -/
theorem side_value (wf : G.Wf) (env : Env) {e : ℕ} (two : e < 2) {high low id : Id} (ok : sideOk G e high low id = true)
    (lane : Fin 64) {x y : ℝ} (first : IsCode ((G.value env low lane).extractLsb' (16 * e) 16) x)
    (second : IsCode ((G.value env high lane).extractLsb' (16 * e) 16) y) :
    IsCode ((G.value env id lane).extractLsb' 0 16) x ∧ IsCode ((G.value env id lane).extractLsb' 16 16) y := by
  have value := congrFun (Graph.matches_sound wf env _ _ ok) lane
  simp only [Term.eval, Op.eval, LaneOp.eval, VOp3.eval, List.map_cons, List.map_nil] at value
  obtain ⟨below, above⟩ := perm_side (G.value env high lane) (G.value env low lane) two
  rw [value, below, above]
  exact ⟨first, second⟩

/-- The stores of an interval in which lanes exchange the order of their operands agree, once every row of every wave
has its tiles. Nothing about the calculated values is left as a premise. -/
theorem facts_of_rows {target : AMDGPU.Target} {bounds : List ℕ} {atoms : ℕ → Word} {loop : NarrowLoop} (wf : G.Wf)
    (time : timely G bounds events = true) (ok : tables.check G events = true) (size : access.ldsBytes = tables.bytes)
    (known : ∀ i : Fin tables.waves, (tables.known i).Holds atoms (storedEnv launch G events g i))
    (aligned : AlignedDot (device target)) (accurate : Approximate (device target))
    (numbers : loop.numbersOk G tables.numbers = true)
    (holds : ∀ i : Fin tables.waves, ∀ line < 32, ∃ Q K V sees,
      loop.Holds target G (storedEnv launch G events g i) i Q K V sees line) :
    tables.Facts G events launch access g :=
  LdsTables.check_sound_given wf time ok launch size known fun i =>
    loop.numbers_sound (chainCloseBy_of_aligned aligned (by simp)) (chainHides_of_aligned aligned (by simp)) accurate
      numbers (holds i)

end AMDGPU.Symbolic.Softmax
