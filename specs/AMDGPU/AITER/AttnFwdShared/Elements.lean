import AMDGPU.Symbolic.Softmax.Result
import AMDGPU.Symbolic.TileTables
import AMDGPU.AITER.AttnFwdShared.Memory

/-!
What LDS holds after each tile is loaded, for every number of blocks. A row that the tensor does not have is
loaded from outside of the buffer, so it holds zeros, and the last block needs no rule of its own.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwdShared

open Symbolic Lowering AMDGPU.AITER.AttnFwd Run Tiles
open Symbolic.Softmax (Rows Holds)

set_option maxRecDepth 1000000

/-- How a run whose tiles are laid out as in `Tiles` uses LDS. -/
structure TileUse where
  nodes : Tiles.Nodes
  exchanges : List (Nat × Tiles.Exchange)

def TileUse.tables (use : TileUse) (tile : Nat) : LdsTables := Tiles.tables (bare tile) use.nodes use.exchanges

/-! ### Checks -/

namespace Run

/-- Word `4 * j` of load `k` is node `words[k] + j`, and the load has the offset of load `first + k` of the
tensor whose pointer is in registers `index` and `index + 1`. -/
def wordsOk (run : Run) (index first : Nat) (offsets words : List Id) : Bool :=
  (List.range words.length).all fun k => (first + k).blt offsets.length && (List.range 4).all fun j =>
    match run.graph.get (nth words k + j) with
    | some ⟨.readBuffer false delta, [low, high, offset, records]⟩ => delta.beq (4 * j) &&
        (offset.beq (nth offsets (first + k)) && (run.graph.isSgpr index low &&
          (isMasked run.graph (index + 1) high && isRecords run.graph records)))
    | _ => false

/-- The interval before `interval` stores rows from load `first` on. -/
def rowsAt (run : Run) (use : TileUse) (interval count index first : Nat) (offsets : List Id) : Bool :=
  (use.exchanges.map Prod.fst).contains (interval - 1) && ((1).ble interval &&
    match exchangeIn use.exchanges (interval - 1) with
    | .rows words => words.length.beq count && run.wordsOk index first offsets words
    | _ => false)

def valuesAt (run : Run) (use : TileUse) (interval count index first : Nat) (offsets : List Id) : Bool :=
  (use.exchanges.map Prod.fst).contains (interval - 1) && ((1).ble interval &&
    match exchangeIn use.exchanges (interval - 1) with
    | .values words _ => words.length.beq count && run.wordsOk index first offsets words
    | _ => false)

end Run

/-! ### Loaded words -/

attribute [local irreducible] cell lseCell stride pointer

/-- The rows of a tensor from row `first` on. The rows behind its end are zero. -/
def rowsFrom {limit : ℕ} (elements : Fin limit → Fin 128 → ℝ) (first : ℕ) : Rows := fun row column =>
  if small : first + row < limit ∧ column < 128 then elements ⟨first + row, small.1⟩ ⟨column, small.2⟩ else 0

theorem rowsFrom_shift {limit : ℕ} (elements : Fin limit → Fin 128 → ℝ) (first skip row column : ℕ) :
    rowsFrom elements (first + skip) row column = rowsFrom elements first (skip + row) column := by
  simp only [rowsFrom, Nat.add_assoc]

theorem holds_half {memory : Memory} {byte : ℕ} {address : ℤ} {value : ℝ} {e : ℕ} (two : e < 2)
    (holds : HoldsBf16 memory address value) (same : address = (byte + 2 * e : ℕ)) :
    IsCode ((memory.read byte).extractLsb' (16 * e) 16) value := by
  obtain ⟨-, code, read, number⟩ := holds
  rw [same, Int.toNat_natCast, loadNat_half _ _ two] at read
  obtain ⟨q, rfl⟩ : ∃ q : ℚ, code = ExtReal.ofReal q := by
    cases code with
    | none => cases number
    | some code => cases code with
      | top => cases WithBot.coe_injective number
      | coe q => exact ⟨q, rfl⟩
  exact ⟨q, (floatValue_half _ _).mp read, WithTop.coe_injective (WithBot.coe_injective number)⟩

theorem zero_half {e : ℕ} (two : e < 2) : IsCode ((0 : Word).extractLsb' (16 * e) 16) 0 :=
  ⟨0, by interval_cases e <;> simp [F32.number?, F32.ofBf16, F32.decode, F32.signed], Rat.cast_zero⟩

variable {L : Dispatch} {before : Memory} {heads B x y z limit : ℕ} {env : Env} {run : Run}

/-- Half `e` of word `j` of load `k` is an element of the tensor, whose row `place` names. -/
theorem loaded_at {k0 oz oh om head rows batch first start : ℕ} {offsets words : List Id} {place : ℕ → ℕ → ℕ → ℕ}
    {elements : Fin limit → Fin 128 → ℝ} (wf : run.graph.Wf)
    (t : Tensor L heads B limit z (4 * k0) oz oh om head rows batch) {group i : ℕ} (ready : Ready L before group y z i env)
    (inside : z < B) (zSmall : z < 2 ^ 32) (among : x < heads) (k0Small : k0 + 1 < 14)
    (listed : ∀ (k id : ℕ), offsets[k]? = some id → ∀ lane : Fin 64,
      run.graph.value env id lane = (loadForm place limit first head rows batch x k i lane).value (atoms L z))
    (ok : run.wordsOk (2 + k0) start offsets words = true)
    (holds : ∀ (r : Fin limit) (c : Fin 128), HoldsBf16 before (cell L (4 * k0) oz oh om z r x c) (elements r c))
    {k j e : ℕ} (kSmall : k < words.length) (jSmall : j < 4) (eSmall : e < 2) (lane : Fin 64) :
    IsCode ((run.graph.value env (nth words k + j) lane).extractLsb' (16 * e) 16)
      (rowsFrom elements first (place (start + k) i lane) (8 * (lane % 16) + 2 * j + e)) := by
  have here := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok k (List.mem_range.mpr kSmall))
  have found := List.getElem?_eq_getElem (blt_iff.mp here.1)
  have here := List.all_eq_true.mp here.2 j (List.mem_range.mpr jSmall)
  split at here
  · rename_i delta low high offset records there
    simp only [Bool.and_eq_true] at here
    obtain ⟨sameDelta, sameOffset, lowOk, highOk, limited⟩ := here
    cases Nat.eq_of_beq_eq_true sameDelta
    have sameOffset : offset = offsets[start + k]'(blt_iff.mp (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp ok k (List.mem_range.mpr kSmall))).1) := by
      refine (Nat.eq_of_beq_eq_true sameOffset).trans ?_
      change offsets.getD (start + k) 0 = _
      rw [List.getD_eq_getElem?_getD, found]
      rfl
    have form := listed (start + k) offset (by rw [found, sameOffset]) lane
    rw [Graph.value_of_get env wf there]
    simp only [List.map_cons, List.map_nil, Op.eval, Env.globalAt, Bool.false_eq_true, ite_false, ready.global]
    unfold loadForm at form
    dsimp only at form
    by_cases row : first + place (start + k) i lane < limit
    · rw [ite_eq_left (blt_iff.mpr row)] at form
      obtain ⟨byte, at_, address, -⟩ := t.byte (j := j) (column := 8 * (lane.val % 16)) wf inside zSmall among row (by omega) (by omega)
        (base_value wf ready k0Small t.low lowOk highOk lane) limited form
      rw [Symbolic.Address.byte?] at at_
      split at at_
      · rename_i below
        cases at_
        rw [ite_eq_left below]
        have small : first + place (start + k) i lane < limit ∧
          8 * (lane.val % 16) + 2 * j + e < 128 := by omega
        rw [rowsFrom, dite_eq_left small]
        refine holds_half eSmall (holds _ _) ?_
        rw [Nat.cast_add (R := ℤ) _ (2 * e), address]
        dsimp only
        unfold cell
        push_cast
        ring
      · cases at_
    · rw [ite_eq_right (fun h => row (blt_iff.mp h))] at form
      have above : ¬(run.graph.value env offset lane).toNat + 4 * j < (run.graph.value env records lane).toNat := by
        rw [isRecords_value wf limited, form, outside_value]
        omega
      rw [ite_eq_right above, rowsFrom, dite_eq_right (by omega)]
      exact zero_half eSmall
  · cases here

/-- Half `e` of word `j` of load `k` is an element of the tensor. -/
theorem loaded_half {k0 oz oh om head rows batch first start : ℕ} {offsets words : List Id}
    {elements : Fin limit → Fin 128 → ℝ} (wf : run.graph.Wf)
    (t : Tensor L heads B limit z (4 * k0) oz oh om head rows batch) {group i : ℕ} (ready : Ready L before group y z i env)
    (inside : z < B) (zSmall : z < 2 ^ 32) (among : x < heads) (k0Small : k0 + 1 < 14)
    (listed : ∀ (k id : ℕ), offsets[k]? = some id → ∀ lane : Fin 64,
      run.graph.value env id lane = (loadForm stacked limit first head rows batch x k i lane).value (atoms L z))
    (ok : run.wordsOk (2 + k0) start offsets words = true)
    (holds : ∀ (r : Fin limit) (c : Fin 128), HoldsBf16 before (cell L (4 * k0) oz oh om z r x c) (elements r c))
    {k j e : ℕ} (kSmall : k < words.length) (jSmall : j < 4) (eSmall : e < 2) (lane : Fin 64) :
    IsCode ((run.graph.value env (nth words k + j) lane).extractLsb' (16 * e) 16)
      (rowsFrom elements (first + 16 * start) (16 * k + (4 * i + lane / 16)) (8 * (lane % 16) + 2 * j + e)) := by
  have there := loaded_at wf t ready inside zSmall among k0Small listed ok holds kSmall jSmall eSmall lane
  rwa [stacked, Nat.mul_add, Nat.add_assoc, ← rowsFrom_shift] at there

/-! ### Tiles in LDS -/

theorem TileUse.facts {use : TileUse} {lds : LdsTables} {tile : ℕ} {G : Graph} {events : List Event}
    {launch : Launch L.Group 4} {access : Access} {g : L.Group} (same : lds = use.tables tile)
    (facts : { lds with waves := 4, bytes := 32768, known := bare tile : LdsTables }.Facts G events launch access g) :
    (use.tables tile).Facts G events launch access g := by
  subst same
  exact facts

theorem xor_small {a b : ℕ} (first : a < 16) (second : b < 16) : a ^^^ b < 16 := Nat.xor_lt_two_pow (n := 4) first second

theorem xor_back (a b : ℕ) : (a ^^^ b) ^^^ b = a := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

variable {use : TileUse} {tile : ℕ} {launch : Launch L.Group 4} {access : Access} {g : L.Group}

/-- What the loads put in the registers of the four waves. -/
def Loaded (run : Run) (envs : Fin 4 → Env) (words : List Id) (rows : Rows) : Prop :=
  ∀ (i : Fin 4) (lane : Fin 64) (k j e : ℕ), k < words.length → j < 4 → e < 2 →
    IsCode ((run.graph.value (envs i) (nth words k + j) lane).extractLsb' (16 * e) 16)
      (rows (16 * k + (4 * i + lane / 16)) (8 * (lane % 16) + 2 * j + e))

/-- A tensor that is stored in blocks of 16 bytes. -/
theorem holds_rows (facts : (use.tables tile).Facts run.graph run.events launch access g) {n : ℕ}
    {words : List Id} {rows : Rows} (storing : n ∈ use.exchanges.map Prod.fst)
    (exchange : exchangeIn use.exchanges n = .rows words)
    (loaded : Loaded run (storedEnv launch run.graph run.events g) words rows) (i : Fin 4) :
    Holds ((storedEnv launch run.graph run.events g i).lds (n + 1)) (16 * words.length) 8 rows := by
  intro row column rowSmall columnSmall
  let block := (column / 8) ^^^ (row % 16)
  have blockSmall : block < 16 := xor_small (by omega) (by omega)
  let word := 64 * row + 4 * block + column % 8 / 2
  have address : 256 * row + 2 * 8 * ((column / 8) ^^^ (row % 16)) + 4 * (column % 8 / 2) = 4 * word := by
    change 256 * row + 2 * 8 * block + _ = _
    simp only [word]
    omega
  have r : word / 64 = row := by simp only [word]; omega
  have b : word / 4 % 16 = block := by simp only [word]; omega
  have j : word % 4 = column % 8 / 2 := by simp only [word]; omega
  have site : site use.nodes (.rows words) word = ⟨row % 16 / 4, 16 * (row % 4) + column / 8, use.nodes.rows,
      4096 * (row / 16) + 4 * (column % 8 / 2), nth words (row / 16) + column % 8 / 2⟩ := by
    unfold Tiles.site
    simp only [r, b, j, show block ^^^ (row % 16) = column / 8 from xor_back _ _]
  have stored := facts.stored n storing word (by
    change word < (exchangeIn use.exchanges n).words
    rw [exchange]
    change word < 1024 * words.length
    simp only [word]
    omega)
  change (_ : Word) = (Tiles.site use.nodes (exchangeIn use.exchanges n) word).value _ _ at stored
  rw [exchange, site] at stored
  rw [address]
  refine (congrArg (fun value : Word => IsCode (value.extractLsb' _ _) _) stored).mpr ?_
  have wave : row % 16 / 4 < 4 := by omega
  refine (congrArg (fun value : Word => IsCode (value.extractLsb' _ _) _) (dite_eq_left wave)).mpr ?_
  have lane : (Fin.ofNat 64 (16 * (row % 4) + column / 8)).val = 16 * (row % 4) + column / 8 :=
    Nat.mod_eq_of_lt (by omega)
  have there := loaded ⟨row % 16 / 4, wave⟩ (Fin.ofNat 64 (16 * (row % 4) + column / 8)) (row / 16)
    (column % 8 / 2) (column % 2) (by omega) (by omega) (by omega)
  rw [lane, show 16 * (row / 16) + (4 * (row % 16 / 4) + (16 * (row % 4) + column / 8) / 16) = row by omega,
    show 8 * ((16 * (row % 4) + column / 8) % 16) + 2 * (column % 8 / 2) + column % 2 = column by omega] at there
  exact there

/-- The values, which are stored in blocks of 8 bytes. -/
theorem holds_values (facts : (use.tables tile).Facts run.graph run.events launch access g) {n : ℕ}
    {words : List Id} {group : ℕ} {rows : Rows} (storing : n ∈ use.exchanges.map Prod.fst)
    (exchange : exchangeIn use.exchanges n = .values words group)
    (loaded : Loaded run (storedEnv launch run.graph run.events g) words rows) (i : Fin 4) :
    Holds ((storedEnv launch run.graph run.events g i).lds (n + 1)) (16 * words.length) 4 rows := by
  intro row column rowSmall columnSmall
  let block := (column / 4) ^^^ (row % 16)
  have blockSmall : block < 32 := Nat.xor_lt_two_pow (n := 5) (show column / 4 < 32 by omega) (by omega)
  let word := 64 * row + 2 * block + column % 4 / 2
  have address : 256 * row + 2 * 4 * ((column / 4) ^^^ (row % 16)) + 4 * (column % 4 / 2) = 4 * word := by
    change 256 * row + 2 * 4 * block + _ = _
    simp only [word]
    omega
  have r : word / 64 = row := by simp only [word]; omega
  have b : word / 2 % 32 = block := by simp only [word]; omega
  have j : word % 2 = column % 4 / 2 := by simp only [word]; omega
  have site : site use.nodes (.values words group) word = ⟨row % 16 / 4, 16 * (row % 4) + column / 4 / 2,
      if (column / 4 % 2).beq 0 then (use.nodes.group group).halves.1 else (use.nodes.group group).halves.2,
      4096 * (row / 16) + 4 * (column % 4 / 2),
      nth words (row / 16) + 2 * (column / 4 % 2) + column % 4 / 2⟩ := by
    unfold Tiles.site
    simp only [r, b, j, show block ^^^ (row % 16) = column / 4 from xor_back _ _]
  have stored := facts.stored n storing word (by
    change word < (exchangeIn use.exchanges n).words
    rw [exchange]
    change word < 1024 * words.length
    simp only [word]
    omega)
  change (_ : Word) = (Tiles.site use.nodes (exchangeIn use.exchanges n) word).value _ _ at stored
  rw [exchange, site] at stored
  rw [address]
  refine (congrArg (fun value : Word => IsCode (value.extractLsb' _ _) _) stored).mpr ?_
  have wave : row % 16 / 4 < 4 := by omega
  refine (congrArg (fun value : Word => IsCode (value.extractLsb' _ _) _) (dite_eq_left wave)).mpr ?_
  have lane : (Fin.ofNat 64 (16 * (row % 4) + column / 4 / 2)).val = 16 * (row % 4) + column / 4 / 2 :=
    Nat.mod_eq_of_lt (by omega)
  have there := loaded ⟨row % 16 / 4, wave⟩ (Fin.ofNat 64 (16 * (row % 4) + column / 4 / 2)) (row / 16)
    (2 * (column / 4 % 2) + column % 4 / 2) (column % 2) (by omega) (by omega) (by omega)
  rw [lane, show 16 * (row / 16) + (4 * (row % 16 / 4) + (16 * (row % 4) + column / 4 / 2) / 16) = row by omega,
    show 8 * ((16 * (row % 4) + column / 4 / 2) % 16) + 2 * (2 * (column / 4 % 2) + column % 4 / 2) + column % 2 =
      column by omega, ← Nat.add_assoc] at there
  exact there

/-- The number of row `r` is what lane `r % 32` of wave `r / 32` computed. -/
theorem lds_sum (facts : (use.tables tile).Facts run.graph run.events launch access g) {n id : ℕ}
    (storing : n ∈ use.exchanges.map Prod.fst) (exchange : exchangeIn use.exchanges n = .sums id) (i : Fin 4)
    {row : ℕ} (small : row < 128) :
    ((storedEnv launch run.graph run.events g i).lds (n + 1)).read (4 * row) =
      run.graph.value (storedEnv launch run.graph run.events g (Fin.ofNat 4 (row / 32))) id
        (Fin.ofNat 64 (row % 32)) := by
  have stored := facts.stored n storing row (by
    change row < (exchangeIn use.exchanges n).words
    rw [exchange]
    exact small)
  change (_ : Word) = (Tiles.site use.nodes (exchangeIn use.exchanges n) row).value _ _ at stored
  rw [exchange] at stored
  have wave : row / 32 < 4 := by omega
  refine stored.trans ((dite_eq_left wave).trans ?_)
  exact congrArg (fun w => run.graph.value (storedEnv launch run.graph run.events g w) id (Fin.ofNat 64 (row % 32)))
    (Fin.ext (Nat.mod_eq_of_lt wave).symm)

/-! ### From the checks -/

/-- The rows that `rowsAt` checks. -/
theorem rows_at (facts : (use.tables tile).Facts run.graph run.events launch access g)
    {interval count index first : ℕ} {offsets : List Id} {rows : Rows}
    (ok : run.rowsAt use interval count index first offsets = true)
    (loaded : ∀ words : List Id, run.wordsOk index first offsets words = true →
      Loaded run (storedEnv launch run.graph run.events g) words rows) (i : Fin 4) :
    Holds ((storedEnv launch run.graph run.events g i).lds interval) (16 * count) 8 rows := by
  unfold Run.rowsAt at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨storing, positive, ok⟩ := ok
  split at ok
  · rename_i words exchange
    rw [Bool.and_eq_true] at ok
    rw [← Nat.eq_of_beq_eq_true ok.1]
    have there := holds_rows facts (by simpa using storing) exchange (loaded words ok.2) i
    rwa [Nat.sub_add_cancel (Nat.le_of_ble_eq_true positive)] at there
  · cases ok

theorem values_at (facts : (use.tables tile).Facts run.graph run.events launch access g)
    {interval count index first : ℕ} {offsets : List Id} {rows : Rows}
    (ok : run.valuesAt use interval count index first offsets = true)
    (loaded : ∀ words : List Id, run.wordsOk index first offsets words = true →
      Loaded run (storedEnv launch run.graph run.events g) words rows) (i : Fin 4) :
    Holds ((storedEnv launch run.graph run.events g i).lds interval) (16 * count) 4 rows := by
  unfold Run.valuesAt at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨storing, positive, ok⟩ := ok
  split at ok
  · rename_i words group exchange
    rw [Bool.and_eq_true] at ok
    rw [← Nat.eq_of_beq_eq_true ok.1]
    have there := holds_values facts (by simpa using storing) exchange (loaded words ok.2) i
    rwa [Nat.sub_add_cancel (Nat.le_of_ble_eq_true positive)] at there
  · cases ok

end AMDGPU.AITER.AttnFwdShared
