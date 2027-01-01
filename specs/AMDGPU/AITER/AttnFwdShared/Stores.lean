import AMDGPU.AITER.AttnFwdShared.Global

/-! The words that a wave leaves in global memory. -/

namespace AMDGPU.AITER.AttnFwdShared

set_option maxRecDepth 100000

open Symbolic Lowering AMDGPU.AITER.AttnFwd Run

/-- The first of the two columns that word `j` of store `k` has, if a store has `width` words. -/
def columnOf (rowwise : Bool) (width k j lane : ℕ) : ℕ := storedColumn rowwise width k lane + 2 * j

section

variable {rowwise : Bool} {width k j i lane : ℕ} (shape : width = 2 ∧ rowwise = false ∨ width = 4)

include shape

theorem columnOf_small (kSmall : k < 32 / width) (jSmall : j < width) (laneSmall : lane < 64) :
    columnOf rowwise width k j lane + 1 < 128 := by
  unfold columnOf storedColumn
  rcases shape with ⟨rfl, rfl⟩ | rfl
  · simp only [cond_false]
    omega
  · cases rowwise <;> simp only [cond_false, cond_true] <;> omega

omit shape in
theorem columnOf_even : columnOf rowwise width k j lane % 2 = 0 := by
  unfold columnOf storedColumn
  cases rowwise <;> simp only [cond_false, cond_true] <;> omega

theorem storedRow_small (kSmall : k < 32 / width) (iSmall : i < 4) (laneSmall : lane < 64) :
    storedRow rowwise k i lane < 128 := by
  unfold storedRow stacked
  rcases shape with ⟨rfl, rfl⟩ | rfl
  · simp only [cond_false]
    omega
  · cases rowwise <;> simp only [cond_false, cond_true] <;> omega

/-- A row and a column name the word of a store and its lane. -/
theorem spot_injective {k' j' i' lane' : ℕ} (iSmall : i < 4) (iSmall' : i' < 4) (jSmall : j < width) (jSmall' : j' < width)
    (laneSmall : lane < 64) (laneSmall' : lane' < 64) (row : storedRow rowwise k i lane = storedRow rowwise k' i' lane')
    (column : columnOf rowwise width k j lane = columnOf rowwise width k' j' lane') :
    i = i' ∧ k = k' ∧ j = j' ∧ lane = lane' := by
  unfold columnOf storedColumn at column
  unfold storedRow stacked at row
  rcases shape with ⟨rfl, rfl⟩ | rfl
  · simp only [cond_false] at row column
    omega
  · cases rowwise <;> simp only [cond_false, cond_true] at row column <;> omega

/-- Every row and column is one of a store. -/
theorem spot_store (row column : ℕ) (rowSmall : row < 128) (small : column < 128) :
    ∃ i < 4, ∃ k < 32 / width, ∃ j < width, ∃ lane < 64, storedRow rowwise k i lane = row ∧
      columnOf rowwise width k j lane + column % 2 = column := by
  simp only [columnOf, storedColumn, storedRow, stacked]
  rcases shape with ⟨rfl, rfl⟩ | rfl
  · simp only [cond_false]
    exact ⟨row / 32, by omega, column / 8, by omega, column % 4 / 2, by omega, 32 * (column / 4 % 2) + row % 32, by omega,
      by omega, by omega⟩
  · cases rowwise <;> simp only [cond_false, cond_true]
    · exact ⟨row / 32, by omega, column / 16, by omega, column % 8 / 2, by omega, 32 * (column / 8 % 2) + row % 32, by omega,
        by omega, by omega⟩
    · exact ⟨row % 16 / 4, by omega, row / 16, by omega, column % 8 / 2, by omega, 16 * (row % 4) + column / 8, by omega,
        by omega, by omega⟩

end

/-- A word that wave `i` of group `(x, y, z)` stores: two elements of the output, or one row of the
log-sum-exp. -/
inductive Written (run : Run) (queries : ℕ) (L : Dispatch) (x y z i : ℕ) (env : Env) : Stored → Prop where
  | output (k j : ℕ) (lane : Fin 64) (address : ℕ) (width : run.nodes.width = 2 ∧ run.nodes.rowwise = false ∨ run.nodes.width = 4)
      (kSmall : k < run.stores) (jSmall : j < run.nodes.width)
      (row : 128 * y + (storedRow run.nodes.rowwise k i lane) < queries)
      (place : (address : ℤ) =
        cell L 32 76 80 84 z (128 * y + (storedRow run.nodes.rowwise k i lane) : ℕ) x (columnOf run.nodes.rowwise run.nodes.width k j lane))
      (aligned : address % 4 = 0) :
      Written run queries L x y z i env ⟨address, 4, run.graph.value env (run.oWord k j) lane⟩
  | sum (lane : Fin 64) (address : ℕ) (first : i ≤ 1) (row : 128 * y + (64 * i + lane) < queries)
      (place : (address : ℤ) = lseCell L z x (128 * y + (64 * i + lane) : ℕ))
      (aligned : address % 4 = 0) :
      Written run queries L x y z i env ⟨address, 4, run.graph.value env run.nodes.sum.2 lane⟩

variable {share : Sharing} {L : Dispatch} {before : Memory} {queries keys : ℕ} {divide : Bool} {B x y z : ℕ} {env : Env}
  {input : Input share queries keys B} {i : Fin 4} {run : Run} {code : Code}

section

variable (facts : run.Facts code share.group queries keys y) (launch : Launched L before queries keys B input)
  (place : Placement L before share queries keys divide B) (ready : Ready L before x y z i env) (inside : z < B)
  (zSmall : z < 2 ^ 32) (two : x < 2)

include facts launch place ready inside zSmall two

/-- The place of a word of the output in a lane that stores it. -/
theorem output_byte {base top records k j : ℕ} (first : run.graph.isSgpr 10 base = true)
    (second : isMasked run.graph 11 top = true) (limited : isRecords run.graph records = true) (kSmall : k < run.stores)
    (jSmall : j < run.nodes.width) (lane : Fin 64) :
    if 128 * y + (storedRow run.nodes.rowwise k i lane) < queries then
      ∃ byte, (Symbolic.Address.buffer base top (run.oOffset k) records).byte? env run.graph (4 * j) lane = some byte ∧
        (byte : ℤ) =
          cell L 32 76 80 84 z (128 * y + (storedRow run.nodes.rowwise k i lane) : ℕ) x (columnOf run.nodes.rowwise run.nodes.width k j lane) ∧
        byte % 4 = 0
    else (Symbolic.Address.buffer base top (run.oOffset k) records).byte? env run.graph (4 * j) lane = none := by
  have wf := facts.ends.wf
  have found : run.nodes.o[k]? = some (run.nodes.o.getD k (0, [])) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (facts.stored ▸ kSmall)]
    rfl
  have form := forms_value facts place.kernarg two rfl ready (id := run.oOffset k)
    (form := storeForm run.nodes.rowwise run.nodes.width queries (128 * y) x k) (by
      refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_)))
      exact List.mem_map.mpr ⟨_, mem_zipIdx found, rfl⟩) lane
  have t : Tensor L 2 B queries z 32 76 80 84 12 13 31 := tensorO launch place
  unfold storeForm at form
  dsimp only at form
  split
  · rename_i row
    rw [ite_eq_left (blt_iff.mpr row)] at form
    have small := columnOf_small facts.width kSmall jSmall lane.isLt
    have even := columnOf_even (rowwise := run.nodes.rowwise) (width := run.nodes.width) (k := k) (j := j) (lane := lane)
    unfold columnOf at small even
    exact t.byte (j := j) (column := storedColumn run.nodes.rowwise run.nodes.width k lane) wf inside zSmall two row (by omega) (by omega)
      (base_value wf (k := 8) ready (by decide) t.low first second lane) limited form
  · rename_i row
    rw [ite_eq_right (by rwa [blt_iff])] at form
    refine ite_eq_right ?_
    rw [isRecords_value wf limited, form, outside_value]
    omega

theorem sum_byte {base top records : ℕ} (first : run.graph.isSgpr 8 base = true)
    (second : isMasked run.graph 9 top = true) (limited : isRecords run.graph records = true) (lane : Fin 64) :
    if i.val ≤ 1 ∧ 128 * y + (64 * i.val + lane) < queries then
      ∃ byte, (Symbolic.Address.buffer base top run.nodes.sum.1 records).byte? env run.graph 0 lane = some byte ∧
        (byte : ℤ) = lseCell L z x (128 * y + (64 * i + lane) : ℕ) ∧ byte % 4 = 0
    else (Symbolic.Address.buffer base top run.nodes.sum.1 records).byte? env run.graph 0 lane = none := by
  have wf := facts.ends.wf
  have form := forms_value facts place.kernarg two rfl ready (id := run.nodes.sum.1)
    (form := sumForm queries (128 * y) x) (by simp [forms]) lane
  have size := isRecords_value wf (env := env) limited lane
  split
  · rename_i wave
    obtain ⟨value, bound⟩ := sumForm_value (i := i) (lane := lane) (launch.nonneg 128 (by decide))
      (launch.nonneg 132 (by decide)) launch.smallLse inside zSmall two wave.1 wave.2
    have based := base_value wf (k := 6) ready (by decide) (launch.pointers 24 (by decide)) first second lane
    have below : (run.graph.value env run.nodes.sum.1 lane).toNat + 0 < (run.graph.value env records lane).toNat := by
      rw [size, form]
      have : ((128 * y + (64 * i.val + lane.val) : ℕ) : ℤ) + 1 ≤ queries := by exact_mod_cast wave.2
      have : (((sumForm queries (128 * y) x i lane).value (atoms L z)).toNat : ℤ) + 4 < 2147483648 := by
        rw [value]
        linarith
      omega
    refine ⟨_, by rw [Symbolic.Address.byte?, ite_eq_left below], ?_, ?_⟩
    · rw [Nat.add_zero, Nat.cast_add, based, form, value, lseCell]
    · obtain ⟨a, ha⟩ := place.pointers 24 (by decide)
      rw [based, form]
      change (pointer L 24 + _ + 0) % 4 = 0
      omega
  · rename_i wave
    have away : ¬(run.graph.value env run.nodes.sum.1 lane).toNat + 0 < (run.graph.value env records lane).toNat := by
      rw [size, form, sumForm_outside wave]
      decide
    rw [Symbolic.Address.byte?, ite_eq_right away]

/-- What a checked store leaves. -/
theorem written_of_store {interval : ℕ} {op : SymOp} (ok : run.storeOk (.access interval op) = true) {entry : Stored}
    (member : entry ∈ entriesOf (op.denote env run.graph) .global) : Written run queries L x y z i env entry := by
  rcases Bool.or_eq_true_iff.mp ok with some | whole
  · obtain ⟨k, small, fine⟩ := List.any_eq_true.mp some
    unfold outputIs at fine
    generalize same : Event.access interval op = event at fine
    split at fine
    · rename_i matched
      cases same
      simp only [Bool.and_eq_true] at fine
      obtain ⟨-, -, first, second, limited, offset, data⟩ := fine
      cases Nat.eq_of_beq_eq_true offset
      cases of_decide_eq_true data
      obtain ⟨lane, -, word, listed, byte, found, rfl⟩ := mem_storeEntries.mp member
      obtain ⟨j, jSmall, rfl⟩ := List.mem_map.mp listed
      have there := output_byte facts launch place ready inside zSmall two first second limited
        (List.mem_range.mp small) (List.mem_range.mp jSmall) lane
      split at there
      · rename_i row
        obtain ⟨byte', here, address, aligned⟩ := there
        rw [here] at found
        cases found
        exact .output k j lane _ facts.width (List.mem_range.mp small) (List.mem_range.mp jSmall) row address aligned
      · rw [there] at found
        cases found
    · cases fine
  · have fine := whole
    clear whole
    unfold sumIs at fine
    generalize same : Event.access interval op = event at fine
    split at fine
    · rename_i matched
      cases same
      simp only [Bool.and_eq_true] at fine
      obtain ⟨-, -, first, second, limited, offset, data⟩ := fine
      cases Nat.eq_of_beq_eq_true offset
      cases of_decide_eq_true data
      obtain ⟨lane, -, word, listed, byte, found, rfl⟩ := mem_storeEntries.mp member
      cases List.mem_singleton.mp listed
      have there := sum_byte facts launch place ready inside zSmall two first second limited lane
      split at there
      · rename_i wave
        obtain ⟨byte', here, address, aligned⟩ := there
        rw [here] at found
        cases found
        exact .sum lane _ wave.1 wave.2 address aligned
      · rw [there] at found
        cases found
    · cases fine

omit facts launch place ready inside zSmall two in
/-- An operation that is not a store of the output or of the log-sum-exp stores nothing in global memory. -/
theorem spares_entries {interval : ℕ} {op : SymOp} (kind : (LdsTables.covers (.access interval op) ||
      (argumentOk run.graph (.access interval op) || (loadOk run.graph 2 run.nodes.q (.access interval op) ||
        (loadOk run.graph 4 run.nodes.k (.access interval op) ||
          loadOk run.graph 6 run.nodes.v (.access interval op))))) = true) :
    entriesOf (op.denote env run.graph) .global = [] := by
  cases op with
  | store low high address data =>
    cases address with
    | lds => rfl
    | _ => simp [LdsTables.covers, SymOp.isGlobal, argumentOk, loadOk] at kind
  | nstore short low high address delta data =>
    cases address with
    | lds => rfl
    | _ => simp [LdsTables.covers, SymOp.isGlobal, argumentOk, loadOk] at kind
  | rmw kind' low high address delta data =>
    cases address with
    | lds => rfl
    | _ => simp [LdsTables.covers, SymOp.isGlobal, argumentOk, loadOk] at kind
  | _ => rfl

theorem stored_written {entry : Stored} (member : entry ∈ globalStoresIn (operations env run.graph run.events)) :
    Written run queries L x y z i env entry := by
  obtain ⟨bounds, time⟩ := facts.ends.time
  obtain ⟨pending, listed, stored⟩ := List.mem_flatMap.mp member
  obtain ⟨interval, op, event, rfl⟩ := (mem_operations time).mp listed
  have kind := List.all_eq_true.mp facts.classified _ event
  by_cases store : run.storeOk (.access interval op) = true
  · exact written_of_store facts launch place ready inside zSmall two store stored
  · rw [spares_entries (run := run) (interval := interval) (by simpa [store, isDecided, Bool.or_assoc] using kind)] at stored
    cases stored

/-- Every word of the output is stored, with the value of its node. -/
theorem output_stored {k j : ℕ} (kSmall : k < run.stores) (jSmall : j < run.nodes.width) (lane : Fin 64)
    (row : 128 * y + (storedRow run.nodes.rowwise k i lane) < queries) :
    ∃ address : ℕ, (address : ℤ) =
        cell L 32 76 80 84 z (128 * y + (storedRow run.nodes.rowwise k i lane) : ℕ) x (columnOf run.nodes.rowwise run.nodes.width k j lane) ∧
      ⟨address, 4, run.graph.value env (run.oWord k j) lane⟩ ∈
        globalStoresIn (operations env run.graph run.events) := by
  obtain ⟨bounds, time⟩ := facts.ends.time
  obtain ⟨event, listed, ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp facts.complete).1 k (List.mem_range.mpr kSmall))
  unfold outputIs at ok
  split at ok
  · rename_i interval low high base top offset records data words
    simp only [Bool.and_eq_true] at ok
    obtain ⟨ones, ones', first, second, limited, here, data⟩ := ok
    cases Nat.eq_of_beq_eq_true here
    cases of_decide_eq_true data
    have there := output_byte facts launch place ready inside zSmall two first second limited kSmall jSmall lane
    rw [ite_eq_left row] at there
    obtain ⟨byte, found, address, -⟩ := there
    refine ⟨byte, address, List.mem_flatMap.mpr ⟨_, (mem_operations time).mpr ⟨interval, _, listed, rfl⟩, ?_⟩⟩
    exact mem_storeEntries.mpr ⟨lane, full_mask facts.ends.wf env ones ones' lane, _,
      List.mem_map.mpr ⟨j, List.mem_range.mpr jSmall, rfl⟩, byte, found, rfl⟩
  · cases ok

theorem sum_stored (wave : i.val ≤ 1) (lane : Fin 64) (row : 128 * y + (64 * i.val + lane) < queries) :
    ∃ address : ℕ, (address : ℤ) = lseCell L z x (128 * y + (64 * i + lane) : ℕ) ∧
      ⟨address, 4, run.graph.value env run.nodes.sum.2 lane⟩ ∈
        globalStoresIn (operations env run.graph run.events) := by
  obtain ⟨bounds, time⟩ := facts.ends.time
  obtain ⟨event, listed, ok⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp facts.complete).2
  unfold sumIs at ok
  split at ok
  · rename_i interval low high base top offset records data words
    simp only [Bool.and_eq_true] at ok
    obtain ⟨ones, ones', first, second, limited, offset, data⟩ := ok
    cases Nat.eq_of_beq_eq_true offset
    cases of_decide_eq_true data
    have there := sum_byte facts launch place ready inside zSmall two first second limited lane
    rw [ite_eq_left ⟨wave, row⟩] at there
    obtain ⟨byte, found, address, -⟩ := there
    refine ⟨byte, address, List.mem_flatMap.mpr ⟨_, (mem_operations time).mpr ⟨interval, _, listed, rfl⟩, ?_⟩⟩
    exact mem_storeEntries.mpr ⟨lane, full_mask facts.ends.wf env ones ones' lane, _, List.mem_singleton.mpr rfl,
      byte, found, rfl⟩
  · cases ok

end

end AMDGPU.AITER.AttnFwdShared
