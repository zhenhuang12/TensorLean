import AMDGPU.AITER.AttnFwdShared.Assembly
import AMDGPU.AITER.AttnFwdShared.Elements

/-!
The rows of the tensors that a workgroup loads, and the numbers of the specification in terms of these rows. Both
architectures use them. How a workgroup lays the rows out in LDS and what it computes from them differs.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwdShared

open Symbolic Lowering AMDGPU.AITER.AttnFwd Reconstruct.Numerics
open Symbolic.Softmax (Rows Block keyOf)

set_option maxRecDepth 1000000

/-- Whether the row of a lane sees the key of score register `a` in a block whose first key is `first`. -/
def seesAt (sees : ℕ → ℕ → Bool) (tile first a wave lane : ℕ) : Bool :=
  sees (128 * tile + (32 * wave + lane % 32)) (first + keyOf a (lane / 32))

/-- What a product of matrices starts with: 0 for a key that is seen, and `-∞` for another one. -/
def zeroForm (sees : ℕ → ℕ → Bool) (tile first a wave lane : ℕ) : Affine :=
  ⟨if seesAt sees tile first a wave lane then 0 else 0xff800000, []⟩

/-- What `sees` says of the keys that the block never tests: each of the first `rows` queries sees the key of a score
without a condition, and none sees a key from `block.keys` on. -/
def untestedOk (sees : ℕ → ℕ → Bool) (tile rows first : ℕ) (block : Block) : Bool :=
  ((List.range (16 * block.groups)).all fun a => match block.score a with
    | .seen _ => (List.range 2).all fun upper => (List.range 128).all fun row =>
        rows.ble (128 * tile + row) || sees (128 * tile + row) (first + keyOf a upper)
    | _ => true) &&
  (List.range block.size).all fun key => !block.keys.ble key || (List.range 128).all fun row =>
    rows.ble (128 * tile + row) || !sees (128 * tile + row) (first + key)

theorem untested {sees : ℕ → ℕ → Bool} {tile rows first row : ℕ} {block : Block}
    (ok : untestedOk sees tile rows first block = true) (small : row < 128) (inside : 128 * tile + row < rows) :
    (∀ key < block.size, block.keys ≤ key → sees (128 * tile + row) (first + key) = false) ∧
      ∀ a < 16 * block.groups, ∀ raw, block.score a = .seen raw → ∀ upper < 2,
        sees (128 * tile + row) (first + keyOf a upper) = true := by
  have real : rows.ble (128 * tile + row) = false := by
    rw [Bool.eq_false_iff]
    exact fun h => Nat.not_le_of_lt inside (Nat.le_of_ble_eq_true h)
  unfold untestedOk at ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
  refine ⟨fun key inside above => ?_, fun a ha raw kind upper two => ?_⟩
  · have h := ok.2 key inside
    rw [Nat.ble_eq.mpr above, Bool.not_true, Bool.false_or] at h
    have h := List.all_eq_true.mp h row (List.mem_range.mpr small)
    rw [real, Bool.false_or] at h
    simpa using h
  · have h := ok.1 a ha
    rw [kind] at h
    have h := List.all_eq_true.mp (List.all_eq_true.mp h upper (List.mem_range.mpr two)) row (List.mem_range.mpr small)
    rwa [real, Bool.false_or] at h

/-- Blocks of one size follow each other without a gap. -/
theorem sizeOf_same {size : ℕ} {all : List Block} (same : ∀ block ∈ all, block.size = size) {prior rest : List Block}
    (split : all = prior ++ rest) : Softmax.sizeOf prior = size * prior.length := by
  subst split
  induction prior with
  | nil => rfl
  | cons block prior ih =>
    have first := same block (by simp)
    have rest := ih fun other member => same other (List.mem_cons_of_mem _ member)
    rw [Softmax.sizeOf, List.map_cons, List.sum_cons, ← Softmax.sizeOf, rest, first, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

theorem mem_split {prior rest : List Block} {block : Block} {all : List Block}
    (split : all = prior ++ block :: rest) : (block, prior.length) ∈ all.zipIdx := by
  refine mem_zipIdx ?_
  rw [split, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

theorem rowsFrom_moved {limit : ℕ} (elements : Fin limit → Fin 128 → ℝ) (first : ℕ) :
    (fun r => rowsFrom elements 0 (first + r)) = rowsFrom elements first := by
  funext r c
  simp only [rowsFrom, Nat.zero_add]

theorem rowsFrom_size {limit : ℕ} {elements : Fin limit → Fin 128 → ℝ} (sizes : ∀ r c, |elements r c| ≤ 6)
    (first r c : ℕ) : |rowsFrom elements first r c| ≤ 6 := by
  unfold rowsFrom
  split
  · exact sizes _ _
  · norm_num

/-! ### A workgroup -/

section

variable {object : Object} {L : Dispatch} {before : Memory} {B : ℕ} {input : Input object.share object.queries object.keys B}
  {launch : Launch L.Group 4} (facts : object.Facts)
  (launched : Launched L before object.queries object.keys B input)
  (place : Placement L before object.share object.queries object.keys object.divide B) (ready : Prepared object L before launch)
  {g : L.Group} {b : Fin B} {h : Fin 2} (batch : g.2.2.val = b) (head : g.1.val = h)

/-- The queries of the tile, and all keys and values of the head. -/
def queryRows (input : Input object.share object.queries object.keys B) (b : Fin B) (h : Fin 2) (tile : ℕ) : Rows :=
  rowsFrom (fun r c => input.q b r (object.share.query h) c) (128 * tile)
def keyRows (input : Input object.share object.queries object.keys B) (b : Fin B) (h : Fin 2) : Rows :=
  rowsFrom (fun r c => input.k b r (object.share.key h) c) 0
def valueRows (input : Input object.share object.queries object.keys B) (b : Fin B) (h : Fin 2) : Rows :=
  rowsFrom (fun r c => input.v b r (object.share.key h) c) 0

include facts launched place ready batch head

theorem loaded_q {words : List Id} (ok : (object.runOf g).wordsOk 2 0 (object.runOf g).nodes.q words = true) :
    Loaded (object.runOf g) (object.env launch g) words (queryRows input b h g.2.1) := by
  obtain ⟨two, inside, small⟩ := ids launched place g
  have run := runs_facts facts launched g
  intro i lane k j e kSmall jSmall eSmall
  refine loaded_half (k0 := 0) (start := 0) (first := 128 * g.2.1) run.ends.wf (tensorQ launched place)
    (ready.2 g i) inside small two (by decide) (fun k id found lane => ?_) ok
    (fun r c => by rw [batch, head]; exact launched.q b r h c) kSmall jSmall eSmall lane
  refine forms_value run place.kernarg two rfl (ready.2 g i) (List.mem_append_left _ ?_) lane
  exact List.mem_map_of_mem (f := fun entry : ℕ × ℕ =>
    (entry.1, Run.loadForm Run.stacked object.queries (128 * g.2.1) 3 4 22 g.1 entry.2)) (mem_zipIdx found)

theorem loaded_k {first : ℕ} {words : List Id}
    (ok : (object.runOf g).wordsOk 4 first (object.runOf g).nodes.k words = true) :
    Loaded (object.runOf g) (object.env launch g) words fun r => keyRows input b h (16 * first + r) := by
  obtain ⟨two, inside, small⟩ := ids launched place g
  have run := runs_facts facts launched g
  intro i lane k j e kSmall jSmall eSmall
  unfold keyRows
  rw [rowsFrom_moved, ← Nat.zero_add (16 * first)]
  refine loaded_half (k0 := 2) (start := first) (first := 0) run.ends.wf (tensorK launched place)
    (ready.2 g i) inside small (object.share.head_small two) (by decide) (fun k id found lane => ?_) ok
    (fun r c => by rw [batch, head]; exact launched.k b r (object.share.key h) c) kSmall jSmall eSmall lane
  refine forms_value run place.kernarg two rfl (ready.2 g i) (List.mem_append_right _ (List.mem_append_left _ ?_)) lane
  exact List.mem_map_of_mem (f := fun entry : ℕ × ℕ =>
    (entry.1, Run.loadForm Run.stacked object.keys 0 6 7 25 (g.1 / object.share.group) entry.2)) (mem_zipIdx found)

end

/-! ### The specified numbers -/

section

variable {share : Sharing} {queries keys B : ℕ} (input : Input share queries keys B) (b : Fin B) (h : Fin 2)

theorem score_same {tile line : ℕ} (row : Fin queries) (rowEq : row.val = 128 * tile + line) (key : Fin keys) :
    Softmax.score (rowsFrom (fun r c => input.q b r (share.query h) c) (128 * tile)) (rowsFrom (fun r c => input.k b r (share.key h) c) 0)
      line key = rowScore input b row h key := by
  rw [Softmax.score, rowScore, Softmax.rawScore, Finset.sum_range]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  have q : rowsFrom (fun r c => input.q b r (share.query h) c) (128 * tile) line c = input.q b row (share.query h) c := by
    rw [rowsFrom, dite_eq_left ⟨rowEq ▸ row.isLt, c.isLt⟩]
    exact congrArg (fun r => input.q b r (share.query h) c) (Fin.ext rowEq.symm)
  have k : rowsFrom (fun r c => input.k b r (share.key h) c) 0 key c = input.k b key (share.key h) c := by
    rw [rowsFrom, dite_eq_left ⟨(Nat.zero_add _).symm ▸ key.isLt, c.isLt⟩]
    exact congrArg (fun r => input.k b r (share.key h) c) (Fin.ext (Nat.zero_add _))
  rw [q, k, mul_comm]

theorem value_same (key : Fin keys) (column : Fin 128) :
    rowsFrom (fun r c => input.v b r (share.key h) c) 0 key column = input.v b key (share.key h) column := by
  rw [rowsFrom, dite_eq_left ⟨(Nat.zero_add _).symm ▸ key.isLt, column.isLt⟩]
  exact congrArg (fun r => input.v b r (share.key h) column) (Fin.ext (Nat.zero_add _))

/-- A sum over the seen keys of a tensor. -/
theorem sum_seen {sees : ℕ → ℕ → Bool} {row size : ℕ} (inside : ∀ key, sees row key = true → key < keys)
    (all : ∀ key, sees row key = true → key < size) (f : ℕ → ℝ) :
    ∑ key ∈ Softmax.seenKeys (sees row) size, f key = ∑ key : Fin keys, if sees row key = true then f key else 0 := by
  have same : Softmax.seenKeys (sees row) size = (Finset.range keys).filter (sees row · = true) := by
    ext key
    simp only [Softmax.mem_seenKeys, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨inside key h.2, h.2⟩, fun h => ⟨all key h.2, h.2⟩⟩
  rw [same, Finset.sum_filter, Finset.sum_range]

variable {sees : ℕ → ℕ → Bool} {size : ℕ}

theorem sum_same {tile line : ℕ} (row : Fin queries) (rowEq : row.val = 128 * tile + line)
    (inside : ∀ key, sees row key = true → key < keys) (all : ∀ key, sees row key = true → key < size) :
    ∑ key ∈ Softmax.seenKeys (sees row) size, Real.exp (Softmax.score (rowsFrom (fun r c => input.q b r (share.query h) c) (128 * tile))
      (rowsFrom (fun r c => input.k b r (share.key h) c) 0) line key) = rowSum sees input b row h := by
  rw [sum_seen inside all, rowSum]
  exact Finset.sum_congr rfl fun key _ => by rw [score_same input b h row rowEq, rowMass]

theorem mean_same {tile line : ℕ} (row : Fin queries) (rowEq : row.val = 128 * tile + line)
    (inside : ∀ key, sees row key = true → key < keys) (all : ∀ key, sees row key = true → key < size) (column : Fin 128) :
    Softmax.mean (Softmax.score (rowsFrom (fun r c => input.q b r (share.query h) c) (128 * tile))
      (rowsFrom (fun r c => input.k b r (share.key h) c) 0) line) (fun key => rowsFrom (fun r c => input.v b r (share.key h) c) 0 key column)
      (Softmax.seenKeys (sees row) size) = rowOutput sees input b row h column := by
  rw [Softmax.mean, sum_same input b h row rowEq inside all, sum_seen inside all, rowOutput]
  refine Finset.sum_congr rfl fun key _ => ?_
  rw [score_same input b h row rowEq, value_same, rowMass]
  split <;> simp

theorem meanSize_same {tile line : ℕ} (row : Fin queries) (rowEq : row.val = 128 * tile + line)
    (inside : ∀ key, sees row key = true → key < keys) (all : ∀ key, sees row key = true → key < size) (column : Fin 128) :
    Softmax.meanSize (Softmax.score (rowsFrom (fun r c => input.q b r (share.query h) c) (128 * tile))
      (rowsFrom (fun r c => input.k b r (share.key h) c) 0) line) (fun key => rowsFrom (fun r c => input.v b r (share.key h) c) 0 key column)
      (Softmax.seenKeys (sees row) size) = rowMagnitude sees input b row h column := by
  rw [Softmax.meanSize, sum_same input b h row rowEq inside all, sum_seen inside all, rowMagnitude]
  refine Finset.sum_congr rfl fun key _ => ?_
  rw [score_same input b h row rowEq, value_same, rowMass]
  split <;> simp

/-- A query of the tensor that sees a key sees one of the blocks. -/
theorem some_seen {row : ℕ} (all : ∀ key, sees row key = true → key < size) (some_ : ∃ key : Fin keys, sees row key = true) :
    (Softmax.seenKeys (sees row) size).Nonempty := by
  obtain ⟨key, seen⟩ := some_
  exact ⟨key, Softmax.mem_seenKeys.mpr ⟨all key seen, seen⟩⟩

end

end AMDGPU.AITER.AttnFwdShared
