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

/-- What a product of matrices starts with: 0 for a key that is seen, and `-∞` for another one. -/
def Run.zeroForm (seen a _wave lane : Nat) : Affine :=
  ⟨if (keyOf a (lane / 32)).blt seen then 0 else 0xff800000, []⟩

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

theorem sum_same {tile line : ℕ} (row : Fin queries) (rowEq : row.val = 128 * tile + line) :
    ∑ key ∈ Finset.range keys, Real.exp (Softmax.score (rowsFrom (fun r c => input.q b r (share.query h) c) (128 * tile))
      (rowsFrom (fun r c => input.k b r (share.key h) c) 0) line key) = rowSum input b row h := by
  rw [Finset.sum_range, rowSum]
  exact Finset.sum_congr rfl fun key _ => by rw [score_same input b h row rowEq]

theorem mean_same {tile line : ℕ} (row : Fin queries) (rowEq : row.val = 128 * tile + line) (column : Fin 128) :
    Softmax.mean (Softmax.score (rowsFrom (fun r c => input.q b r (share.query h) c) (128 * tile))
      (rowsFrom (fun r c => input.k b r (share.key h) c) 0) line) (fun key => rowsFrom (fun r c => input.v b r (share.key h) c) 0 key column)
      keys = rowOutput input b row h column := by
  rw [Softmax.mean, sum_same input b h row rowEq, Finset.sum_range, rowOutput]
  exact Finset.sum_congr rfl fun key _ => by rw [score_same input b h row rowEq, value_same]

theorem meanSize_same {tile line : ℕ} (row : Fin queries) (rowEq : row.val = 128 * tile + line) (column : Fin 128) :
    Softmax.meanSize (Softmax.score (rowsFrom (fun r c => input.q b r (share.query h) c) (128 * tile))
      (rowsFrom (fun r c => input.k b r (share.key h) c) 0) line) (fun key => rowsFrom (fun r c => input.v b r (share.key h) c) 0 key column)
      keys = rowMagnitude input b row h column := by
  rw [Softmax.meanSize, sum_same input b h row rowEq, Finset.sum_range, rowMagnitude]
  exact Finset.sum_congr rfl fun key _ => by rw [score_same input b h row rowEq, value_same]

end

end AMDGPU.AITER.AttnFwdShared
