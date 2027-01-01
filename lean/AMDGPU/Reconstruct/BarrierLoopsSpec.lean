import AMDGPU.Reconstruct.BarrierLoopSpec

/-! Expected statement for LDS accesses of a program with several loops that contain barriers. The program is a list of
pieces. A piece runs once or repeats, and its number of passes depends on the inputs. The cases with at most two
passes of each loop decide all numbers of passes. -/

namespace AMDGPU.Timeline

variable {waves : Nat}

/-- A part of a program. The intervals of its accesses count from the one in which a pass starts. -/
structure Piece (waves : Nat) where
  repeats : Bool
  /-- The barriers of one pass. -/
  period : Nat
  uses : List (Use waves)

/-- The accesses from interval `start` on, when the pieces run as often as `counts` says. -/
def laid : (start : Nat) → List (Piece waves) → (counts : List Nat) → List (Use waves)
  | start, piece :: rest, count :: counts =>
    (List.range count).flatMap (fun pass => piece.uses.map (·.shift (start + pass * piece.period))) ++
      laid (start + count * piece.period) rest counts
  | _, _, _ => []

/-- The barriers of the whole program. -/
def barriers : List (Piece waves) → List Nat → Nat
  | piece :: rest, count :: counts => count * piece.period + barriers rest counts
  | _, _ => 0

/-- One number for each piece, and 1 for a piece that does not repeat. -/
def Runs (pieces : List (Piece waves)) (counts : List Nat) : Prop :=
  List.Forall₂ (fun piece count => piece.repeats = false → count = 1) pieces counts

/-- No access outlives its pass by `reach` barriers or more, and each pass of a loop has at least `reach` barriers. Then
the program has no conflict for any number of passes just if it has none for up to two passes of each loop. -/
def LoopsExpected : Prop := ∀ (waves reach : Nat) (pieces : List (Piece waves)), 0 < reach →
  (∀ piece ∈ pieces, (piece.repeats = true → reach ≤ piece.period) ∧
    ∀ use ∈ piece.uses, use.last < piece.period + reach) →
  ((∀ counts, Runs pieces counts → check (barriers pieces counts + reach) (laid 0 pieces counts) = true) ↔
    ∀ counts, Runs pieces counts → (∀ count ∈ counts, count < 3) →
      check (barriers pieces counts + reach) (laid 0 pieces counts) = true)

end AMDGPU.Timeline
