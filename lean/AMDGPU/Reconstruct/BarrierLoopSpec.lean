import AMDGPU.Reconstruct.LdsTimelineSpec

/-! Expected statement for LDS accesses of a loop that contains barriers. The number of passes depends on the
inputs. Each pass goes through the same number of barrier intervals and touches the same bytes, with values of its
own. An access may still be outstanding in the next pass. Three finite checks decide every number of passes. -/

namespace AMDGPU.Timeline

variable {waves : Nat}

/-- An access of the loop body. Its intervals count from the one in which the pass starts. -/
structure Repeated (waves : Nat) where
  use : Use waves
  /-- What a write of a pass leaves. -/
  value : Nat → Nat → BitVec 8 := fun _ _ => 0

def Use.shift (distance : Nat) (use : Use waves) : Use waves :=
  { use with first := use.first + distance, last := use.last + distance }

def Repeated.pass (start period : Nat) (body : Repeated waves) (pass : Nat) : Use waves :=
  { body.use.shift (start + pass * period) with value := body.value pass }

/-- The accesses of a wave program with a loop. The loop starts in interval `start` and each pass has `period`
barriers. The intervals of `leave` count from the one in which the loop ends. -/
def unroll (start period : Nat) (enter : List (Use waves)) (body : List (Repeated waves)) (leave : List (Use waves))
    (passes : Nat) : List (Use waves) :=
  enter ++ (List.range passes).flatMap (fun pass => body.map (·.pass start period pass)) ++
    leave.map (·.shift (start + passes * period))

/-- The number of intervals, when `rest` of them begin at the end of the loop. -/
def intervals (start period rest passes : Nat) : Nat := start + passes * period + rest

/-- The checks for no pass, one and two decide every number of passes, if an access outlives its pass by less than
one pass. -/
def LoopExpected : Prop := ∀ (waves start period rest : Nat) (enter : List (Use waves)) (body : List (Repeated waves))
    (leave : List (Use waves)), 0 < period → (∀ use ∈ enter, use.last < start + period) →
  (∀ entry ∈ body, entry.use.last < 2 * period) →
    ((∀ passes, check (intervals start period rest passes) (unroll start period enter body leave passes) = true) ↔
      ∀ passes < 3, check (intervals start period rest passes) (unroll start period enter body leave passes) = true)

/-- One wave fills a buffer and both read it in the next interval, in each pass. `last` is the interval in which
the wait for the fill lies. -/
def filling (last : Nat) : List (Repeated 2) :=
  [⟨⟨0, 0, last, true, 0xff, fun _ => 0⟩, fun _ _ => 0⟩, ⟨⟨0, 1, 1, false, 0xff, fun _ => 0⟩, fun _ _ => 0⟩,
    ⟨⟨1, 1, 1, false, 0xff, fun _ => 0⟩, fun _ _ => 0⟩]

/-- Two barriers a pass are enough for any number of passes. With one barrier the next pass fills the buffer while
it is read, and with a late wait the reads meet the fill. A single pass does not show the first of these. -/
def LoopExamplesExpected : Prop :=
  (∀ passes, check (intervals 0 2 1 passes) (unroll 0 2 [] (filling 0) [] passes) = true) ∧
  check (intervals 0 1 1 1) (unroll 0 1 [] (filling 0) [] 1) = true ∧
  (∀ passes, 2 ≤ passes → check (intervals 0 1 1 passes) (unroll 0 1 [] (filling 0) [] passes) = false) ∧
  ∀ passes, 1 ≤ passes → check (intervals 0 2 1 passes) (unroll 0 2 [] (filling 1) [] passes) = false

end AMDGPU.Timeline
