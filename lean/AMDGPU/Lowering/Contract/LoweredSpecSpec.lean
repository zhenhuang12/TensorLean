import AMDGPU.Lowering.LoweredSpec
import Mathlib.Algebra.Order.Ring.Rat

/-!
Expected meaning of a lowered kernel specification, on a kernel that updates a state in place,
returns a number and has workspace. The statements name words of memory and arguments only.
-/

namespace AMDGPU.Lowering.Contract

open Spec

/-- Element `i` of an `i32` vector is the word `i` elements after the pointer argument `name`. -/
def wordsAt {T : Type} (name : String) (n : ℕ) (vector : T → Fin n → ℤ) : TensorLayout T :=
  { shape := .dim n fun _ => .scalar, tensor := vector, var := fun _ => .var name
    f_layout := some fun i => .lit (i : ℕ) }

/-- `y[j] += a * x[j]` for a positive `a`, which also returns the sum of the old `y`. -/
def updateSpec (n : ℕ) : KernelSpec (ℤ × (Fin n → ℤ)) ℤ (Fin n → ℤ) where
  Pre _ input := 0 < input.1
  f_machine y input j := input.1 * input.2 j + y j
  f_math y _ := ∑ j, y j
  Layout := some
    { inputs := [wordsAt "Y" n fun launch => launch.1,
        { shape := .scalar, tensor := fun launch => launch.2.1, var := .var "a", f_layout := none },
        wordsAt "X" n fun launch => launch.2.2]
      outputs := [wordsAt "Y" n fun outcome => outcome.state,
        { shape := .scalar, tensor := fun outcome => outcome.output, var := .var "S"
          f_layout := some (.lit 0) },
        { wordsAt "W" n fun outcome => outcome.oldState with workspace := true }] }

def updateBinding : Binding := Binding.ofVars [("Y", .kernarg 0 (.pointer (.int .w32 true))),
  ("X", .kernarg 8 (.pointer (.int .w32 true))), ("S", .kernarg 16 (.pointer (.int .w32 true))),
  ("W", .kernarg 24 (.pointer (.int .w32 true))), ("a", .kernarg 32 (.int .w32 true))]

/-- The 64-bit argument at `offset`. -/
def address (L : Dispatch) (offset : ℕ) : ℕ :=
  (L.kernarg.read (offset + 4) ++ L.kernarg.read offset).toNat

/-- The signed word `index` elements after `base`. -/
def element (memory : Memory) (base index : ℕ) : ℤ := (memory.read (base + 4 * index)).toInt

/-- Memory at launch holds the old state and the inputs, and the inputs meet the precondition. -/
def LaunchHoldsExpected : Prop :=
  ∀ (n : ℕ) (L : Dispatch) (memory : Memory) (y x : Fin n → ℤ) (a : ℤ),
    LaunchHolds ℚ (updateSpec n) updateBinding L y (a, x) memory ↔
      0 < a ∧ (∀ j : Fin n, element memory (address L 0) j = y j) ∧
        (L.kernarg.read 32).toInt = a ∧ ∀ j : Fin n, element memory (address L 8) j = x j

/-- Memory at exit holds the new state and the output. Workspace may hold anything. -/
def ExitHoldsExpected : Prop :=
  ∀ (n : ℕ) (L : Dispatch) (memory : Memory) (y x : Fin n → ℤ) (a : ℤ),
    ExitHolds ℚ (updateSpec n) updateBinding L y (a, x) memory ↔
      (∀ j : Fin n, element memory (address L 0) j = a * x j + y j) ∧
        element memory (address L 16) 0 = ∑ j, y j

/-- The kernel is right when memory at exit is the function of memory at launch, for a launch that
meets the precondition. -/
def ComputesExpected : Prop :=
  ∀ (n : ℕ) (L : Dispatch) (before after : Memory),
    let a := (L.kernarg.read 32).toInt
    let y (j : Fin n) : ℤ := element before (address L 0) j
    let x (j : Fin n) : ℤ := element before (address L 8) j
    Computes ℚ (updateSpec n) updateBinding L before after ↔
      (0 < a → (∀ j : Fin n, element after (address L 0) j = a * x j + y j) ∧
        element after (address L 16) 0 = ∑ j, y j)

/-- A specification that does not say where its tensors are has no launch and no result. -/
def NoLayoutExpected : Prop :=
  ∀ (State In Out : Type) (spec : KernelSpec In Out State) (binding : Binding) (L : Dispatch)
    (state : State) (input : In) (memory : Memory), spec.Layout = none →
    ¬LaunchHolds ℚ spec binding L state input memory ∧ ¬ExitHolds ℚ spec binding L state input memory

end AMDGPU.Lowering.Contract
