import Spec.Assert
import AMDGPU.Lowering.Shared.Reflect

/-!
Expected behaviour of source-line assertions, written from their meaning without importing proofs.
An assertion that sets only its place and its claim must claim exactly that for every proof and
every kernel of the file, and must leave the obligation to prove it in place.
-/

namespace AMDGPU.Shared

open Spec Spec.Numerics

/-! ### Values an assertion names -/

/-- The machine values an assertion names are opaque: no proof can use a value for them, so a claim
about them holds only where an execution establishes it. -/
def AssertValuesOpaque : Prop :=
  (opaque_constants% Spec.Assert) = [
    ("Spec.arrivalPhase", "ℕ → ℤ"),
    ("Spec.arrivalPhaseOf", "String → ℕ → String → ℕ → ℤ"),
    ("Spec.blockIdx", "ℕ → ℤ"),
    ("Spec.completedPhases", "ℕ → ℤ"),
    ("Spec.completedPhasesOf", "String → ℕ → String → ℕ → ℤ"),
    ("Spec.ctaOperandAt", "ℕ → ℕ → ℤ"),
    ("Spec.current", "ℕ → ℤ"),
    ("Spec.currentOf", "String → ℕ → String → ℕ → ℤ"),
    ("Spec.exactValueAt", "ℕ → WithBot ℝ"),
    ("Spec.executions", "ℕ → ℤ"),
    ("Spec.executionsIn", "String → ℕ → ℤ"),
    ("Spec.executionsOf", "String → ℕ → String → ℕ → ℤ"),
    ("Spec.executionsPerTile", "String → ℕ → String → ℕ → ℤ"),
    ("Spec.fieldAt", "ℕ → ℕ → ℤ"),
    ("Spec.finalOf", "String → ℕ → String → ℕ → ℕ → ℤ"),
    ("Spec.gridDim", "ℕ → ℤ"),
    ("Spec.loopIteration", "ℤ"),
    ("Spec.operandAt", "ℕ → ℕ → ℤ"),
    ("Spec.ownIndex", "ℤ"),
    ("Spec.registerAtPtx", "ℕ → ℕ → ℤ"),
    ("Spec.registerOf", "String → ℕ → String → ℕ → ℕ → ℤ"),
    ("Spec.src", "String → ℤ"),
    ("Spec.srcAt", "String → ℤ → ℤ"),
    ("Spec.swizzle", "ℕ → ℕ → ℤ → ℤ → ℤ"),
    ("Spec.threadIdx", "ℕ → ℤ"),
    ("Spec.tileIteration", "ℤ"),
    ("Spec.valueAt", "ℕ → ℤ"),
    ("Spec.valueAtIteration", "String → ℕ → String → ℕ → ℤ"),
    ("Spec.valueAtIterationInCta", "String → ℕ → String → ℕ → ℕ → ℤ"),
    ("Spec.valueAtIterationPtx", "ℕ → ℤ"),
    ("Spec.valueAtWrite", "ℕ → ℕ → ℤ"),
    ("Spec.valueIn", "String → ℕ → ℤ"),
    ("Spec.valueOf", "String → ℕ → String → ℕ → ℤ"),
    ("Spec.valueOfWrite", "String → ℕ → String → ℕ → ℕ → ℤ"),
    ("Spec.valueOperandAt", "ℕ → ℕ → ℤ")]

/-- A machine value named at the type it is ascribed. -/
structure Named {α : Type} (value : α) : Prop where

/-- The same values as terms. Each name must exist at its type wherever this statement is checked, so
a replay of the compiled files also fails when `Spec.Assert` changes one. -/
def AssertValueTypesExpected : Prop :=
  Named (Spec.arrivalPhase : ℕ → ℤ) ∧
  Named (Spec.arrivalPhaseOf : String → ℕ → String → ℕ → ℤ) ∧
  Named (Spec.blockIdx : ℕ → ℤ) ∧
  Named (Spec.completedPhases : ℕ → ℤ) ∧
  Named (Spec.completedPhasesOf : String → ℕ → String → ℕ → ℤ) ∧
  Named (Spec.ctaOperandAt : ℕ → ℕ → ℤ) ∧
  Named (Spec.current : ℕ → ℤ) ∧
  Named (Spec.currentOf : String → ℕ → String → ℕ → ℤ) ∧
  Named (Spec.exactValueAt : ℕ → WithBot ℝ) ∧
  Named (Spec.executions : ℕ → ℤ) ∧
  Named (Spec.executionsIn : String → ℕ → ℤ) ∧
  Named (Spec.executionsOf : String → ℕ → String → ℕ → ℤ) ∧
  Named (Spec.executionsPerTile : String → ℕ → String → ℕ → ℤ) ∧
  Named (Spec.fieldAt : ℕ → ℕ → ℤ) ∧
  Named (Spec.finalOf : String → ℕ → String → ℕ → ℕ → ℤ) ∧
  Named (Spec.gridDim : ℕ → ℤ) ∧
  Named (Spec.loopIteration : ℤ) ∧
  Named (Spec.operandAt : ℕ → ℕ → ℤ) ∧
  Named (Spec.ownIndex : ℤ) ∧
  Named (Spec.registerAtPtx : ℕ → ℕ → ℤ) ∧
  Named (Spec.registerOf : String → ℕ → String → ℕ → ℕ → ℤ) ∧
  Named (Spec.src : String → ℤ) ∧
  Named (Spec.srcAt : String → ℤ → ℤ) ∧
  Named (Spec.swizzle : ℕ → ℕ → ℤ → ℤ → ℤ) ∧
  Named (Spec.threadIdx : ℕ → ℤ) ∧
  Named (Spec.tileIteration : ℤ) ∧
  Named (Spec.valueAt : ℕ → ℤ) ∧
  Named (Spec.valueAtIteration : String → ℕ → String → ℕ → ℤ) ∧
  Named (Spec.valueAtIterationInCta : String → ℕ → String → ℕ → ℕ → ℤ) ∧
  Named (Spec.valueAtIterationPtx : ℕ → ℤ) ∧
  Named (Spec.valueAtWrite : ℕ → ℕ → ℤ) ∧
  Named (Spec.valueIn : String → ℕ → ℤ) ∧
  Named (Spec.valueOf : String → ℕ → String → ℕ → ℤ) ∧
  Named (Spec.valueOfWrite : String → ℕ → String → ℕ → ℕ → ℤ) ∧
  Named (Spec.valueOperandAt : ℕ → ℕ → ℤ)

/-- A kernel parameter and a compiled constant are both the source variable of that name. -/
def SourceNamesExpected : Prop := ∀ name : String, param name = src name ∧ constant name = src name

/-! ### Assertions -/

/-- An assertion with only a place and a claim is a cut of its line's own value for every proof of
every kernel of the file. It has no contract, so it must be proved, and no case split, abstraction,
range or numeric assumption is added. -/
def AssertDefaultsExpected : Prop :=
  ∀ (file : String) (line : ℕ) (claim : ℤ → Prop),
    let written : KernelAssert := { file, line, holds := claim }
    written.holds = claim ∧ written.contract = none ∧ written.goal = .holds ∧
    written.proveBy = .integers ∧ written.proofs = [] ∧ written.kernels = [] ∧
    written.signed = true ∧ written.operand = none ∧ written.final = none ∧
    written.inlinedAt = none ∧ written.ptx = [] ∧ written.load = none ∧ written.write = none ∧
    written.cases = [] ∧ written.facts = [] ∧ written.before = none ∧
    written.holdsExact.isNone ∧ written.exactRange = none ∧ written.zeroOrAtLeast = none ∧
    written.ghost = false ∧ written.openBranch = false ∧ written.shift = false ∧
    written.weightedAverage = false ∧ written.readsInDomain = false ∧
    written.expandReads = false ∧ written.byBitvector = false ∧ written.stepwise = false

/-- The second event of an order names a line, the related threads and no proof hint. -/
def BeforeDefaultsExpected : Prop :=
  ∀ (file : String) (line : ℕ) (threads : ℕ → ℕ → Bool),
    let written : Before := { file, line, threads }
    written.inlinedAt = none ∧ written.via = [] ∧ written.threads = threads

/-- The goals, provers and proofs are pairwise different choices, and an unspecified choice is the
ordinary one. -/
def AssertChoicesExpected : Prop :=
  (default : AssertGoal) = .holds ∧ (default : AssertProver) = .integers ∧
  ([.holds, .finalValue, .tiles, .countOrder, .splitIterations, .splitTiles, .through, .readCells,
    .invariant, .count, .runOrder] : List AssertGoal).Pairwise (fun a b => (a == b) = false) ∧
  ([.dlf, .race, .functional, .numerics] : List AssertUse).Pairwise (fun a b => (a == b) = false) ∧
  ((AssertProver.integers == .rewrite) = false)

/-! ### Covers -/

/-- A cover relates `n` integers: its domain is a proposition of them, its witness a workgroup and an
iteration, its facts proved propositions, its writers conditions with the tuples that write. -/
def CoverTypesExpected : Prop :=
  CoverDomain 0 = Prop ∧ CoverDomain 2 = (ℤ → ℤ → Prop) ∧
  CoverWitness 0 = (ℤ × ℤ) ∧ CoverWitness 2 = (ℤ → ℤ → ℤ × ℤ) ∧
  CoverFacts 0 = List { p : Prop // p } ∧ CoverFacts 2 = (ℤ → ℤ → List { p : Prop // p }) ∧
  CoverWriters 0 = List (Prop × List ℤ) ∧ CoverWriters 2 = (ℤ → ℤ → List (Prop × List ℤ))

/-- A cover with only values and a domain claims neither uniqueness nor a loop, and carries no
witness: the claim is still to be proved. -/
def CoverDefaultsExpected : Prop :=
  ∀ (file : String) (line : ℕ) (domain : ℤ → Prop),
    let place : CoverAt := { file, line }
    let written : KernelCover := { values := [[place]], domain := domain }
    place.inlinedAt = none ∧ place.ptx = [] ∧ written.domain = domain ∧
    written.bijective = false ∧ written.perIteration = false ∧ written.witness.isNone ∧
    written.facts.isNone ∧ written.writers.isNone

/-- A writer set names one output, the number of its coordinates, and for each element the tuples whose
writes may change it, each with its condition. It has no other part, and a cover keeps it as given.
Here output 1 is a matrix whose rows from `rows` on belong to the next group's tile. -/
def CoverWriterSetExpected : Prop :=
  (∀ (output rank : ℕ) (writers : CoverWriters rank),
    let set : CoverWriterSet := { output, rank, writers }
    set.output = output ∧ set.rank = rank ∧ set.writers = writers ∧
    ∀ cover : KernelCover, { cover with writers := some set }.writers = some set) ∧
  (∀ set : CoverWriterSet, set = ⟨set.output, set.rank, set.writers⟩) ∧
  ∀ rows : ℤ,
    let tiles : ℤ → ℤ → List (Prop × List ℤ) := fun m n =>
      [(m < rows, [0, m, n]), (rows ≤ m, [1, m - rows, n])]
    let set : CoverWriterSet := { output := 1, rank := 2, writers := tiles }
    set.output = 1 ∧ set.rank = 2 ∧
    (show ℤ → ℤ → List (Prop × List ℤ) from set.writers) 5 7 =
      [(5 < rows, [0, 5, 7]), (rows ≤ 5, [1, 5 - rows, 7])]

/-! ### Shared buffers -/

/-- A buffer assertion without a format or width is of binary32 elements of four bytes. -/
def BufferAssertDefaultsExpected : Prop :=
  ∀ (file buffer : String) (line : ℕ) (base elements : ℤ) (coords : ℤ → Fin 1 → ℤ)
    (domain : (Fin 1 → ℤ) → Prop) (claim : (Fin 1 → ℤ) → ℚ → Prop),
    let written : KernelBufferAssert ℚ 1 :=
      { file, line, buffer, base, elements, coords, domain, holds := claim }
    written.width = 4 ∧ written.format = .fp32 ∧
    8 * written.width = 1 + written.format.ebits + written.format.mbits ∧
    written.holds = claim ∧ written.domain = domain ∧ written.coords = coords ∧
    written.readsInDomain = false ∧ written.ptx = []

/-- Assertions over a specification are functions of its state and inputs, in that order. -/
def AssertsOverSpecExpected : Prop :=
  ∀ (In Out State : Type) (spec : KernelSpec In Out State),
    Asserts spec = (State → In → List KernelAssert) ∧
    Covers spec = (State → In → List KernelCover) ∧
    BufferAsserts spec ℚ 2 = (State → In → List (KernelBufferAssert ℚ 2))

end AMDGPU.Shared
