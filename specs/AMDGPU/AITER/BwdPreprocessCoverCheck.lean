import AMDGPU.AITER.BwdPreprocessCoverSound
import AMDGPU.Symbolic.Evaluate

/-!
`check_addresses name waves shape target words` proves `name : shape.Covered target words last events`.
Compiled code runs the program and the check, and stores the symbolic run and the cover of each wave as
literals. The kernel computes each of them again in a declaration of its own, so its memory is that of
the run or of one wave. `BwdPreprocessCoverSound` says what the result means for a launch.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Lean Symbolic Symbolic.Checked

deriving instance ToExpr for Cover

theorem Shape.Covered.of_waves {s : Shape} {target : Target} {words : List Nat} {last : SymPoint}
    {events : List Event} (traced : trace target .standard words 64 = some (last, events))
    (facts : (s.preloaded.ble 16 && Checked.ordered last.regs.graph) = true) {numbers : List Nat}
    (range : List.range s.waves = numbers) {covers : List Cover} {cover : Cover}
    (each : List.Forall₂ (fun wave cover => s.waveCover last.regs.graph events wave = some cover)
      numbers covers)
    (total : ((joinAll covers).map fun total => decide (total = cover) && s.full total) = some true) :
    s.Covered target words last events := by
  rw [Bool.and_eq_true] at facts
  obtain ⟨total', joined, checks⟩ := Option.map_eq_some_iff.mp total
  rw [Bool.and_eq_true, decide_eq_true_eq] at checks
  obtain ⟨rfl, full⟩ := checks
  subst range
  exact ⟨traced, facts.1, facts.2, covers, _, each, joined, full⟩

/-- A successful result, or an error that names the part. -/
def orFail {α : Type} (part : String) : Option α → Except String α
  | some value => .ok value
  | none => .error s!"{part} is not accepted"

macro "check_addresses " name:ident waves:num shape:term:max target:term:max words:term:max : command => do
  let part (suffix : String) : Ident := mkIdent (name.getId ++ .mkSimple suffix)
  let run := part "run"
  let cover (wave : Nat) := part s!"cover{wave}"
  let covered (wave : Nat) := part s!"wave{wave}"
  let waves := List.range waves.getNat
  let mut commands := #[
    ← `(evaluate_def $run := orFail "the run" (trace $target .standard $words 64)),
    ← `(theorem $(part "traced") : trace $target .standard $words 64 = some $run := by kernel_rfl)]
  for wave in waves do
    let number := Syntax.mkNumLit (toString wave)
    let result := Syntax.mkStrLit s!"wave {wave}"
    commands := commands.push (← `(evaluate_def $(cover wave) :=
      orFail $result (Shape.waveCover $shape ($run).1.regs.graph ($run).2 $number)))
    commands := commands.push (← `(theorem $(covered wave) :
      Shape.waveCover $shape ($run).1.regs.graph ($run).2 $number = some $(cover wave) := by kernel_rfl))
  let numbers := waves.toArray.map fun wave => Syntax.mkNumLit (toString wave)
  let covers := waves.toArray.map cover
  let mut each ← `(List.Forall₂.nil)
  for wave in waves.reverse do
    each ← `(List.Forall₂.cons $(covered wave) $each)
  commands := commands.push (← `(evaluate_def $(part "total") :=
    orFail "the program" (joinAll [$[$covers],*])))
  commands := commands.push (← `(theorem $name : Shape.Covered $shape $target $words ($run).1 ($run).2 :=
    Shape.Covered.of_waves (numbers := [$[$numbers],*]) (covers := [$[$covers],*]) (cover := $(part "total"))
      $(part "traced") (by kernel_rfl) (by kernel_rfl) $each (by kernel_rfl)))
  -- The run and its events are long lists, and evaluation descends once per entry.
  return ⟨mkNullNode (← commands.mapM fun command => `(command| set_option maxRecDepth 100000 in $command))⟩

end AMDGPU.AITER.BwdPreprocess.Addresses
