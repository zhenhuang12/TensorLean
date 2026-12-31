import AMDGPU.AITER.BwdPreprocessCheck
import AMDGPU.AITER.BwdPreprocessParts

/-!
From the checks of a code object to what its certificate exports. `serve_goals` states the six
declarations of each of the four Goals under names of their own, and `serves` for every variant and config
that AITER compiles to the code object.
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared

open Lean
open _root_.AMDGPU.AITER.BwdPreprocess.Select
open _root_.AMDGPU.AITER.BwdPreprocess.Addresses (Shape sharing)

deriving instance DecidableEq for Shape

/-- The code object serves the calls of each listed variant and config. -/
def ServesEach (uses : List (Variant × Config)) (target : Target) (words descriptor : List Nat)
    (kernargs : List (Nat × Nat)) (num_warps shared : Nat) : Prop :=
  ∀ use ∈ uses, use.1 ∈ served ∧ use.2 ∈ allConfigs target ∧
    Serves Launch.Within2GB use.1 use.2 target words descriptor kernargs num_warps shared

/-- The uses are what the shape of the checks stands for. -/
def usesOk (shape : Shape) (target : Target) (uses : List (Variant × Config)) : Bool :=
  uses.all fun use => decide (use.1 ∈ served ∧ use.2 ∈ allConfigs target ∧ use.2.numWarps = shape.waves ∧
    Shape.of use.1 use.2 shape.preloaded = shape)

section

variable {shape : Shape} {target : Target} {words descriptor : List Nat} {kernargs : List (Nat × Nat)}
  {kernargBytes shared : Nat} {last : Symbolic.SymPoint} {events : List Symbolic.Event} {tree : DotTree}
  {rows : List Nat}
  (checks : shape.Checks target words descriptor kernargs kernargBytes shared sharing last events tree rows)
include checks

theorem ServesEach.of_checks {uses : List (Variant × Config)} (ok : usesOk shape target uses = true) :
    ServesEach uses target words descriptor kernargs shape.waves shared := by
  intro use member
  obtain ⟨known, listed, waves, same⟩ := of_decide_eq_true (List.all_eq_true.mp ok use member)
  refine ⟨known, listed, ?_⟩
  rw [← waves]
  rw [← same] at checks
  exact checks.serves listed

theorem Part.of_checks {uses : List (Variant × Config)} {variant : Variant} {config : Config}
    (ok : usesOk shape target uses = true) (use : (variant, config) ∈ uses)
    (sample : Sample.works variant kernargs kernargBytes shape.preloaded = true) :
    Part Launch.Within2GB target words descriptor kernargs shape.waves shared := by
  obtain ⟨known, listed, waves, -⟩ := of_decide_eq_true (List.all_eq_true.mp ok _ use)
  have serves := (ServesEach.of_checks checks ok _ use).2.2
  rw [← waves] at serves ⊢
  refine Part.of_serves known listed serves fun abi launchable firmware => ?_
  rw [checks.abi] at launchable
  cases launchable
  exact Sample.exists_applies listed sample firmware

end

/-- `serve_goals checks shape uses` needs `target`, `words`, `descriptor` and `kernargs` in scope. The
first use is the one whose launches the declarations describe. -/
macro "serve_goals " checks:ident shape:ident uses:ident waves:num shared:num : command => do
  let arguments : Array Term := #[mkIdent `target, mkIdent `words, mkIdent `descriptor, mkIdent `kernargs,
    waves, shared]
  let parts := mkIdent `parts
  let mut commands := #[
    ← `(theorem $(mkIdent `usesOk) : usesOk $shape $(mkIdent `target) $uses = true := by decide +kernel),
    ← `(theorem $(mkIdent `serves) : ServesEach $uses $arguments* :=
      ServesEach.of_checks $checks $(mkIdent `usesOk)),
    ← `(theorem $parts : Part Launch.Within2GB $arguments* :=
      Part.of_checks (variant := (List.head $uses (by decide)).1) (config := (List.head $uses (by decide)).2)
        $checks $(mkIdent `usesOk) (List.head_mem (by decide)) (by decide +kernel))]
  for goal in ["d091f5de45", "sm100_2f93d3fb32", "sm100_f64cc1f00b", "sm90_0fe11858d3"] do
    let named (declaration : Name) : Ident := mkIdent (Name.mkSimple goal ++ declaration)
    commands := commands ++ #[
      ← `(theorem $(named `drf_holds) : EveryLaunch Launch.Within2GB DataRaceFree $arguments* :=
        Part.drf_holds $parts),
      ← `(theorem $(named `dlf_all_ctas) : EveryLaunch Launch.Within2GB Terminates $arguments* :=
        Part.dlf_all_ctas $parts),
      ← `(theorem $(named `writes_land) : EveryLaunch Launch.Within2GB WritesLand $arguments* :=
        Part.writes_land $parts),
      ← `(theorem $(named `frame_and_footprint) : EveryLaunch Launch.Within2GB FrameAndFootprint $arguments* :=
        Part.frame_and_footprint $parts),
      ← `(theorem $(named `final_values) : FinalValues Launch.Within2GB $arguments* :=
        Part.final_values $parts),
      ← `(theorem $(named `write_fits) : EveryLaunch Launch.Within2GB WriteErrorsFit $arguments* :=
        Part.write_fits $parts)]
  return ⟨mkNullNode commands⟩

end AMDGPU.AITER.BwdPreprocess.Shared
