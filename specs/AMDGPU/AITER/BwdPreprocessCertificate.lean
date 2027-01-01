import AMDGPU.AITER.BwdPreprocessLongest
import AMDGPU.AITER.BwdPreprocessParts
import AMDGPU.AITER.BwdPreprocessSharedGoal

/-!
From the checks of a code object to what its certificate exports. `serve_goals` states the six
declarations of each of the four Goals under names of their own, and `serves` and `serves_places` for every
variant and config that AITER compiles to the code object.
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared

open Lean
open _root_.AMDGPU.AITER.BwdPreprocess.Select
open _root_.AMDGPU.AITER.BwdPreprocess.Addresses

deriving instance DecidableEq for Shape

/-- The code object serves the calls of each listed variant and config. -/
def ServesEach (uses : List (Variant × Config)) (target : Target) (words descriptor : List Nat)
    (kernargs : List (Nat × Nat)) (num_warps shared : Nat) : Prop :=
  ∀ use ∈ uses, use.1 ∈ served ∧ use.2 ∈ allConfigs target ∧
    Serves Launch.Within2GB use.1 use.2 target words descriptor kernargs num_warps shared

/-- The position of a variant in `variants` and of a config in `allConfigs target`. -/
def placeOf (target : Target) (use : Variant × Config) : Nat × Nat :=
  (variants.idxOf use.1, (allConfigs target).idxOf use.2)

theorem ServesEach.places {uses : List (Variant × Config)} {target : Target} {words descriptor : List Nat}
    {kernargs : List (Nat × Nat)} {num_warps shared : Nat} (some : uses ≠ [])
    (serves : ServesEach uses target words descriptor kernargs num_warps shared) :
    SharedGoal.ServesPlaces target words descriptor kernargs num_warps shared (uses.map (placeOf target)) := by
  refine ⟨by simpa using some, fun place member => ?_⟩
  obtain ⟨use, listed, rfl⟩ := List.mem_map.mp member
  obtain ⟨known, config, holds⟩ := serves use listed
  have variant : use.1 ∈ variants := by
    simp only [served, reachable, List.mem_filter] at known
    exact known.1.1
  exact ⟨use.1, use.2, List.getElem?_idxOf variant, known, List.getElem?_idxOf config, holds⟩

/-- The uses are what the shape of the checks stands for. -/
def usesOk (shape : Shape) (target : Target) (uses : List (Variant × Config)) : Bool :=
  uses.all fun use => decide (use.1 ∈ served ∧ use.2 ∈ allConfigs target ∧ use.2.numWarps = shape.waves ∧
    Shape.of use.1 use.2 shape.preloaded shape.wide = shape)

section

variable {shape : Shape} {target : Target} {words descriptor : List Nat} {kernargs : List (Nat × Nat)}
  {kernargBytes shared : Nat} (accepted : shape.Accepted target words descriptor kernargs kernargBytes shared)
include accepted

theorem ServesEach.of_checks {uses : List (Variant × Config)} (ok : usesOk shape target uses = true) :
    ServesEach uses target words descriptor kernargs shape.waves shared := by
  intro use member
  obtain ⟨known, listed, waves, same⟩ := of_decide_eq_true (List.all_eq_true.mp ok use member)
  refine ⟨known, listed, ?_⟩
  rw [← waves]
  exact accepted.serves listed same

theorem Part.of_checks {uses : List (Variant × Config)} {variant : Variant} {config : Config}
    (ok : usesOk shape target uses = true) (use : (variant, config) ∈ uses)
    (sample : Sample.works variant shape.wide kernargs kernargBytes shape.preloaded = true) :
    Part Launch.Within2GB target words descriptor kernargs shape.waves shared := by
  obtain ⟨known, listed, waves, -⟩ := of_decide_eq_true (List.all_eq_true.mp ok _ use)
  have serves := (ServesEach.of_checks accepted ok _ use).2.2
  rw [← waves] at serves ⊢
  refine Part.of_at known listed (PartAt.of_serves serves fun abi launchable firmware => ?_)
  rw [accepted.abi] at launchable
  cases launchable
  exact Sample.exists_applies listed sample firmware

/-- Every use has the declarations of a Goal. -/
theorem PartAt.of_checks {uses : List (Variant × Config)} (ok : usesOk shape target uses = true)
    (samples : uses.all (fun use => Sample.works use.1 shape.wide kernargs kernargBytes shape.preloaded) = true) :
    ∀ use ∈ uses, PartAt target words descriptor kernargs shape.waves shared use.1 use.2 := by
  intro use member
  obtain ⟨-, listed, waves, -⟩ := of_decide_eq_true (List.all_eq_true.mp ok use member)
  have serves := (ServesEach.of_checks accepted ok use member).2.2
  rw [← waves] at serves ⊢
  refine PartAt.of_serves serves fun abi launchable firmware => ?_
  rw [accepted.abi] at launchable
  cases launchable
  exact Sample.exists_applies listed (List.all_eq_true.mp samples use member) firmware

end

/-- A claim about every use is one about the places of the uses. -/
theorem at_places {uses : List (Variant × Config)} {target : Target} {places : List (Nat × Nat)}
    {claim : Variant → Config → Prop} (some : uses ≠ [])
    (known : ∀ use ∈ uses, use.1 ∈ served ∧ use.2 ∈ allConfigs target)
    (same : uses.map (placeOf target) = places) (holds : ∀ use ∈ uses, claim use.1 use.2) :
    PlacedGoal.AtPlaces target places claim := by
  subst same
  refine ⟨by simpa using some, fun place member => ?_⟩
  obtain ⟨use, listed, rfl⟩ := List.mem_map.mp member
  obtain ⟨served, config⟩ := known use listed
  have variant : use.1 ∈ variants := by
    simp only [Select.served, reachable, List.mem_filter] at served
    exact served.1.1
  exact ⟨use.1, use.2, List.getElem?_idxOf variant, served, List.getElem?_idxOf config, holds use listed⟩

section

open _root_.AMDGPU.Symbolic _root_.AMDGPU.Symbolic.Checked

variable {s : Shape} {target : Target} {words descriptor descriptor' : List Nat}
  {kernargs kernargs' : List (Nat × Nat)} {kernargBytes kernargBytes' shared : Nat} {last : SymPoint}
  {events : List Event}

/-- More bytes of kernel arguments admit every scalar load that fewer admit. -/
theorem scalarOk_mono (more : kernargBytes ≤ kernargBytes') {event : Event}
    (ok : s.scalarOk last.regs.graph kernargBytes event = true) :
    s.scalarOk last.regs.graph kernargBytes' event = true := by
  unfold Shape.scalarOk at ok ⊢
  split at ok
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at ok ⊢
    exact ⟨ok.1, ok.2.imp_left fun inside => ⟨inside.1, inside.2.1, inside.2.2.trans more⟩⟩
  · exact ok
  · rfl

theorem scalars_mono (more : Nat.ble kernargBytes kernargBytes' = true)
    (ok : events.all (s.scalarOk last.regs.graph kernargBytes) = true) :
    events.all (s.scalarOk last.regs.graph kernargBytes') = true :=
  List.all_eq_true.mpr fun event member =>
    scalarOk_mono (Nat.le_of_ble_eq_true more) (List.all_eq_true.mp ok event member)

/-- A varlen kernel does not read `max_seqlen_q`, so its checks hold whether that is an argument or not. -/
theorem Checks.longest {share : Nat} {tree : DotTree} {rows : List Nat} (varlen : s.varlen = true) (one : Bool)
    (checks : s.Checks target words descriptor kernargs kernargBytes shared share last events tree rows)
    (abi : launchAbi descriptor' shared = .ok ((s.withLongest one).abi kernargBytes' shared))
    (arguments : ∃ hidden, kernargs' = (s.withLongest one).kernargs ++ hidden)
    (prologue : prologueOk target .standard words 64 s.preloaded kernargBytes' = true)
    (more : Nat.ble kernargBytes kernargBytes' = true) :
    (s.withLongest one).Accepted target words descriptor' kernargs' kernargBytes' shared :=
  Shape.Checks.accepted (share := share) (tree := tree) (rows := rows) {
    abi, arguments, prologue
    code := checks.code
    preloads := checks.preloads
    lds := checks.lds
    addresses := checks.addresses.longest varlen one
    scalar := scalars_mono more checks.scalar
    reduces := fun wave less => (Shape.waveReduces_longest varlen one ..).trans (checks.reduces wave less)
    tree := checks.tree }

theorem RoundChecks.longest {places : Places} {rounds : List Round} {reduction : Reduction} {sums : List Nat}
    (varlen : s.varlen = true) (one : Bool)
    (checks : s.RoundChecks target words descriptor kernargs kernargBytes shared last events places rounds
      reduction sums)
    (abi : launchAbi descriptor' shared = .ok ((s.withLongest one).abi kernargBytes' shared))
    (arguments : ∃ hidden, kernargs' = (s.withLongest one).kernargs ++ hidden)
    (prologue : prologueOk target .standard words 64 s.preloaded kernargBytes' = true)
    (more : Nat.ble kernargBytes kernargBytes' = true) :
    (s.withLongest one).Accepted target words descriptor' kernargs' kernargBytes' shared :=
  Shape.RoundChecks.accepted (places := places) (rounds := rounds) (reduction := reduction) (sums := sums) {
    abi, arguments, prologue
    numbers := checks.numbers
    listed := checks.listed
    joins := checks.joins
    levels := checks.levels
    whole := checks.whole
    reduces := fun wave less round listed => by
      rw [Shape.uniform_longest, Shape.factors_longest varlen, Shape.roundReduces_longest]
      exact checks.reduces wave less round listed
    code := checks.code
    preloads := checks.preloads
    finished := checks.finished
    timely := checks.timely
    addresses := checks.addresses.longest varlen one
    scalar := scalars_mono more checks.scalar
    tree := checks.tree
    deltas := fun wave less => by
      rw [Shape.uniform_longest, Shape.deltaOk_longest varlen]
      exact checks.deltas wave less }

/-- The checks of a code object hold for one with the same code. Only its descriptor and its kernel arguments
are looked at again. For a varlen kernel the second code object may differ in whether `max_seqlen_q` is an
argument. -/
theorem Checks.share {s' : Shape} {share : Nat} {tree : DotTree} {rows : List Nat}
    (checks : s.Checks target words descriptor kernargs kernargBytes shared share last events tree rows)
    (same : s' = s ∨ s.varlen = true ∧ s' = s.withLongest s'.oneLongest)
    (abi : launchAbi descriptor' shared = .ok (s'.abi kernargBytes' shared))
    (arguments : ∃ hidden, kernargs' = s'.kernargs ++ hidden)
    (prologue : prologueOk target .standard words 64 s'.preloaded kernargBytes' = true)
    (more : Nat.ble kernargBytes kernargBytes' = true) :
    s'.Accepted target words descriptor' kernargs' kernargBytes' shared := by
  rcases same with rfl | ⟨varlen, same⟩
  · exact Shape.Checks.accepted { checks with abi, arguments, prologue, scalar := scalars_mono more checks.scalar }
  · rw [same] at abi arguments prologue ⊢
    exact Checks.longest varlen _ checks abi arguments prologue more

theorem RoundChecks.share {s' : Shape} {places : Places} {rounds : List Round} {reduction : Reduction}
    {sums : List Nat}
    (checks : s.RoundChecks target words descriptor kernargs kernargBytes shared last events places rounds
      reduction sums)
    (same : s' = s ∨ s.varlen = true ∧ s' = s.withLongest s'.oneLongest)
    (abi : launchAbi descriptor' shared = .ok (s'.abi kernargBytes' shared))
    (arguments : ∃ hidden, kernargs' = s'.kernargs ++ hidden)
    (prologue : prologueOk target .standard words 64 s'.preloaded kernargBytes' = true)
    (more : Nat.ble kernargBytes kernargBytes' = true) :
    s'.Accepted target words descriptor' kernargs' kernargBytes' shared := by
  rcases same with rfl | ⟨varlen, same⟩
  · exact Shape.RoundChecks.accepted
      { checks with abi, arguments, prologue, scalar := scalars_mono more checks.scalar }
  · rw [same] at abi arguments prologue ⊢
    exact RoundChecks.longest varlen _ checks abi arguments prologue more

end

/-- `share_checks checks source.checks shape kernargBytes shared` proves `checks.accepted` for a code object
whose code is that of `source`, with `target`, `words`, `descriptor` and `kernargs` in scope. -/
macro "share_checks " name:ident source:ident shape:ident kernargBytes:num shared:num : command =>
  `(set_option maxRecDepth 100000 in
    theorem $(mkIdent (name.getId ++ `accepted)) : Shape.Accepted $shape $(mkIdent `target) $(mkIdent `words)
        $(mkIdent `descriptor) $(mkIdent `kernargs) $kernargBytes $shared :=
      Checks.share $source (by decide +kernel) (by kernel_rfl)
        ⟨List.drop (List.length (Shape.kernargs $shape)) $(mkIdent `kernargs), by kernel_rfl⟩
        (by kernel_rfl) (by kernel_rfl))

/-- `share_checks` for a source with several barriers. -/
macro "share_rounds " name:ident source:ident shape:ident kernargBytes:num shared:num : command =>
  `(set_option maxRecDepth 100000 in
    theorem $(mkIdent (name.getId ++ `accepted)) : Shape.Accepted $shape $(mkIdent `target) $(mkIdent `words)
        $(mkIdent `descriptor) $(mkIdent `kernargs) $kernargBytes $shared :=
      RoundChecks.share $source (by decide +kernel) (by kernel_rfl)
        ⟨List.drop (List.length (Shape.kernargs $shape)) $(mkIdent `kernargs), by kernel_rfl⟩
        (by kernel_rfl) (by kernel_rfl))

/-- `serve_goals checks shape uses` needs `target`, `words`, `descriptor` and `kernargs` in scope. The
first use is the one whose launches the declarations describe. -/
macro "serve_goals " checks:ident shape:ident uses:ident waves:num shared:num : command => do
  let arguments : Array Term := #[mkIdent `target, mkIdent `words, mkIdent `descriptor, mkIdent `kernargs,
    waves, shared]
  let parts := mkIdent `parts
  let accepted := mkIdent (checks.getId ++ `accepted)
  let mut commands := #[
    ← `(theorem $(mkIdent `usesOk) : usesOk $shape $(mkIdent `target) $uses = true := by decide +kernel),
    ← `(theorem $(mkIdent `serves) : ServesEach $uses $arguments* :=
      ServesEach.of_checks $accepted $(mkIdent `usesOk)),
    ← `(theorem $(mkIdent `serves_places) : SharedGoal.ServesPlaces $arguments*
        (List.map (placeOf $(mkIdent `target)) $uses) :=
      ServesEach.places (by decide) $(mkIdent `serves)),
    ← `(theorem $parts : Part Launch.Within2GB $arguments* :=
      Part.of_checks (variant := (List.head $uses (by decide)).1) (config := (List.head $uses (by decide)).2)
        $accepted $(mkIdent `usesOk) (List.head_mem (by decide)) (by decide +kernel))]
  for goal in ["d091f5de45", "sm100_2f93d3fb32", "sm100_f64cc1f00b", "sm90_0fe11858d3"] do
    let named (declaration : Name) : Ident := mkIdent (Name.mkSimple goal ++ declaration)
    commands := commands ++ #[
      ← `(theorem $(named `drf_holds) : SharedGoal.DataRaceFree $arguments* :=
        Part.drf_holds $parts),
      ← `(theorem $(named `dlf_all_ctas) : SharedGoal.Terminates $arguments* :=
        Part.dlf_all_ctas $parts),
      ← `(theorem $(named `writes_land) : SharedGoal.WritesLand $arguments* :=
        Part.writes_land $parts),
      ← `(theorem $(named `frame_and_footprint) : SharedGoal.FrameAndFootprint $arguments* :=
        Part.frame_and_footprint $parts),
      ← `(theorem $(named `final_values) : SharedGoal.FinalValues $arguments* :=
        Part.final_values $parts),
      ← `(theorem $(named `write_fits) : SharedGoal.WriteErrorsFit $arguments* :=
        Part.write_fits $parts)]
  return ⟨mkNullNode commands⟩

/-- `place_goals checks shape uses places waves shared` needs what `serve_goals` left in scope. It states the six
declarations of each Goal for every use, whose positions are `places`. -/
macro "place_goals " checks:ident shape:ident uses:ident places:term:max waves:num shared:num : command => do
  let arguments : Array Term := #[mkIdent `target, mkIdent `words, mkIdent `descriptor, mkIdent `kernargs,
    waves, shared]
  let accepted := mkIdent (checks.getId ++ `accepted)
  let partsAt := mkIdent `parts_at
  let places_eq := mkIdent `places_eq
  let mut commands := #[
    ← `(theorem $partsAt : ∀ use ∈ $uses, PartAt $arguments* use.1 use.2 :=
      PartAt.of_checks (shape := $shape) $accepted $(mkIdent `usesOk) (by decide +kernel)),
    ← `(theorem $places_eq : List.map (placeOf $(mkIdent `target)) $uses = $places := by decide +kernel)]
  for goal in ["d091f5de45", "sm100_2f93d3fb32", "sm100_f64cc1f00b", "sm90_0fe11858d3"] do
    for (declaration, statement, part) in [
        (`drf_holds, ``PlacedGoal.DataRaceFree, ``PartAt.drf_holds),
        (`dlf_all_ctas, ``PlacedGoal.Terminates, ``PartAt.dlf_all_ctas),
        (`writes_land, ``PlacedGoal.WritesLand, ``PartAt.writes_land),
        (`frame_and_footprint, ``PlacedGoal.FrameAndFootprint, ``PartAt.frame_and_footprint),
        (`final_values, ``PlacedGoal.FinalValues, ``PartAt.final_values),
        (`write_fits, ``PlacedGoal.WriteErrorsFit, ``PartAt.write_fits)] do
      let name := mkIdent (`Placed ++ Name.mkSimple goal ++ declaration)
      commands := commands.push (← `(theorem $name : $(mkIdent statement) $arguments* $places :=
        at_places (by decide) (fun use member => ⟨($(mkIdent `serves) use member).1, ($(mkIdent `serves) use member).2.1⟩)
          $places_eq fun use member => $(mkIdent part) ($partsAt use member)))
  return ⟨mkNullNode commands⟩

end AMDGPU.AITER.BwdPreprocess.Shared
