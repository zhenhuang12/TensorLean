import AMDGPU.AITER.BwdPreprocessCheck
import AMDGPU.AITER.BwdPreprocessLevelsSound

/-!
`check_rounds name waves rounds shape target words descriptor kernargs kernargBytes shared` proves
`name : shape.RoundChecks target words descriptor kernargs kernargBytes shared ..` for a code object with
several barriers, whose LDS is written in `rounds` intervals. `Shape.RoundChecks.serves` derives
`Shared.Serves`. Compiled code finds the rounds, the partial sums and the levels, and the kernel checks each
wave and each round in a declaration of its own.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Lean Symbolic Symbolic.Checked

deriving instance ToExpr for Round
deriving instance ToExpr for Reduction

namespace Shape

/-- For each interval the number of nodes that need no later LDS. -/
def boundsOf (last : SymPoint) : List Nat :=
  let G := last.regs.graph
  (List.range (last.interval + 1)).map fun interval =>
    ((List.range G.size).find? fun id => (G.get id).any fun node => !node.op.settledBy interval).getD G.size

/-- The partial sums of the words that the last interval loads. -/
def sumsOf (last : SymPoint) (reduction : Reduction) : Option (List Nat) := do
  let level ← reduction.levels.find? (·.1 = last.interval)
  return (level.2.map (·.2)).eraseDups

theorem factors_reduce {s : Shape} {G : Graph} {factors : Log Factor} {target : Target} {places : Places}
    {reduction : Reduction} {round : Round} {events : List Event} {wave : Nat}
    (found : s.factors G (G.wides (s.uniform G wave)) = factors)
    (reduces : s.roundReduces G factors target places reduction round events wave = true) :
    s.roundReduces G (s.factors G (G.wides (s.uniform G wave))) target places reduction round events wave = true :=
  found ▸ reduces

theorem every_wave {waves : Nat} {holds : Nat → Prop} {numbers : List Nat} (range : List.range waves = numbers)
    (each : ∀ wave ∈ numbers, holds wave) : ∀ wave < waves, holds wave := fun wave less =>
  each wave (range ▸ List.mem_range.mpr less)

theorem rounds_listed {rounds : List Round} {G : Graph} {places : Places} {waves bytes : Nat} {events : List Event}
    {storing : List Nat} (intervals : rounds.map (·.interval) = storing)
    (each : ∀ round ∈ rounds, round.ok G places waves events = true)
    (widths : (rounds.all fun round => (Round.widthAt rounds round.interval).beq round.width) = true)
    (spares : events.all (ldsEventSpares storing) = true)
    (loaded : (events.all fun event => isGlobal event || ldsEventOk G places waves bytes storing event) = true) :
    roundsOk rounds G places waves bytes events = true := by
  unfold roundsOk
  dsimp only
  rw [intervals, spares, loaded, List.all_eq_true.mpr fun round member =>
    Bool.and_eq_true_iff.mpr ⟨each round member, List.all_eq_true.mp widths round member⟩]
  rfl

end Shape

macro "check_rounds " name:ident waves:num rounds:num shape:term:max target:term:max words:term:max
    descriptor:term:max kernargs:term:max kernargBytes:num shared:num : command => do
  let part (suffix : String) : Ident := mkIdent (name.getId ++ .mkSimple suffix)
  let addresses := part "addresses"
  let run := mkIdent (name.getId ++ `addresses ++ `run)
  let table := part "table"
  let reduction := part "reduction"
  let found := part "sums"
  let storing := part "storing"
  let factors (wave : Nat) := part s!"factors{wave}"
  let last ← `(($run).1)
  let events ← `(($run).2)
  let G ← `(($run).1.regs.graph)
  let places ← `(NumberTable.places $table)
  let waveNumbers := List.range waves.getNat
  let roundNumbers := List.range rounds.getNat
  let round (index : Nat) := part s!"round{index}"
  let roundNames := roundNumbers.toArray.map round
  let mut commands := #[← `(check_addresses $addresses $waves $shape $target $words)]
  for index in roundNumbers do
    let number := Syntax.mkNumLit (toString index)
    commands := commands.push (← `(evaluate_def $(round index) := orFail "a round"
      (Shape.roundsOf $shape $last $events)[$number]?))
  let list ← `([$[$roundNames],*])
  commands := commands ++ #[
    ← `(evaluate_def $reduction := orFail "the reduction" (Shape.reductionOf $shape $last $events $list)),
    ← `(evaluate_def $found := orFail "the sums" (Shape.sumsOf $last $reduction)),
    ← `(evaluate_def $table := orFail "the table" (some (numberTable $G $waves $events))),
    ← `(evaluate_def $storing := orFail "the intervals" (some (List.map Round.interval $list))),
    ← `(theorem $(part "placed") : placesOk $G known depth $waves $places = true := by kernel_rfl),
    ← `(theorem $(part "timely") : timely $G (Shape.boundsOf $last) $events = true := by kernel_rfl),
    ← `(theorem $(part "spares") : List.all $events (ldsEventSpares $storing) = true := by kernel_rfl),
    ← `(theorem $(part "loaded") : (($events).all fun event => isGlobal event ||
      ldsEventOk $G $places $waves $shared $storing event) = true := by kernel_rfl)]
  for index in roundNumbers do
    commands := commands.push (← `(theorem $(part s!"stored{index}") :
      Round.ok $(round index) $G $places $waves $events = true := by kernel_rfl))
  let all (proofs : List Ident) := do
    let mut each ← `(List.forall_mem_nil _)
    for proof in proofs.reverse do
      each ← `(List.forall_mem_cons.mpr ⟨$proof, $each⟩)
    return each
  for wave in waveNumbers do
    let number := Syntax.mkNumLit (toString wave)
    let log ← `(Graph.wides $G (Shape.uniform $shape $G $number))
    commands := commands ++ #[
      ← `(evaluate_def $(factors wave) := orFail "the factors" (some (Shape.factors $shape $G $log))),
      ← `(theorem $(part s!"found{wave}") : Shape.factors $shape $G $log = $(factors wave) := by kernel_rfl),
      ← `(theorem $(part s!"deltas{wave}") : ($events).all (Shape.deltaOk $shape $G $log
        (4 * List.length (Reduction.rows $reduction ($last).interval)) (Reduction.rows $reduction ($last).interval)
          $places $number ($last).interval) = true := by kernel_rfl)]
    for index in roundNumbers do
      commands := commands ++ #[
        ← `(theorem $(part s!"sums{wave}_{index}") : Shape.roundReduces $shape $G $(factors wave) $target $places
          $reduction $(round index) $events $number = true := by kernel_rfl),
        ← `(theorem $(part s!"reduced{wave}_{index}") : Shape.roundReduces $shape $G (Shape.factors $shape $G $log)
          $target $places $reduction $(round index) $events $number = true :=
            Shape.factors_reduce $(part s!"found{wave}") $(part s!"sums{wave}_{index}"))]
    let each ← all (roundNumbers.map fun index => part s!"reduced{wave}_{index}")
    commands := commands.push (← `(theorem $(part s!"reduced{wave}") : ∀ round ∈ $list,
      Shape.roundReduces $shape $G (Shape.factors $shape $G $log) $target $places $reduction round $events
        $number = true := $each))
  let numbers := waveNumbers.toArray.map fun wave => Syntax.mkNumLit (toString wave)
  let log ← `(Graph.wides $G (Shape.uniform $shape $G wave))
  commands := commands ++ #[
    ← `(theorem $(part "numbers") : List.range (Shape.waves $shape) = [$[$numbers],*] := by kernel_rfl),
    ← `(theorem $(part "reduces") : ∀ wave < Shape.waves $shape, ∀ round ∈ $list, Shape.roundReduces $shape $G
      (Shape.factors $shape $G $log) $target $places $reduction round $events wave = true :=
        Shape.every_wave $(part "numbers") $(← all (waveNumbers.map fun wave => part s!"reduced{wave}"))),
    ← `(theorem $(part "deltas") : ∀ wave < Shape.waves $shape, ($events).all (Shape.deltaOk $shape $G $log
      (4 * List.length (Reduction.rows $reduction ($last).interval)) (Reduction.rows $reduction ($last).interval)
        $places wave ($last).interval) = true :=
      Shape.every_wave $(part "numbers") $(← all (waveNumbers.map fun wave => part s!"deltas{wave}"))),
    ← `(theorem $(part "intervals") : List.map Round.interval $list = $storing := by kernel_rfl),
    ← `(theorem $(part "widths") : (List.all $list fun round =>
      (Round.widthAt $list round.interval).beq round.width) = true := by kernel_rfl),
    ← `(theorem $(part "listed") : roundsOk $list $G $places $waves $shared $events = true :=
      Shape.rounds_listed $(part "intervals") $(← all (roundNumbers.map fun index => part s!"stored{index}"))
        $(part "widths") $(part "spares") $(part "loaded"))]
  commands := commands ++ #[
    ← `(theorem $(part "code") : Shape.codeOk $target $words = true := by kernel_rfl),
    ← `(theorem $(part "prologue") : prologueOk $target $words 64 (Shape.preloaded $shape) $kernargBytes = true := by
      kernel_rfl),
    ← `(theorem $(part "whole") : Reduction.whole $reduction ($last).interval $found = true := by kernel_rfl),
    ← `(theorem $(part "scalar") : ($events).all (Shape.scalarOk $shape $G $kernargBytes) = true := by kernel_rfl),
    ← `(theorem $name : Shape.RoundChecks $shape $target $words $descriptor $kernargs $kernargBytes $shared $last
      $events $places $list $reduction $found where
    abi := by kernel_rfl
    arguments := ⟨List.drop (List.length (Shape.kernargs $shape)) $kernargs, by kernel_rfl⟩
    code := $(part "code")
    prologue := $(part "prologue")
    preloads := by decide
    finished := by kernel_rfl
    timely := ⟨_, $(part "timely")⟩
    addresses := $addresses
    scalar := $(part "scalar")
    tree := Reduction.treeOf_reduces $(part "whole") (by decide +kernel) (by decide)
    numbers := $(part "placed")
    listed := $(part "listed")
    joins := by kernel_rfl
    levels := by kernel_rfl
    whole := $(part "whole")
    reduces := $(part "reduces")
    deltas := $(part "deltas"))]
  return ⟨mkNullNode (← commands.mapM fun command => `(command| set_option maxRecDepth 100000 in $command))⟩

end AMDGPU.AITER.BwdPreprocess.Addresses
