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

/-- What the parts of a check refer to, by the name of the check. -/
structure RoundTerms where
  run : Ident
  reduction : Ident
  sums : Ident
  table : Ident
  storing : Ident
  rounds : Array Ident

def partOf (name : Ident) (suffix : String) : Ident := mkIdent (name.getId ++ .mkSimple suffix)

def roundTerms (name : Ident) (rounds : Nat) : RoundTerms where
  run := mkIdent (name.getId ++ `addresses ++ `run)
  reduction := partOf name "reduction"
  sums := partOf name "sums"
  table := partOf name "table"
  storing := partOf name "storing"
  rounds := (List.range rounds).toArray.map fun index => partOf name s!"round{index}"

/-- A proof for each element of a list. -/
def eachOf (proofs : List Ident) : MacroM Lean.Term := do
  let mut each ← `(List.forall_mem_nil _)
  for proof in proofs.reverse do
    each ← `(List.forall_mem_cons.mpr ⟨$proof, $each⟩)
  return each

def deeply (commands : Array (TSyntax `command)) : MacroM (TSyntax `command) := do
  return ⟨mkNullNode (← commands.mapM fun command => `(command| set_option maxRecDepth 100000 in $command))⟩

/-- The run, the addresses, and everything about LDS. The first of the three parts of `check_rounds`. They may be
in modules of their own, so that each needs less memory. -/
macro "check_rounds_start " name:ident waves:num rounds:num shape:term:max target:term:max words:term:max
    shared:num : command => do
  let part := partOf name
  let terms := roundTerms name rounds.getNat
  let (run, table, storing) := (terms.run, terms.table, terms.storing)
  let events ← `(($run).2)
  let G ← `(($run).1.regs.graph)
  let places ← `(NumberTable.places $table)
  let list ← `([$[$(terms.rounds)],*])
  let mut commands := #[← `(check_addresses $(part "addresses") $waves $shape $target $words)]
  for (round, index) in terms.rounds.zipIdx do
    let number := Syntax.mkNumLit (toString index)
    commands := commands.push (← `(evaluate_def $round := orFail "a round"
      (Shape.roundsOf $shape ($run).1 $events)[$number]?))
  commands := commands ++ #[
    ← `(evaluate_def $(terms.reduction) := orFail "the reduction"
      (Shape.reductionOf $shape ($run).1 $events $list)),
    ← `(evaluate_def $(terms.sums) := orFail "the sums" (Shape.sumsOf ($run).1 $(terms.reduction))),
    ← `(evaluate_def $table := orFail "the table" (some (numberTable $G $waves $events))),
    ← `(evaluate_def $storing := orFail "the intervals" (some (List.map Round.interval $list))),
    ← `(theorem $(part "placed") : placesOk $G known depth $waves $places = true := by kernel_rfl),
    ← `(theorem $(part "timely") : timely $G (Shape.boundsOf ($run).1) $events = true := by kernel_rfl),
    ← `(theorem $(part "spares") : List.all $events (ldsEventSpares $storing) = true := by kernel_rfl),
    ← `(theorem $(part "loaded") : (($events).all fun event => isGlobal event ||
      ldsEventOk $G $places $waves $shared $storing event) = true := by kernel_rfl)]
  for (round, index) in terms.rounds.zipIdx do
    commands := commands.push (← `(theorem $(part s!"stored{index}") :
      Round.ok $round $G $places $waves $events = true := by kernel_rfl))
  deeply commands

/-- The sums that one wave stores and loads. -/
macro "check_rounds_wave " name:ident wave:num rounds:num shape:term:max target:term:max : command => do
  let part := partOf name
  let terms := roundTerms name rounds.getNat
  let (run, reduction) := (terms.run, terms.reduction)
  let last ← `(($run).1)
  let events ← `(($run).2)
  let G ← `(($run).1.regs.graph)
  let places ← `(NumberTable.places $(terms.table))
  let log ← `(Graph.wides $G (Shape.uniform $shape $G $wave))
  let index := wave.getNat
  let factors := part s!"factors{index}"
  let mut commands := #[
    ← `(evaluate_def $factors := orFail "the factors" (some (Shape.factors $shape $G $log))),
    ← `(theorem $(part s!"found{index}") : Shape.factors $shape $G $log = $factors := by kernel_rfl),
    ← `(theorem $(part s!"deltas{index}") : ($events).all (Shape.deltaOk $shape $G $log
      (4 * List.length (Reduction.rows $reduction ($last).interval)) (Reduction.rows $reduction ($last).interval)
        $places $wave ($last).interval) = true := by kernel_rfl)]
  for (round, number) in terms.rounds.zipIdx do
    commands := commands ++ #[
      ← `(theorem $(part s!"sums{index}_{number}") : Shape.roundReduces $shape $G $factors $target $places
        $reduction $round $events $wave = true := by kernel_rfl),
      ← `(theorem $(part s!"reduced{index}_{number}") : Shape.roundReduces $shape $G (Shape.factors $shape $G $log)
        $target $places $reduction $round $events $wave = true :=
          Shape.factors_reduce $(part s!"found{index}") $(part s!"sums{index}_{number}"))]
  let each ← eachOf ((List.range terms.rounds.size).map fun number => part s!"reduced{index}_{number}")
  commands := commands.push (← `(theorem $(part s!"reduced{index}") : ∀ round ∈ [$[$(terms.rounds)],*],
    Shape.roundReduces $shape $G (Shape.factors $shape $G $log) $target $places $reduction round $events
      $wave = true := $each))
  deeply commands

/-- All parts together. -/
macro "check_rounds_join " name:ident waves:num rounds:num shape:term:max target:term:max words:term:max
    descriptor:term:max kernargs:term:max kernargBytes:num shared:num : command => do
  let part := partOf name
  let terms := roundTerms name rounds.getNat
  let (run, reduction, found, storing) := (terms.run, terms.reduction, terms.sums, terms.storing)
  let last ← `(($run).1)
  let events ← `(($run).2)
  let G ← `(($run).1.regs.graph)
  let places ← `(NumberTable.places $(terms.table))
  let list ← `([$[$(terms.rounds)],*])
  let waveNumbers := List.range waves.getNat
  let numbers := waveNumbers.toArray.map fun wave => Syntax.mkNumLit (toString wave)
  let log ← `(Graph.wides $G (Shape.uniform $shape $G wave))
  deeply #[
    ← `(theorem $(part "numbers") : List.range (Shape.waves $shape) = [$[$numbers],*] := by kernel_rfl),
    ← `(theorem $(part "reduces") : ∀ wave < Shape.waves $shape, ∀ round ∈ $list, Shape.roundReduces $shape $G
      (Shape.factors $shape $G $log) $target $places $reduction round $events wave = true :=
        Shape.every_wave $(part "numbers") $(← eachOf (waveNumbers.map fun wave => part s!"reduced{wave}"))),
    ← `(theorem $(part "deltas") : ∀ wave < Shape.waves $shape, ($events).all (Shape.deltaOk $shape $G $log
      (4 * List.length (Reduction.rows $reduction ($last).interval)) (Reduction.rows $reduction ($last).interval)
        $places wave ($last).interval) = true :=
      Shape.every_wave $(part "numbers") $(← eachOf (waveNumbers.map fun wave => part s!"deltas{wave}"))),
    ← `(theorem $(part "intervals") : List.map Round.interval $list = $storing := by kernel_rfl),
    ← `(theorem $(part "widths") : (List.all $list fun round =>
      (Round.widthAt $list round.interval).beq round.width) = true := by kernel_rfl),
    ← `(theorem $(part "listed") : roundsOk $list $G $places $waves $shared $events = true :=
      Shape.rounds_listed $(part "intervals")
        $(← eachOf ((List.range terms.rounds.size).map fun index => part s!"stored{index}"))
        $(part "widths") $(part "spares") $(part "loaded")),
    ← `(theorem $(part "code") : Shape.codeOk $target $words = true := by kernel_rfl),
    ← `(theorem $(part "prologue") : prologueOk $target .standard $words 64 (Shape.preloaded $shape) $kernargBytes = true := by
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
    addresses := $(part "addresses")
    scalar := $(part "scalar")
    tree := Reduction.treeOf_reduces $(part "whole") (by decide +kernel) (by decide)
    numbers := $(part "placed")
    listed := $(part "listed")
    joins := by kernel_rfl
    levels := by kernel_rfl
    whole := $(part "whole")
    reduces := $(part "reduces")
    deltas := $(part "deltas"))]

/-- The three parts in one module. -/
macro "check_rounds " name:ident waves:num rounds:num shape:term:max target:term:max words:term:max
    descriptor:term:max kernargs:term:max kernargBytes:num shared:num : command => do
  let mut commands := #[← `(check_rounds_start $name $waves $rounds $shape $target $words $shared)]
  for wave in List.range waves.getNat do
    commands := commands.push (← `(check_rounds_wave $name $(Syntax.mkNumLit (toString wave)) $rounds $shape $target))
  commands := commands.push (← `(check_rounds_join $name $waves $rounds $shape $target $words $descriptor $kernargs
    $kernargBytes $shared))
  return ⟨mkNullNode commands⟩

end AMDGPU.AITER.BwdPreprocess.Addresses
