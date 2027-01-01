import AMDGPU.AITER.BwdPreprocessCoverCheck
import AMDGPU.AITER.BwdPreprocessServe
import AMDGPU.Symbolic.MetaTheory.CheckedTables

/-!
`check_program name waves shape target words descriptor kernargs kernargBytes shared` proves
`name : shape.Checks target words descriptor kernargs kernargBytes shared ..`, from which
`Shape.Checks.serves` derives `Shared.Serves`. The order of the reduction and the rows of the words of LDS
are found by compiled code. The kernel checks them with everything else. Tables that several checks read
are literals with an equation of their own, so no evaluation computes a table again.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Lean Symbolic Symbolic.Checked

deriving instance ToExpr for DotTree
deriving instance ToExpr for Factor
deriving instance ToExpr for Site

namespace Shape

/-- The reduction of the first word that wave 0 stores to LDS. -/
def treeOf (s : Shape) (last : SymPoint) (events : List Event) : Option DotTree := do
  let G := last.regs.graph
  let (_, words) ← (ldsStores 0 events).head?
  let (_, word) ← words.head?
  let (tree, _) ← findTree G (s.factors G (G.wides (s.uniform G 0))) word 0 s.headDim
  return tree

/-- The row that each word of LDS holds, or `preBlock` for a word without a row. -/
def rowsOf (s : Shape) (last : SymPoint) (events : List Event) (bytes : Nat) : List Nat := Id.run do
  let G := last.regs.graph
  let places := Checked.places G s.waves events
  let mut rows := Array.replicate (bytes / 4) s.preBlock
  for wave in List.range s.waves do
    let factors := s.factors G (G.wides (s.uniform G wave))
    for (address, words) in ldsStores 0 events do
      for lane in List.finRange 64 do
        for (delta, word) in words do
          if let some start := places.at_ address wave lane then
            if let some row := findRow G factors word lane then
              rows := rows.set! ((start + delta) / 4) row
  return rows.toList

end Shape

/-- The interval at which `checkWords` shares terms. It has no influence on what is proved. -/
abbrev sharing : Nat := 16

theorem Shape.waveReduces_of_tables {s : Shape} {last : SymPoint} {target : Target} {bytes : Nat} {tree : DotTree}
    {rows : List Nat} {events : List Event} {wave : Nat} {table : NumberTable} {factors : Log Factor}
    (numbered : numberTable last.regs.graph s.waves events = table)
    (found : s.factors last.regs.graph (last.regs.graph.wides (s.uniform last.regs.graph wave)) = factors)
    (trees : s.treesOk last.regs.graph factors target tree rows table.places (ldsStores 0 events) wave = true)
    (deltas : events.all (s.deltaOk last.regs.graph (last.regs.graph.wides (s.uniform last.regs.graph wave))
      bytes rows table.places wave 1) = true) :
    s.waveReduces last.regs.graph target bytes tree rows events wave = true := by
  unfold waveReduces
  dsimp only
  rw [places_of_table numbered, found, trees, deltas]
  rfl

theorem Shape.all_waves {waves : Nat} {holds : Nat → Bool} {numbers : List Nat}
    (range : List.range waves = numbers) (each : ∀ wave ∈ numbers, holds wave = true) :
    ∀ wave < waves, holds wave = true := fun wave less =>
  each wave (range ▸ List.mem_range.mpr less)

macro "check_program " name:ident waves:num shape:term:max target:term:max words:term:max
    descriptor:term:max kernargs:term:max kernargBytes:num shared:num : command => do
  let part (suffix : String) : Ident := mkIdent (name.getId ++ .mkSimple suffix)
  let addresses := part "addresses"
  let run := mkIdent (name.getId ++ `addresses ++ `run)
  let traced := mkIdent (name.getId ++ `addresses ++ `traced)
  let tree := part "tree"
  let rows := part "rows"
  let table := part "table"
  let located := part "located"
  let writers := part "writers"
  let factors (wave : Nat) := part s!"factors{wave}"
  let reduced (wave : Nat) := part s!"reduced{wave}"
  let last ← `(($run).1)
  let events ← `(($run).2)
  let G ← `(($run).1.regs.graph)
  let waveNumbers := List.range waves.getNat
  let mut commands := #[
    ← `(check_addresses $addresses $waves $shape $target $words),
    ← `(evaluate_def $tree := orFail "the reduction" (Shape.treeOf $shape $last $events)),
    ← `(evaluate_def $rows := orFail "the rows" (some (Shape.rowsOf $shape $last $events $shared))),
    ← `(evaluate_def $table := orFail "the table" (some (numberTable $G $waves $events))),
    ← `(theorem $(part "numbered") : numberTable $G $waves $events = $table := by kernel_rfl),
    ← `(evaluate_def $located := orFail "the sites" (some
      (addressed (NumberTable.places $table) (sites $waves sharing (ldsStores 0 $events))))),
    ← `(evaluate_def $writers := orFail "the writers" (some
      ((List.range ($shared / 4)).map (writer $located)))),
    ← `(theorem $(part "plain") : plainOk $last $events = true := by kernel_rfl),
    ← `(theorem $(part "sited") : addressed (NumberTable.places $table)
      (sites $waves sharing (ldsStores 0 $events)) = $located := by kernel_rfl),
    ← `(theorem $(part "named") : (List.range ($shared / 4)).map (writer $located) = $writers := by kernel_rfl),
    ← `(theorem $(part "placed") :
      placesOk $G known depth $waves (NumberTable.places $table) = true := by kernel_rfl),
    ← `(theorem $(part "stored") : storesOk $G (NumberTable.places $table) $waves $shared $events
      (writerIn $writers) (canon sharing) 0 = true := by kernel_rfl),
    ← `(theorem $(part "written") : writersOk (NumberTable.places $table) $waves ($shared / 4)
      (ldsStores 0 $events) (writerIn $writers) = true := by kernel_rfl),
    ← `(theorem $(part "loaded") : (($events).all fun event => isGlobal event ||
      ldsEventOk $G (NumberTable.places $table) $waves $shared [0] event) = true := by kernel_rfl)]
  for wave in waveNumbers do
    let number := Syntax.mkNumLit (toString wave)
    let log ← `(Graph.wides $G (Shape.uniform $shape $G $number))
    commands := commands ++ #[
      ← `(evaluate_def $(factors wave) := orFail "the factors" (some (Shape.factors $shape $G $log))),
      ← `(theorem $(part s!"found{wave}") : Shape.factors $shape $G $log = $(factors wave) := by kernel_rfl),
      ← `(theorem $(part s!"trees{wave}") : Shape.treesOk $shape $G $(factors wave) $target $tree $rows
        (NumberTable.places $table) (ldsStores 0 $events) $number = true := by kernel_rfl),
      ← `(theorem $(part s!"deltas{wave}") : ($events).all (Shape.deltaOk $shape $G $log $shared $rows
        (NumberTable.places $table) $number 1) = true := by kernel_rfl),
      ← `(theorem $(reduced wave) :
        Shape.waveReduces $shape $G $target $shared $tree $rows $events $number = true :=
          Shape.waveReduces_of_tables $(part "numbered") $(part s!"found{wave}") $(part s!"trees{wave}")
            $(part s!"deltas{wave}"))]
  let numbers := waveNumbers.toArray.map fun wave => Syntax.mkNumLit (toString wave)
  let mut each ← `(List.forall_mem_nil _)
  for wave in waveNumbers.reverse do
    each ← `(List.forall_mem_cons.mpr ⟨$(reduced wave), $each⟩)
  commands := commands ++ #[
    ← `(theorem $(part "code") : Shape.codeOk $target $words = true := by kernel_rfl),
    ← `(theorem $(part "prologue") : prologueOk $target .standard $words 64 (Shape.preloaded $shape) $kernargBytes = true := by
      kernel_rfl),
    ← `(theorem $(part "scalar") : ($events).all (Shape.scalarOk $shape $G $kernargBytes) = true := by kernel_rfl),
    ← `(theorem $name : Shape.Checks $shape $target $words $descriptor $kernargs
      $kernargBytes $shared sharing $last $events $tree $rows where
    abi := by kernel_rfl
    arguments := ⟨List.drop (List.length (Shape.kernargs $shape)) $kernargs, by kernel_rfl⟩
    code := $(part "code")
    prologue := $(part "prologue")
    preloads := by decide
    lds := checkWords_of_tables $traced $(part "plain") $(part "numbered") $(part "sited") $(part "named")
      $(part "placed") $(part "stored") $(part "written") $(part "loaded")
    addresses := $addresses
    scalar := $(part "scalar")
    reduces := Shape.all_waves (numbers := [$[$numbers],*]) (by kernel_rfl) $each
    tree := ⟨by decide +kernel, by decide +kernel⟩)]
  return ⟨mkNullNode (← commands.mapM fun command => `(command| set_option maxRecDepth 100000 in $command))⟩

end AMDGPU.AITER.BwdPreprocess.Addresses
