import AMDGPU.Reconstruct.PipelineWheelSpec

/-! Expected statements for pipelines whose waves have different numbers of turns.

A group of an `AffSpec` has a loop with `tQ * q + tC` turns, and each group has its own `tQ` and `tC`. So has each wave here, and it may have no loop.
One check decides the plan and the program for all `q` from 1 on. -/

namespace AMDGPU.Pipeline

/-- The lists of a wave with `rate * q + extra` turns, or none if that is negative. The phases in `body` are those of the first turn, and those in `post`
are for `q = 0`, where they may be negative. -/
structure Gear where
  pre : Rows
  body : Rows
  post : List (Act × Int)
  /-- How many phases of a counter one turn of this wave goes on. -/
  pace : List Nat
  rate : Nat
  extra : Int

def turnsOf (rate : Nat) (extra : Int) (q : Nat) : Nat := (rate * q + extra : Int).toNat

/-- The turns from `first` on, `size` in number. -/
def Gear.run (g : Gear) (first size : Nat) : Rows :=
  (List.range' first size).flatMap fun j => g.body.map fun r => (r.1, r.2 + g.pace.getD r.1.counter 0 * j)

structure Train where
  waves : List Gear
  /-- How many phases of a counter end when `q` goes on by one. -/
  step : List Nat
  need : List Nat
  /-- How many phases end, for `q = 0`. -/
  phases : List Int

namespace Train

variable (T : Train)

def ends (q : Nat) (post : List (Act × Int)) : Rows := post.map fun r => (r.1, (r.2 + T.step.getD r.1.counter 0 * q : Int).toNat)

/-- The lists for one `q`. -/
def listing (q : Nat) : Listing where
  waves := T.waves.map fun g => g.pre ++ g.run 0 (turnsOf g.rate g.extra q) ++ T.ends q g.post
  need := T.need
  phases := (List.range (max T.phases.length T.step.length)).map fun o => (T.phases.getD o 0 + T.step.getD o 0 * q : Int).toNat

/-- From `base` on, each wave does `rate` turns more when `q` goes on by one. -/
def period (base : Nat) : Period where
  waves := T.waves.map fun g =>
    ⟨g.pre ++ g.run 0 (turnsOf g.rate g.extra base), g.run (turnsOf g.rate g.extra base) g.rate, T.ends base g.post⟩
  step := T.step
  need := T.need
  phases := (T.listing base).phases

/-- At `base` nothing is negative, and the turns of all waves go on by the same phases. -/
def even (base : Nat) : Bool :=
  T.waves.all (fun g => (0 : Int) ≤ g.rate * base + g.extra &&
    (g.rate == 0 || g.body.all fun r => g.pace.getD r.1.counter 0 * g.rate == T.step.getD r.1.counter 0) &&
    g.post.all fun r => (0 : Int) ≤ r.2 + T.step.getD r.1.counter 0 * base) &&
  (List.range (max T.phases.length T.step.length)).all fun o => (0 : Int) ≤ T.phases.getD o 0 + T.step.getD o 0 * base

/-- The values of `q` below `base` are checked one by one, and the others together. -/
def check (base width : Nat) : Bool :=
  T.even base && (List.range' 1 (base - 1)).all (fun q => (T.listing q).check) && (T.period base).check width

end Train

/-- One check is enough for all `q`. -/
def TrainExpected : Prop :=
  ∀ (T : Train) (base width : Nat), T.check base width = true → ∀ q, 1 ≤ q → (T.listing q).model.Scheduled (T.listing q).plan

/-- So the waves do not get stuck, and every fair execution finishes. -/
def TrainFinishesExpected : Prop :=
  ∀ (T : Train) (base width : Nat), T.check base width = true → ∀ q, 1 ≤ q → let M := (T.listing q).model
    (∀ s, M.Reachable s → ¬M.Finished s → ∃ i, M.Enabled i s) ∧
    ∀ run, M.Run run → M.Fair run → ∃ n, ∀ k, n ≤ k → M.Finished (run k)

/-- Phases of 512 and 256 bytes in turn, with copies of 256. Wave 0 copies twice for the first and once for the second, where it arrives `again` times
so that all phases take two arrivals. Wave 1 takes what it has copied. -/
def unevenTrain (again : Nat) : Train where
  waves :=
    let gear (body : Rows) : Gear := ⟨[], body, [], [2, 2], 1, 0⟩
    [gear ([(.arrive 0 1, 0), (.arrive 0 1, 0), (.parity 1 0, 0)] ++ List.replicate again (.arrive 0 1, 1) ++ [(.parity 1 1, 1)]),
      gear [(.parity 0 0, 0), (.arrive 1 1, 0), (.parity 0 1, 1), (.arrive 1 1, 1)]]
  step := [2, 2]
  need := [2, 1]
  phases := [0, 0]

/-- So the number of copies may change from phase to phase, for all numbers of turns. With as many arrivals as copies the second phase does not end. -/
def TrainCasesExpected : Prop :=
  (unevenTrain 2).check 1 2 = true ∧ (unevenTrain 1).check 1 2 = false ∧ (unevenTrain 3).check 1 2 = false

/-! ### Programs -/

/-- A launch of `groups` workgroups with `waves` waves each. Wave `i` has `rate i * q + extra i` turns, which is the value of `s[source i]`, and
counts them in `s[index i]`. -/
structure Geared (groups waves : Nat) where
  program : Program
  /-- As in `Setup`. -/
  counter : List (Option (Fin groups) × Nat × Nat)
  pre : Fin groups × Fin waves → Plain
  /-- `none` for a wave without this loop. -/
  body : Fin groups × Fin waves → Option Plain
  post : Fin groups × Fin waves → Plain
  index : Fin groups × Fin waves → Nat
  source : Fin groups × Fin waves → Nat
  rate : Fin groups × Fin waves → Nat
  extra : Fin groups × Fin waves → Int
  pc : Fin groups × Fin waves → Nat
  /-- The registers with the numbers of turns of other loops. -/
  facts : Fin groups × Fin waves → List (Nat × Word)
  /-- The phases of the actions, as in `Gear`. -/
  preNum : Fin groups × Fin waves → List Nat
  bodyNum : Fin groups × Fin waves → List Nat
  postNum : Fin groups × Fin waves → List Int
  pace : Fin groups × Fin waves → List Nat
  step : List Nat
  phases : List Int

namespace Geared

variable {groups waves : Nat} (W : Geared groups waves)

def turns (i : Fin groups × Fin waves) (q : Nat) : Nat := turnsOf (W.rate i) (W.extra i) q

def gear (i : Fin groups × Fin waves) : Gear where
  pre := (W.pre i).rows (W.preNum i)
  body := ((W.body i).map fun p => p.rows (W.bodyNum i)).getD []
  post := (W.post i).acts.zipIdx.map fun entry => (entry.1, (W.postNum i).getD entry.2 0)
  pace := W.pace i
  rate := W.rate i
  extra := W.extra i

def train : Train where
  waves := (List.finRange (groups * waves)).map fun i => W.gear (finProdFinEquiv.symm i)
  step := W.step
  need := W.counter.map (·.2.2)
  phases := W.phases

/-- The launch for one `q`. The program is the same for all. -/
def launch (q : Nat) : Setup groups waves where
  program := W.program
  counter := W.counter
  wave i := match W.body i with
    | none => .seq (W.pre i) (W.post i)
    | some body => .seq (W.pre i) (.seq (.loop (W.index i) (W.source i) (W.turns i q) body) (W.post i))
  pc := W.pc
  facts i := match W.body i with
    | none => W.facts i
    | some _ => (W.source i, BitVec.ofNat 32 (W.turns i q)) :: W.facts i
  num i := ((W.train.listing q).waves.getD (finProdFinEquiv i) []).map Prod.snd
  phases := (W.train.listing q).phases

/-- The same copies and actions, where a turn stands for one more of `q`. Its program is not used. -/
def wheel (base : Nat) : Wheel groups waves where
  program := W.program
  counter := W.counter
  pre i := match W.body i with
    | none => W.pre i
    | some body => .seq (W.pre i) (.loop 0 0 (W.turns i base) body)
  body i := match W.body i with
    | none => .copies []
    | some body => .loop 0 0 (W.rate i) body
  post := W.post
  index := 0
  source := 0
  pc := W.pc
  facts := W.facts
  preNum i := ((W.gear i).pre ++ (W.gear i).run 0 (W.turns i base)).map Prod.snd
  bodyNum i := ((W.gear i).run (W.turns i base) (W.rate i)).map Prod.snd
  postNum i := (W.train.ends base (W.gear i).post).map Prod.snd
  step := W.step
  phases := (W.train.listing base).phases

def waveCheck (i : Fin groups × Fin waves) : Bool :=
  let S := W.launch 0
  ((W.facts i).all (fun fact => 2 < fact.1 && fact.1 < execReg) && agreeCheck (W.facts i)) && (W.pre i).parts.2.isEmpty &&
  S.goodCheck i.1 (W.facts i) [] (W.pre i) && S.goodCheck i.1 (W.facts i) [] (W.post i) &&
  (match W.body i with
    | none => true
    | some body => ((2 < W.source i && W.source i < execReg) && !((W.facts i).map Prod.fst).contains (W.source i)) && (2 < W.index i && W.index i < execReg) && W.index i != W.source i &&
        !((W.facts i).map Prod.fst).contains (W.index i) && S.goodCheck i.1 (W.facts i) [W.index i] body &&
        ((W.pre i).spares (W.source i) && body.spares (W.source i) && (W.post i).spares (W.source i)) && body.parts.2.isEmpty) &&
  laysCheck S.program (S.pc i) (((S.wave i).routine.nest S.counters).code ++ [(.endpgm, 1)])

def check (base width : Nat) : Bool :=
  (W.launch 0).countersCheck && ((List.finRange groups).flatMap fun g => (List.finRange waves).map fun i => (g, i)).all W.waveCheck &&
  W.train.check base width && (List.range' 1 (base - 1)).all (fun q => (W.launch q).apartCheck (W.launch q).listing.sets) &&
  (W.wheel base).period.apartCheck (W.wheel base).duty width

end Geared

/-- One check gives the conditions for every `q` whose numbers of turns fit into the registers. -/
def GearedExpected : Prop :=
  ∀ (groups waves : Nat) (W : Geared groups waves) (base width : Nat), W.check base width = true →
    ∀ q, 1 ≤ q → (∀ i, W.turns i q < 2 ^ 32) → (W.launch q).Right

/-- So one program is never stuck before its end, ends in every fair execution and has no race, for each such `q`. -/
def GearedEndsExpected : Prop :=
  ∀ (groups waves : Nat) (W : Geared groups waves) (base width : Nat), W.check base width = true →
    ∀ q, 1 ≤ q → (∀ i, W.turns i q < 2 ^ 32) → ∀ start, (W.launch q).Begins start → (W.launch q).Ends start

/-- For each such `q` there is a launch that meets the facts, and a fair execution from it. -/
def GearedBeginsExpected : Prop :=
  ∀ (groups waves : Nat) (W : Geared groups waves) (base width : Nat), W.check base width = true →
    ∀ q, 1 ≤ q → (∀ i, W.turns i q < 2 ^ 32) → (W.launch q).Starts

/-- All of it from one check: for each such `q` there is a launch with a fair execution, and from every launch the program ends in every fair
execution, with no more actions than its lists have. -/
def GearedRunsExpected : Prop :=
  ∀ (groups waves : Nat) (W : Geared groups waves) (base width : Nat), W.check base width = true →
    ∀ q, 1 ≤ q → (∀ i, W.turns i q < 2 ^ 32) → (W.launch q).Starts ∧ (∀ start, (W.launch q).Begins start → (W.launch q).Ends start) ∧
      let M := (W.launch q).listing.model
      M.Scheduled (W.launch q).listing.plan ∧ (∀ s, M.Reachable s → ¬M.Finished s → ∃ i, M.Enabled i s) ∧
      ∀ (run : Nat → State _) (n : Nat), run 0 = .start _ → (∀ k < n, ∃ i, M.StepBy i (run k) (run (k + 1))) → n ≤ ∑ i, (M.prog i).length

/-! ### Examples -/

/-- The program for two waves whose code begins at 0 and at 4096. -/
def Geared.coded (W : Geared 1 2) : Geared 1 2 :=
  { W with
    pc := fun i => 4096 * i.2
    program := (Setup.coded (W.launch 0)).program }

/-- A ring with one slot that passes `4 * q` items. Wave 0 fills two before its loop and two in each of `2 * q - 1` turns. Wave 1 takes
four in each of `q` turns. -/
def sampleGeared : Geared 1 2 :=
  let fill : Plain := .copies [⟨.global, 4096, .lds, 0⟩]
  let drain : Plain := .copies [⟨.lds, 0, .global, 8192⟩]
  let give (p : Nat) : Plain := .seq (.act (.parity 1 p)) (.seq fill (.act (.arrive 0 1)))
  let take (p : Nat) : Plain := .seq (.act (.parity 0 p)) (.seq drain (.act (.arrive 1 1)))
  Geared.coded {
    program := fun _ => none
    counter := [(some 0, 1024, 1), (some 0, 1028, 1)]
    pre := fun i => if i.2 = 0 then .seq (.seq fill (.act (.arrive 0 1))) (give 0) else .copies []
    body := fun i => some (if i.2 = 0 then .seq (give 1) (give 0) else .seq (.seq (take 0) (take 1)) (.seq (take 0) (take 1)))
    post := fun i => if i.2 = 0 then .copies [] else .copies [⟨.global, 8192, .global, 16384⟩]
    index := fun i => if i.2 = 0 then 3 else 5
    source := fun i => if i.2 = 0 then 4 else 6
    rate := fun i => if i.2 = 0 then 2 else 1
    extra := fun i => if i.2 = 0 then -1 else 0
    pc := fun _ => 0
    facts := fun _ => []
    preNum := fun i => if i.2 = 0 then [0, 0, 1] else []
    bodyNum := fun i => if i.2 = 0 then [1, 2, 2, 3] else [0, 0, 1, 1, 2, 2, 3, 3]
    postNum := fun _ => []
    pace := fun i => if i.2 = 0 then [2, 2] else [4, 4]
    step := [4, 4]
    phases := [0, 0] }

/-- Both waves meet at a third counter at the end, or wave 1 has a list of its own in place of the loop. -/
def acceptedGeared : List (Geared 1 2) :=
  let W := sampleGeared
  [W,
    -- a value that is given twice
    { W with facts := fun _ => [(7, 1), (7, 1)] },
    Geared.coded { W with
      counter := W.counter ++ [(some 0, 1032, 2)]
      post := fun i => .seq (W.post i) (.seq (.act (.arrive 2 1)) (.act (.round 2)))
      postNum := fun _ => [0, 0], step := [4, 4, 0], phases := [0, 0, 1] },
    Geared.coded { W with
      body := fun i => if i.2 = 0 then some (.copies []) else none
      pre := fun _ => .copies []
      step := [0, 0], phases := [0, 0], preNum := fun _ => [], bodyNum := fun _ => [] }]

def refusedGeared : List (Geared 1 2) :=
  let W := sampleGeared
  [ -- wave 0 does a turn more, or a turn less than it should
    { W with extra := fun _ => 0 }, { W with extra := fun i => if i.2 = 0 then -2 else 0 },
    -- the waves do the same number of turns
    { W with rate := fun _ => 1 }, { W with rate := fun _ => 2 },
    -- the phases go on by another number
    { W with pace := fun _ => [4, 4] }, { W with step := [2, 2] },
    -- wave 1 has no loop
    Geared.coded { W with body := fun i => if i.2 = 0 then W.body i else none },
    -- both waves count in the register of the synchronization, or in the one with their number of turns
    Geared.coded { W with index := fun _ => 2 }, Geared.coded { W with index := W.source },
    -- an instruction less
    { W with program := fun at_ => if at_ = 4096 then none else W.program at_ },
    -- wave 0 reads at the end what wave 1 writes, with nothing in between
    Geared.coded { W with post := fun i => if i.2 = 0 then .copies [⟨.global, 16384, .global, 32768⟩] else W.post i },
    -- a register has two values, or the one with the number of turns has another value
    { W with facts := fun _ => [(7, 0), (7, 1)] }, { W with facts := fun i => [(W.source i, 5)] }]

/-- The check accepts waves with different numbers of turns, and refuses each change that breaks one condition. For `q = 0` the number of turns of wave 0
would be negative, so the check from there on refuses. -/
def GearedCasesExpected : Prop :=
  acceptedGeared.map (·.check 1 2) = List.replicate 4 true ∧ refusedGeared.map (·.check 1 2) = List.replicate 13 false ∧
    sampleGeared.check 0 2 = false ∧
    (sampleGeared.turns (0, 0) 3, sampleGeared.turns (0, 1) 3) = (5, 3)

/-- The example runs for every `q` up to the last whose numbers of turns fit into the registers. For the next one the register has a smaller number, and
the condition on the numbers of turns refuses it. -/
def SampleRunsExpected : Prop :=
  (∀ q, 1 ≤ q → q ≤ 2 ^ 31 → (sampleGeared.launch q).Starts ∧ ∀ start, (sampleGeared.launch q).Begins start → (sampleGeared.launch q).Ends start) ∧
    ¬(∀ i, sampleGeared.turns i (2 ^ 31 + 1) < 2 ^ 32) ∧ (sampleGeared.launch (2 ^ 31 + 1)).facts (0, 0) = [(4, 1)]

end AMDGPU.Pipeline
