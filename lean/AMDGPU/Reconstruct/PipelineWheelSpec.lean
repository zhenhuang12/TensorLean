import AMDGPU.Reconstruct.PipelinePeriodSpec
import AMDGPU.Reconstruct.PipelineProgramSpec

/-! Expected statements for the decision whether one program with a loop is a pipeline that ends without races, for every number of turns.

`PipelineProgramSpec` decides it for the numbers of turns of one launch. Here a register has the number, and one check is for all its values. It is the
counterpart of `checkDlfMatchesAffSpec` together with `AffSpec.checkAll`. -/

namespace AMDGPU.Pipeline

open Unroll

namespace Period

variable (P : Period)

/-- Before the loop, in it, or after it. -/
def kind (turns s : Nat) : Nat := if s = 0 then 0 else if s ≤ turns then 1 else 2

/-- The place of an action in a part: its piece, its wave and number there, and its number in the piece. -/
structure Stop where
  piece : Nat
  at_ : Nat × Nat
  kind : Nat
  idx : Nat

def stops (turns first size : Nat) : List Stop :=
  P.waves.zipIdx.flatMap fun wave => (List.range size).flatMap fun j =>
    let start := ((List.range' first j).flatMap (P.chunk wave.1 turns)).length
    (List.range (P.chunk wave.1 turns (first + j)).length).map fun idx => ⟨first + j, (wave.2, start + idx), kind turns (first + j), idx⟩

/-- The bytes that the waves use. Waves go by their numbers. -/
structure Duty where
  /-- With an action, by its kind and its number in the piece, and with the work before it. -/
  work : Nat → Nat → Nat → List Setup.Range
  /-- After the last action. -/
  rest : Nat → List Setup.Range
  /-- The waves share LDS. -/
  near : Nat → Nat → Bool

variable (D : Duty)

def clash (same : Bool) (a b : List Setup.Range) : Bool := a.any fun x => b.any fun y => x.meets same y

/-- `a` comes before the action in front of `b`, so the work of `a` is over when that of `b` begins. -/
def precedes (before : Nat × Nat → Nat × Nat → Bool) (a b : Nat × Nat) : Bool := b.2 != 0 && before a (b.1, b.2 - 1)

/-- In a part all work is in order with that of the actions whose pieces are in `some_`. -/
def orderly (turns first size : Nat) (ends : Bool) (some_ : Nat → Bool) : Bool :=
  let L := P.part turns first size
  let sets := L.sets
  let stops := P.stops turns first size
  stops.all fun r => !some_ r.piece || (stops.all fun b => b.piece < r.piece || b.at_.1 == r.at_.1 ||
      !clash (D.near r.at_.1 b.at_.1) (D.work r.at_.1 r.kind r.idx) (D.work b.at_.1 b.kind b.idx) || precedes (L.before sets) r.at_ b.at_ ||
      precedes (L.before sets) b.at_ r.at_) &&
    (!ends || (List.range P.waves.length).all fun i => i == r.at_.1 || !clash (D.near r.at_.1 i) (D.work r.at_.1 r.kind r.idx) (D.rest i) ||
      precedes (L.before sets) r.at_ (i, (L.waves.getD i []).length))

/-- Wave `i` uses bytes in the loop or before, that wave `j` may use many turns later. -/
def distant (i j : Nat) : Bool :=
  let size (i kind : Nat) : Nat := match P.waves[i]? with
    | some v => (if kind = 0 then v.pre else if kind = 1 then v.body else v.post).length
    | none => 0
  [(0, 1), (0, 2), (1, 1), (1, 2)].any fun kinds => (List.range (size i kinds.1)).any fun x =>
    ((List.range (size j kinds.2)).any fun y => clash (D.near i j) (D.work i kinds.1 x) (D.work j kinds.2 y)) ||
      kinds.2 == 2 && clash (D.near i j) (D.work i kinds.1 x) (D.rest j)

/-- For such waves, an action of `i` in a turn comes before one of `j` some turns later. -/
def linked (width : Nat) : Bool :=
  let L := P.part (2 * width + 1) 1 width
  let sets := L.sets
  let stops := P.stops (2 * width + 1) 1 width
  (List.range P.waves.length).all fun i => (List.range P.waves.length).all fun j => i == j || !P.distant D i j ||
    stops.any fun r => r.piece == 1 && r.at_.1 == i && stops.any fun b => b.piece == width && b.at_.1 == j && L.before sets r.at_ b.at_

def apartCheck (width : Nat) : Bool :=
  let turns := 2 * width + 1
  (List.range turns).all (fun n => P.orderly D n 0 (n + 2) true fun _ => true) &&
    P.orderly D turns 0 (turns + 1) false (· ≤ width) && P.orderly D turns 1 turns false (· == width + 1) &&
    P.orderly D turns 1 (turns + 1) true (width + 2 ≤ ·) && P.linked D width &&
    (List.range P.waves.length).all fun i => (List.range P.waves.length).all fun j => i == j || !clash (D.near i j) (D.rest i) (D.rest j)

end Period

/-- A launch of `groups` workgroups with `waves` waves each. Each wave has a part before the loop, one for a turn, and one after the loop.
`s[source]` has the number of turns, and `s[index]` counts them. -/
structure Wheel (groups waves : Nat) where
  program : Program
  /-- As in `Setup`. -/
  counter : List (Option (Fin groups) × Nat × Nat)
  pre : Fin groups × Fin waves → Plain
  body : Fin groups × Fin waves → Plain
  post : Fin groups × Fin waves → Plain
  index : Nat
  source : Nat
  pc : Fin groups × Fin waves → Nat
  /-- The registers with the numbers of turns of other loops. -/
  facts : Fin groups × Fin waves → List (Nat × Word)
  /-- The phases of the actions, as in `Track`. -/
  preNum : Fin groups × Fin waves → List Nat
  bodyNum : Fin groups × Fin waves → List Nat
  postNum : Fin groups × Fin waves → List Nat
  step : List Nat
  phases : List Nat

/-- No loop counts in this register. -/
def Plain.spares (register : Nat) : Plain → Bool
  | .act _ | .copies _ => true
  | .seq first second => first.spares register && second.spares register
  | .loop counter _ _ body => counter != register && body.spares register

def Plain.rows (p : Plain) (nums : List Nat) : Rows := p.acts.zipIdx.map fun entry => (entry.1, nums.getD entry.2 0)

namespace Wheel

variable {groups waves : Nat} (W : Wheel groups waves)

def period : Period where
  waves := (List.finRange (groups * waves)).map fun i =>
    let i := finProdFinEquiv.symm i
    ⟨(W.pre i).rows (W.preNum i), (W.body i).rows (W.bodyNum i), (W.post i).rows (W.postNum i)⟩
  step := W.step
  need := W.counter.map (·.2.2)
  phases := W.phases

/-- The launch with `turns` turns. The program and the other registers are the same for all. -/
def turning (turns : Nat) : Setup groups waves where
  program := W.program
  counter := W.counter
  wave i := .seq (W.pre i) (.seq (.loop W.index W.source turns (W.body i)) (W.post i))
  pc := W.pc
  facts i := (W.source, BitVec.ofNat 32 turns) :: W.facts i
  num i := ((W.period.listing turns).waves.getD (finProdFinEquiv i) []).map Prod.snd
  phases := (W.period.listing turns).phases

def ranges (copies : List Copy) : List Setup.Range := copies.flatMap fun c => [⟨c.source, c.first, 256, .read⟩, ⟨c.target, c.last, 256, .write⟩]

def duty : Period.Duty where
  work i kind idx :=
    if low : i < groups * waves then
      let i := finProdFinEquiv.symm ⟨i, low⟩
      match (if kind = 0 then W.pre i else if kind = 1 then W.body i else W.post i).parts.1[idx]? with
      | some entry => ranges entry.1 ++ [⟨if ((W.turning 0).counters.home entry.2.counter).isSome then .lds else .global,
          (W.turning 0).counters.place entry.2.counter, 4, .atomic⟩]
      | none => []
    else []
  rest i := if low : i < groups * waves then ranges (W.post (finProdFinEquiv.symm ⟨i, low⟩)).parts.2 else []
  near i j := i / waves == j / waves

def check (width : Nat) : Bool :=
  let all := (List.finRange groups).flatMap fun g => (List.finRange waves).map fun i => (g, i)
  let S := W.turning 0
  S.countersCheck && all.all (fun i =>
    ((S.facts i).all (fun fact => 2 < fact.1 && fact.1 < execReg) && (agreeCheck (W.facts i) && !((W.facts i).map Prod.fst).contains W.source)) &&
    (2 < W.index && W.index < execReg && W.index != W.source && !((W.facts i).map Prod.fst).contains W.index) &&
    (S.goodCheck i.1 (W.facts i) [] (W.pre i) && S.goodCheck i.1 (W.facts i) [W.index] (W.body i) && S.goodCheck i.1 (W.facts i) [] (W.post i)) &&
    ((W.pre i).spares W.source && (W.body i).spares W.source && (W.post i).spares W.source) &&
    ((W.pre i).parts.2.isEmpty && (W.body i).parts.2.isEmpty) &&
    laysCheck S.program (S.pc i) (((S.wave i).routine.nest S.counters).code ++ [(.endpgm, 1)])) &&
  W.period.check width && W.period.apartCheck W.duty width

end Wheel

/-- One check gives the conditions for every number of turns. -/
def WheelExpected : Prop :=
  ∀ (groups waves : Nat) (W : Wheel groups waves) (width : Nat), W.check width = true → ∀ turns < 2 ^ 32, (W.turning turns).Right

/-- So one program is never stuck before its end, ends in every fair execution and has no race, whatever number of turns its register has. -/
def WheelEndsExpected : Prop :=
  ∀ (groups waves : Nat) (W : Wheel groups waves) (width : Nat), W.check width = true → ∀ turns < 2 ^ 32, ∀ start, (W.turning turns).Begins start →
    (W.turning turns).Ends start

/-- For each number of turns there is such a launch. -/
def WheelBeginsExpected : Prop :=
  ∀ (groups waves : Nat) (W : Wheel groups waves) (width : Nat), W.check width = true → ∀ turns < 2 ^ 32, (W.turning turns).Starts

/-! ### Examples -/

/-- The program for two waves whose code begins at 0 and at 4096. -/
def Wheel.coded (W : Wheel 1 2) : Wheel 1 2 :=
  { W with
    pc := fun i => 4096 * i.2
    program := (Setup.coded (W.turning 0)).program }

/-- The ring of `sample`. In the last piece wave 1 copies what it has to another place. -/
def sampleWheel : Wheel 1 2 :=
  let fill : Plain := .copies [⟨.global, 4096, .lds, 0⟩]
  let drain : Plain := .copies [⟨.lds, 0, .global, 8192⟩]
  let give (p : Nat) : Plain := .seq (.act (.parity 1 p)) (.seq fill (.act (.arrive 0 1)))
  let take (p : Nat) : Plain := .seq (.act (.parity 0 p)) (.seq drain (.act (.arrive 1 1)))
  Wheel.coded {
    program := fun _ => none
    counter := [(some 0, 1024, 1), (some 0, 1028, 1)]
    pre := fun i => if i.2 = 0 then .seq fill (.act (.arrive 0 1)) else take 0
    body := fun i => if i.2 = 0 then .seq (give 0) (give 1) else .seq (take 1) (take 0)
    post := fun i => if i.2 = 0 then .copies [] else .copies [⟨.global, 8192, .global, 16384⟩]
    index := 3
    source := 4
    pc := fun _ => 0
    facts := fun _ => []
    preNum := fun i => if i.2 = 0 then [0] else [0, 0]
    bodyNum := fun i => if i.2 = 0 then [0, 1, 1, 2] else [1, 1, 2, 2]
    postNum := fun _ => []
    step := [2, 2]
    phases := [1, 1] }

/-- The example with other bodies and the program for them. -/
def Wheel.withBody (W : Wheel 1 2) (facts : List (Nat × Word)) (before : Fin 2 → Plain) : Wheel 1 2 :=
  Wheel.coded { W with facts := fun _ => facts, body := fun i => .seq (before i.2) (W.body i) }

def Wheel.withPost (W : Wheel 1 2) (post : Fin 2 → Plain) : Wheel 1 2 := Wheel.coded { W with post := fun i => post i.2 }

def acceptedWheels : List (Wheel 1 2) :=
  let W := sampleWheel
  [W,
    -- an inner loop with a counter of its own
    W.withBody [(5, 1)] fun _ => .loop 6 5 1 (.copies []),
    -- a value that is given twice
    W.withBody [(7, 1), (7, 1)] fun _ => .copies [],
    -- both waves read the same bytes
    W.withPost fun i => if i = 0 then .copies [⟨.global, 4096, .global, 32768⟩] else .copies [⟨.global, 8192, .global, 16384⟩],
    -- the copy at the end reads the slot, which the other wave could not fill again
    W.withPost fun i => if i = 0 then .copies [] else .copies [⟨.lds, 0, .global, 16384⟩]]

def refusedWheels : List (Wheel 1 2) :=
  let W := sampleWheel
  [ -- an instruction less
    { W with program := fun at_ => if at_ = 0 then none else W.program at_ },
    -- the loop counts in the register with the number of turns, or in one of the synchronization
    Wheel.coded { W with index := 4 }, Wheel.coded { W with index := 2 },
    -- an inner loop counts in the same register as the outer one, or in the one with its number of turns
    W.withBody [(5, 1)] fun _ => .loop 3 5 1 (.copies []), W.withBody [(5, 1)] fun _ => .loop 4 5 1 (.copies []),
    -- wave 0 reads at the end what wave 1 writes, with nothing in between
    W.withPost fun i => if i = 0 then .copies [⟨.global, 16384, .global, 32768⟩] else .copies [⟨.global, 8192, .global, 16384⟩],
    -- wave 0 fills the slot before it waits for it
    W.withBody [] fun i => if i = 0 then .copies [⟨.global, 4096, .lds, 0⟩] else .copies [],
    -- wave 0 reads in the loop what wave 1 writes, in no order
    W.withBody [] fun i => if i = 0 then .copies [⟨.global, 8192, .global, 32768⟩] else .copies [],
    -- the counters go on by another number of phases
    { W with step := [1, 1] },
    -- a register has two values, or the one with the number of turns has another value
    W.withBody [(7, 0), (7, 1)] fun _ => .copies [], W.withBody [(4, 5)] fun _ => .copies []]

/-- The check accepts the ring and its harmless changes, and refuses each change that breaks one condition. -/
def WheelCasesExpected : Prop :=
  acceptedWheels.map (·.check 2) = List.replicate 5 true ∧ refusedWheels.map (·.check 2) = List.replicate 11 false

end AMDGPU.Pipeline
