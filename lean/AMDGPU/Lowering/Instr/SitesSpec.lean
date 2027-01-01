import AMDGPU.Lowering.Instr.GroupsSpec

/-!
A `.sync` collective whose lanes wait at different instructions. PTX pairs the lanes of a warp by the
operation and the member mask, wherever the instructions are. AMD lanes act together only when one
instruction is issued for them. So the code meets: every site moves its operands to common registers, the row
runs once for each member mask, as in `GroupLoopExpected`, and every site gets its results back.

This covers the lanes that the wave has brought to the meeting, each from one site. A branch with several
arms and its join does that (`DivergeExpected`). A lane that waits for a lane which gets to its site only after
the meeting needs another meeting there.
-/

namespace AMDGPU.Lowering.Rows

/-- Moves for the lanes of a site: registers, and bits of SGPR pairs. Each is a destination and a source. -/
structure Moves where
  words : List (Nat × VSrc)
  bits : List (Nat × Nat)

/-- `scratch` is a pair for the bits. -/
def Moves.code (moves : Moves) (arrived scratch : Nat) : List Instr :=
  [.smov64 execReg (.reg arrived)] ++ (moves.words.map (fun move => .vop1 .mov move.1 move.2) ++
    moves.bits.flatMap fun move => Placement.writeMask scratch move.1 move.2)

def Moves.vregs (moves : Moves) : List Nat := moves.words.map Prod.fst

def Moves.pairs (moves : Moves) : List Nat := moves.bits.map Prod.fst

/-- What a lane of the site has after the moves. -/
def Moves.Delivered (moves : Moves) (before after : Regs) (lane : Fin 64) : Prop :=
  (∀ move ∈ moves.words, (after.vgpr move.1)[lane] = before.vsrc lane move.2) ∧
    ∀ move ∈ moves.bits, after.mask move.1 lane = before.mask move.2 lane

/-- A site: the pair with the lanes that arrived there, and its moves before and after the row. -/
structure Site where
  arrived : Nat
  gather : Moves
  scatter : Moves

/-- `entered` holds all lanes. -/
def gatherCode (sites : List Site) (entered scratch : Nat) : List Instr :=
  [.smov64 entered (.reg execReg)] ++ (sites.flatMap (fun site => site.gather.code site.arrived scratch) ++
    [.smov64 execReg (.reg entered)])

def scatterCode (sites : List Site) (entered scratch : Nat) : List Instr :=
  sites.flatMap (fun site => site.scatter.code site.arrived scratch) ++ [.smov64 execReg (.reg entered)]

def pairRegs (pairs : List Nat) : List Nat := pairs.flatMap fun low => [low, low + 1]

/-- The moves do not overwrite what they still have to read. `kept` are pairs that they have to keep. SGPR
pairs start at an even register, as AMD requires. -/
structure Moves.Fits (moves : Moves) (kept : List Nat) (scratch : Nat) : Prop where
  words : moves.words.Pairwise fun first later => first.1 ≠ later.1 ∧ later.2 ≠ .vgpr first.1
  bits : moves.bits.Pairwise fun first later => first.1 ≠ later.1 ∧ later.2 ≠ first.1
  even : ∀ move ∈ moves.bits, move.1 % 2 = 0 ∧ move.2 % 2 = 0 ∧ move.1 < execReg ∧ move.2 < execReg
  noScratch : ∀ move ∈ moves.bits, move.1 ≠ scratch ∧ move.2 ≠ scratch
  kept : ∀ low ∈ kept, low % 2 = 0 ∧ low < execReg ∧ low ≠ scratch ∧ low ∉ moves.pairs

/-- The SGPRs that all moves together write. -/
def movedRegs (all : List Moves) (scratch : Nat) : List Nat :=
  pairRegs (all.flatMap Moves.pairs) ++ [scratch, scratch + 1, execReg, execReg + 1]

/-- What the sites and the registers of the row have to respect. -/
structure SitesFit (sites : List Site) (entered scratch : Nat) (vregs sregs : List Nat) : Prop where
  gather : ∀ site ∈ sites, site.gather.Fits (entered :: sites.map Site.arrived) scratch
  scatter : ∀ site ∈ sites, site.scatter.Fits (entered :: sites.map Site.arrived) scratch
  pair : scratch % 2 = 0 ∧ scratch < execReg
  lanes : entered % 2 = 0 ∧ entered < execReg ∧ entered ≠ scratch ∧ entered ∉ sites.map Site.arrived
  /-- A scalar operand is not a register that the moves use. -/
  gatherScalar : ∀ site ∈ sites, ∀ move ∈ site.gather.words, ∀ index : Nat, move.2 = .scalar (.reg index) →
    index ∉ [entered, entered + 1] ++ movedRegs (sites.map Site.gather) scratch
  scatterScalar : ∀ site ∈ sites, ∀ move ∈ site.scatter.words, ∀ index : Nat, move.2 = .scalar (.reg index) →
    index ∉ movedRegs (sites.map Site.scatter) scratch
  /-- The bits that one site reads are not those that another gets. -/
  gatherBits : ∀ site ∈ sites, ∀ move ∈ site.gather.bits, move.2 ≠ entered
  /-- The row keeps the lanes of the sites. -/
  row : ∀ low ∈ entered :: sites.map Site.arrived, low ∉ sregs ∧ low + 1 ∉ sregs

/-- The lanes of the sites are the active lanes, each at one site. -/
def Arrived (sites : List Site) (r : Regs) : Prop :=
  (∀ lane : Fin 64, r.exec[lane] = true ↔ ∃ site ∈ sites, r.mask site.arrived lane = true) ∧
    sites.Pairwise fun a b => ∀ lane, r.mask a.arrived lane = true → r.mask b.arrived lane = false

/-- The registers of the program from the gathering of the operands to the delivery of the results. -/
structure Meeting (program : Program) (target : Target) (sites : List Site) (s entered scratch start loop top bottom
    leave stop : Nat) (key : Nat) (body : List Instr) : Prop where
  gather : PlacedAt program start (padded target (gatherCode sites entered scratch) ++ idle Instr.maxStates) loop
  enter : PlacedAt program loop (padded target (groupStart s) ++ idle Instr.maxStates) top
  turns : LoopAt program top (idle Instr.maxStates ++ padded target (groupTurn s key body) ++ idle Instr.maxStates)
    bottom
  exit : PlacedAt program bottom (idle Instr.maxStates ++ groupEnd s) leave
  scatter : PlacedAt program leave (idle Instr.maxStates ++ padded target (scatterCode sites entered scratch)) stop

/-- A row with operands of any value, and what it gives for them. -/
structure RowFamily {Value Out : Type} (s key : Nat) (body : List Instr) (vregs sregs : List Nat)
    (operands : Value → Regs → Prop) (out : Regs → Fin 64 → Out) (result : Value → RowResult Out) : Prop where
  body : ∀ value, RowBody s key body vregs sregs (operands value) out (result value)
  value : ∀ r, ∃ value, operands value r

/-- Every lane gets the result of its group, which are the lanes of all sites that name its member mask. The
operands of a lane are those of its own site, and the results go to the registers of its site. -/
def SitesExpected : Prop :=
  ∀ {Value Out : Type} (program : Program) (target : Target) (sites : List Site)
    (s key entered scratch start loop top bottom leave stop : Nat) (body : List Instr) (vregs sregs : List Nat)
    (operands : Value → Regs → Prop) (out : Regs → Fin 64 → Out) (result : Value → RowResult Out),
    s + 8 ≤ execReg → SitesFit sites entered scratch vregs (sregs ++ groupRegs s) →
    RowFamily s key body vregs sregs operands out result →
    Meeting program target sites s entered scratch start loop top bottom leave stop key body →
    ∀ w : Wave, w.status = .running → w.pc = start → Arrived sites w.regs →
      (∃ lane : Fin 64, w.regs.exec[lane] = true) →
      ∃ (list : List Instr) (gathered done final : Regs) (value : Value),
        Walk program w list { w with regs := final, pc := stop } ∧ Instr.wellSpaced target list = true ∧
        (∀ site ∈ sites, ∀ lane, w.regs.mask site.arrived lane = true → site.gather.Delivered w.regs gathered lane) ∧
        operands value gathered ∧
        (∀ lane : Fin 64, w.regs.exec[lane] = true → (result value).holds (fun other =>
          w.regs.exec[other] && decide ((gathered.vgpr key)[other] = (gathered.vgpr key)[lane])) (out done)) ∧
        (∀ site ∈ sites, ∀ lane, w.regs.mask site.arrived lane = true → site.scatter.Delivered done final lane) ∧
        final.exec = w.regs.exec ∧
        -- A lane changes the registers of its own site only, besides those of the meeting.
        (∀ (lane : Fin 64) (index : Nat), index ∉ vregs ++ (sites.map Site.gather).flatMap Moves.vregs →
          (∀ site ∈ sites, w.regs.mask site.arrived lane = true → index ∉ site.scatter.vregs) →
          (final.vgpr index)[lane] = (w.regs.vgpr index)[lane]) ∧
        (∀ index : Nat, index ∉ sregs ++ groupRegs s ++ [entered, entered + 1] ++
          movedRegs (sites.map Site.gather ++ sites.map Site.scatter) scratch → final.sgpr index = w.regs.sgpr index) ∧
        -- The row finds the other SGPRs as they were.
        ∀ index : Nat, index ∉ [entered, entered + 1] ++ movedRegs (sites.map Site.gather) scratch → gathered.sgpr index = w.regs.sgpr index

/-! ### The rows -/

/-- An instruction where lanes wait: the pair with its lanes, its member mask, up to three register operands, a
predicate operand, and its results. -/
structure SyncSite where
  arrived : Nat
  members : VSrc
  words : List VSrc := []
  predicate : Option Nat := none
  dst : Option Nat := none
  flag : Option Nat := none

/-- The common registers: member mask, operands and register result from the VGPR `c`, predicate operand and
result in the SGPR pairs `q` and `q + 2`. -/
def SyncSite.site (sync : SyncSite) (c q : Nat) : Site where
  arrived := sync.arrived
  gather :=
    { words := (c, sync.members) :: sync.words.zipIdx.map fun entry => (c + 1 + entry.2, entry.1)
      bits := sync.predicate.toList.map fun source => (q, source) }
  scatter :=
    { words := sync.dst.toList.map fun dst => (dst, .vgpr (c + 4))
      bits := sync.flag.toList.map fun flag => (flag, q + 2) }

/-- The registers of the meeting. -/
structure MeetingRegs where
  /-- The loop, the lanes that entered, a pair for the moves, and the common registers. -/
  s : Nat
  entered : Nat
  scratch : Nat
  c : Nat
  q : Nat

/-- The lanes that act together with `lane`: those of its warp that name its member mask, at any site. -/
def together (r : Regs) (members : Fin 64 → Word) (lane : Fin 64) : List (Fin 64) :=
  membersOf (fun other => r.exec[other] && decide (members other = members lane)) lane

/-- The code of the meeting around `body`, for a wave that has the lanes of all sites. It ends at `stop`, has its
wait states, and `post` holds for the registers before and after. -/
def Meets (regs : MeetingRegs) (body : List Instr) (vregs sregs : List Nat) (sites : List SyncSite)
    (post : Regs → Regs → Prop) : Prop :=
  ∀ (program : Program) (target : Target) (start loop top bottom leave stop : Nat),
    let all := sites.map (·.site regs.c regs.q)
    regs.s + 8 ≤ execReg → SitesFit all regs.entered regs.scratch vregs (sregs ++ groupRegs regs.s) →
    Meeting program target all regs.s regs.entered regs.scratch start loop top bottom leave stop regs.c body →
    ∀ w : Wave, w.status = .running → w.pc = start → Arrived all w.regs →
      (∃ lane : Fin 64, w.regs.exec[lane] = true) →
      ∃ (list : List Instr) (final : Regs), Walk program w list { w with regs := final, pc := stop } ∧
        Instr.wellSpaced target list = true ∧ final.exec = w.regs.exec ∧ post w.regs final

/-- `lane` waits at `site`. -/
def WaitsAt (sites : List SyncSite) (r : Regs) (lane : Fin 64) (site : SyncSite) : Prop :=
  site ∈ sites ∧ r.mask site.arrived lane = true

/-- `vote.sync` at several sites. `holds` is the predicate of each lane at its site. -/
def SiteVoteExpected : Prop :=
  ∀ (vote : Vote) (t : Scratch) (regs : MeetingRegs) (sites : List SyncSite), LoopApart regs.s regs.c t →
    t.Apart (regs.q + 2) → regs.q + 3 < execReg → t.Apart regs.q →
    pairApart regs.s (regs.q + 2) → pairApart regs.s regs.q →
    (∀ site ∈ sites, site.predicate.isSome ∧ site.flag.isSome) →
    Meets regs (vote.instrs t (regs.q + 2) regs.q) t.vregs ((regs.q + 2) :: (regs.q + 2 + 1) :: t.sregs) sites fun r r' =>
      ∀ (members : Fin 64 → Word) (holds : Fin 64 → Bool),
        (∀ lane site, WaitsAt sites r lane site → members lane = r.vsrc lane site.members ∧
          ∀ p, site.predicate = some p → holds lane = r.mask p lane) →
        ∀ lane site, WaitsAt sites r lane site → ∀ flag, site.flag = some flag →
          r'.mask flag lane = vote.result ((together r members lane).map holds)

/-- `vote.sync.ballot` at several sites. -/
def SiteBallotExpected : Prop :=
  ∀ (t : Scratch) (regs : MeetingRegs) (sites : List SyncSite), LoopApart regs.s regs.c t →
    t.Avoids (.vgpr (regs.c + 4)) → t.Apart regs.q → regs.q + 1 < execReg → pairApart regs.s regs.q →
    (∀ site ∈ sites, site.predicate.isSome ∧ site.dst.isSome) →
    Meets regs (ballotCode t (regs.c + 4) regs.q) ((regs.c + 4) :: t.vregs) t.sregs sites fun r r' =>
      ∀ (members : Fin 64 → Word) (holds : Fin 64 → Bool),
        (∀ lane site, WaitsAt sites r lane site → members lane = r.vsrc lane site.members ∧
          ∀ p, site.predicate = some p → holds lane = r.mask p lane) →
        ∀ lane site, WaitsAt sites r lane site → ∀ dst, site.dst = some dst →
          (r'.vgpr dst)[lane].toNat = (together r members lane).foldl
            (fun bits other => if holds other then bits ||| 2 ^ (other.val % 32) else bits) 0

/-- `redux.sync` of integers at several sites. -/
def SiteReduceExpected : Prop :=
  ∀ (op : Reduction) (signed : Bool) (t : Scratch) (regs : MeetingRegs) (sites : List SyncSite),
    LoopApart regs.s regs.c t → t.Avoids (.vgpr (regs.c + 4)) → t.Avoids (.vgpr (regs.c + 1)) →
    (∀ site ∈ sites, site.words.length = 1 ∧ site.dst.isSome) →
    Meets regs (reduceInstrs op signed t (regs.c + 4) (.vgpr (regs.c + 1))) ((regs.c + 4) :: t.vregs) t.sregs sites fun r r' =>
      ∀ members value : Fin 64 → Word,
        (∀ lane site, WaitsAt sites r lane site → members lane = r.vsrc lane site.members ∧
          ∀ a, site.words = [a] → value lane = r.vsrc lane a) →
        ∀ lane site, WaitsAt sites r lane site → ∀ dst, site.dst = some dst →
          op.result signed ((together r members lane).map fun other => (value other).toNat) =
            some ((r'.vgpr dst)[lane]).toNat

/-- `redux.sync.min|max{.abs}.f32` at several sites. A lane has its result if its own group has no NaN, whatever other groups have. -/
def SiteReduceFloatExpected : Prop :=
  ∀ (target : Target) (least abs : Bool) (t : Scratch) (regs : MeetingRegs) (sites : List SyncSite),
    LoopApart regs.s regs.c t → t.Avoids (.vgpr (regs.c + 4)) → t.Avoids (.vgpr (regs.c + 1)) →
    t.Avoids (.vgpr (regs.c + 2)) → (∀ site ∈ sites, site.words.length = 1 ∧ site.dst.isSome) →
    Meets regs (reduceFloat target least abs t (regs.c + 4) (regs.c + 2) (.vgpr (regs.c + 1)))
      ((regs.c + 4) :: (regs.c + 2) :: t.vregs) t.sregs sites fun r r' =>
      ∀ (members value : Fin 64 → Word) (values : Fin 64 → WithBot (WithTop ℚ)),
        (∀ lane site, WaitsAt sites r lane site → members lane = r.vsrc lane site.members ∧
          ∀ a, site.words = [a] → value lane = r.vsrc lane a) →
        ∀ lane site, WaitsAt sites r lane site → ∀ dst, site.dst = some dst →
          (∀ other ∈ together r members lane, F32.order (F32.decode
            (if abs then 0x7fffffff &&& value other else value other)) = some (values other)) →
          F32.order (F32.decode (r'.vgpr dst)[lane]) =
            if least then ((together r members lane).map values).min? else ((together r members lane).map values).max?

/-- `elect.sync` at several sites. The group has one leader, wherever it waits. -/
def SiteElectExpected : Prop :=
  ∀ (t : Scratch) (regs : MeetingRegs) (sites : List SyncSite), LoopApart regs.s regs.c t →
    t.Avoids (.vgpr (regs.c + 4)) → t.Apart (regs.q + 2) → regs.q + 3 < execReg → pairApart regs.s (regs.q + 2) →
    (∀ site ∈ sites, site.dst.isSome ∧ site.flag.isSome) →
    Meets regs (electInstrs t (regs.c + 4) (regs.q + 2)) ((regs.c + 4) :: t.vregs)
      ((regs.q + 2) :: (regs.q + 2 + 1) :: t.sregs) sites fun r r' =>
      ∀ members : Fin 64 → Word,
        (∀ lane site, WaitsAt sites r lane site → members lane = r.vsrc lane site.members) →
        ∃ leader : Fin 64 → Fin 64, ∀ lane site, WaitsAt sites r lane site →
          leader lane ∈ together r members lane ∧ (∀ other ∈ together r members lane, leader other = leader lane) ∧
          (∀ dst, site.dst = some dst → (r'.vgpr dst)[lane].toNat = (leader lane).val % 32) ∧
          ∀ flag, site.flag = some flag → r'.mask flag lane = decide (lane = leader lane)

/-- `shfl.sync` at several sites. The value comes from the site of the source lane. PTX leaves it open when the
source is no member. -/
def SiteShuffleExpected : Prop :=
  ∀ (mode : Shuffle) (t : Scratch) (regs : MeetingRegs) (sites : List SyncSite), LoopApart regs.s regs.c t →
    (∀ k : Nat, k < 4 → t.Avoids (.vgpr (regs.c + 1 + k))) → t.Apart (regs.q + 2) → regs.q + 3 < execReg →
    pairApart regs.s (regs.q + 2) → (∀ site ∈ sites, site.words.length = 3 ∧ site.dst.isSome ∧ site.flag.isSome) →
    Meets regs (mode.instrs t (regs.c + 4) (regs.q + 2) (.vgpr (regs.c + 1)) (.vgpr (regs.c + 2)) (.vgpr (regs.c + 3)))
      ((regs.c + 4) :: t.vregs) ((regs.q + 2) :: (regs.q + 2 + 1) :: t.sregs) sites fun r r' =>
      ∀ members value distance bound : Fin 64 → Word,
        (∀ lane site, WaitsAt sites r lane site → members lane = r.vsrc lane site.members ∧
          ∀ a b c, site.words = [a, b, c] →
            value lane = r.vsrc lane a ∧ distance lane = r.vsrc lane b ∧ bound lane = r.vsrc lane c) →
        ∀ lane site, WaitsAt sites r lane site →
          let result := mode.source (lane.val % 32) (distance lane).toNat (bound lane).toNat
          (∀ flag, site.flag = some flag → r'.mask flag lane = result.2) ∧
          ∀ dst, site.dst = some dst → ∀ other ∈ together r members lane, other.val % 32 = result.1 →
            (r'.vgpr dst)[lane] = value other

end AMDGPU.Lowering.Rows
