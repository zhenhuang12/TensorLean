import AMDGPU.Lowering.Instr.AmongSpec
import AMDGPU.Lowering.Instr.ArriveRowSpec
import AMDGPU.Lowering.Instr.SitesSpec

/-!
The meeting that every `.sync` collective of PTX begins with, `bar.warp.sync` included. PTX looks at what the other lanes of the warp do. It lets the lanes of a
member mask go when every member that has not exited waits for the same collective with the same mask. It refuses a mask that names a lane beyond the CTA, a mask without
the lane itself, and members that name another mask. `verdict` is that rule.

`gateCode` decides it in a wave. The code of a row is a wait, the gate at all sites of the collective, and a branch. Only behind the branch does the collective itself
begin, with `SitesExpected`. `bar.warp.sync` ends there.
-/

namespace AMDGPU.Lowering.Rows

/-! ### The rule of PTX -/

/-- What a lane does when another lane of its warp waits for a collective. `op` tells collectives apart that PTX does not pair. -/
inductive LaneAt (Op : Type) where
  | absent
  | exited
  | busy
  | waiting (op : Op) (members : Word)
  deriving DecidableEq

inductive Verdict where
  /-- Undefined in PTX. -/
  | wrong
  /-- Some member has not come yet. -/
  | wait
  | go (together : List (Fin 32))
  deriving DecidableEq

variable {Op : Type} [DecidableEq Op]

/-- The members in their order, as PTX `group` goes through them. `elect.sync` waits for a member that has exited, the others pass over it. -/
def Verdict.collect (elect : Bool) (op : Op) (members : Word) (lanes : Fin 32 → LaneAt Op) : List (Fin 32) → List (Fin 32) → Verdict
  | [], found => .go found
  | lane :: rest, found =>
    if members.getLsbD lane then
      match lanes lane with
      | .absent => .wrong
      | .exited => if elect then .wait else Verdict.collect elect op members lanes rest found
      | .busy => .wait
      | .waiting op' members' =>
        if op' ≠ op then .wait else if members' ≠ members then .wrong else Verdict.collect elect op members lanes rest (found ++ [lane])
    else Verdict.collect elect op members lanes rest found

def verdict (elect : Bool) (lanes : Fin 32 → LaneAt Op) (lane : Fin 32) : Verdict :=
  match lanes lane with
  | .waiting op members => if members.getLsbD lane then Verdict.collect elect op members lanes (List.finRange 32) [] else .wrong
  | _ => .wait

/-- A lane goes exactly when it is in its mask, and every member waits with it or is passed over. The lanes that go with it are those members. -/
def VerdictExpected : Prop :=
  ∀ (Op : Type) [DecidableEq Op] (elect : Bool) (lanes : Fin 32 → LaneAt Op) (lane : Fin 32) (op : Op) (members : Word), lanes lane = .waiting op members →
    ∀ found, verdict elect lanes lane = .go found ↔ members.getLsbD lane = true ∧
      (∀ other : Fin 32, members.getLsbD other = true → lanes other = .waiting op members ∨ lanes other = .exited ∧ elect = false) ∧
      found = (List.finRange 32).filter fun other : Fin 32 => members.getLsbD other && decide (lanes other = .waiting op members)

/-! ### The gate -/

/-- For the active lanes, which name one mask: put into `open` those whose warp has all members. The lanes of `passed` need not come. Six SGPRs from `t` on are
temporary. -/
def gateCode (t key passed open_ : Nat) : List Instr :=
  [.readfirstlane t key, .smov (t + 1) (.reg t), .sop64 .andn2 (t + 2) (.reg t) (.reg passed), .sop64 .xor (t + 2) (.reg (t + 2)) (.reg execReg),
    .scmpEqU32 (.reg (t + 2)) (.lit 0), .scselect32 (t + 4) (.lit (-1)) (.lit 0),
    .scmpEqU32 (.reg (t + 2 + 1)) (.lit 0), .scselect32 (t + 4 + 1) (.lit (-1)) (.lit 0),
    .sop64 .andn2 open_ (.reg open_) (.reg execReg), .sop64 .andn2 (t + 2) (.reg execReg) (.reg (t + 4)), .sop64 .andn2 (t + 2) (.reg execReg) (.reg (t + 2)),
    .sop64 .or open_ (.reg open_) (.reg (t + 2))]

def gateRegs (t : Nat) : List Nat := (List.range 6).map (t + ·)

/-- The lanes of the warp that act are exactly the members that have to come. -/
def Complete (active passed : Fin 64 → Bool) (members : Word) (lane : Fin 64) : Prop :=
  ∀ other : Fin 64, other.val / 32 = lane.val / 32 → active other = (members.getLsbD (other.val % 32) && !passed other)

def gateResult (members : Fin 64 → Word) (over : Fin 64 → Bool) : RowResult Bool where
  holds active out := ∀ lane, active lane = true → (∀ other : Fin 64, active other = true → members other = members lane) →
    (out lane = true ↔ Complete active over (members lane) lane)
  only _ _ _ same given lane on := (same lane on) ▸ given lane on

/-- The gate as the body of `GroupLoopExpected`. -/
def GateExpected : Prop :=
  ∀ (s t key passed open_ : Nat) (members : Fin 64 → Word) (over : Fin 64 → Bool), s + 8 ≤ execReg → t + 6 ≤ execReg → (t + 6 ≤ s ∨ s + 8 ≤ t) →
    pairApart s passed → passed + 1 < execReg → (passed + 1 < t ∨ t + 6 ≤ passed) → pairApart s open_ → open_ + 1 < execReg → (open_ + 1 < t ∨ t + 6 ≤ open_) →
    (passed + 1 < open_ ∨ open_ + 1 < passed) →
    RowBody s key (gateCode t key passed open_) [] (open_ :: (open_ + 1) :: gateRegs t)
      (fun r => (∀ lane : Fin 64, (r.vgpr key)[lane] = members lane) ∧ ∀ lane, r.mask passed lane = over lane) (fun r lane => r.mask open_ lane)
      (gateResult members over)

/-! ### The row -/

/-- The gate has no operand but the mask. It gives each site the lanes that may go. -/
def SyncSite.gate (sync : SyncSite) (open_ : Nat) : SyncSite := { arrived := sync.arrived, members := sync.members, flag := some open_ }

def gateSites (sites : List SyncSite) (regs : MeetingRegs) (open_ : Nat) : List Site := sites.map fun sync => (sync.gate open_).site regs.c regs.q

/-- The SGPRs of the gate besides those of the meeting. -/
def gateSregs (regs : MeetingRegs) (t : Nat) : List Nat := (regs.q + 2) :: (regs.q + 2 + 1) :: gateRegs t

structure RendezvousFits (sites : List SyncSite) (regs : MeetingRegs) (t passed open_ : Nat) : Prop where
  fit : SitesFit (gateSites sites regs open_) regs.entered regs.scratch [] (gateSregs regs t ++ groupRegs regs.s)
  low : regs.s + 8 ≤ execReg ∧ t + 6 ≤ execReg ∧ regs.q + 3 < execReg ∧ passed + 1 < execReg
  temporary : t + 6 ≤ regs.s ∨ regs.s + 8 ≤ t
  result : pairApart regs.s (regs.q + 2) ∧ (regs.q + 3 < t ∨ t + 6 ≤ regs.q + 2)
  passed : pairApart regs.s passed ∧ (passed + 1 < t ∨ t + 6 ≤ passed) ∧ (passed + 1 < regs.q + 2 ∨ regs.q + 3 < passed) ∧
    (passed + 1 < regs.entered ∨ regs.entered + 1 < passed) ∧ (passed + 1 < regs.scratch ∨ regs.scratch + 1 < passed)
  kept : ∀ site ∈ sites, site.arrived ≠ open_

/-- The wait is at `pc`, and the gate begins behind it at `gate`. A wave in which all lanes may go comes to `go`, where the collective itself begins. Else it goes
to `hold`. -/
def RendezvousAt (program : Program) (target : Target) (sites : List SyncSite) (regs : MeetingRegs) (t passed open_ pc gate go hold : Nat) : Prop :=
  ∃ size loop top bottom leave check branch width offset, program pc = some (waitAll, size) ∧ pc + size = gate ∧
    Meeting program target (gateSites sites regs open_) regs.s regs.entered regs.scratch gate loop top bottom leave check regs.c
      (gateCode t regs.c passed (regs.q + 2)) ∧
    PlacedAt program check (idle Instr.maxStates ++ [.sop64 .andn2 regs.scratch (.reg execReg) (.reg open_)] ++ idle Instr.maxStates) branch ∧
    program branch = some (.cbranch .scc1 offset, width) ∧ branch + width = go ∧ ((go : Nat) + offset).toNat = hold

/-- The registers show what the lanes do. The lanes that wait for `op` are at the sites. `passed` has the lanes that have exited, or nothing for `elect.sync`. -/
structure Shows (sites : List SyncSite) (passed : Nat) (elect : Bool) (op : Op) (r : Regs) (state : Fin 64 → LaneAt Op) : Prop where
  waits : ∀ lane members, state lane = .waiting op members ↔ ∃ site, WaitsAt sites r lane site ∧ members = r.vsrc lane site.members
  passed : ∀ lane, r.mask passed lane = true ↔ state lane = .exited ∧ elect = false

/-- What PTX says of a lane that waits, from what the lanes of its warp do. -/
def verdictAt (elect : Bool) (state : Fin 64 → LaneAt Op) (lane : Fin 64) : Verdict :=
  verdict elect (fun l : Fin 32 => state ⟨lane.val / 32 * 32 + l.val, by omega⟩) ⟨lane.val % 32, by omega⟩

/-- From the gate on, with the registers that the wave has there. -/
def Gated {Group : Type} [DecidableEq Group] {waves : Nat} (program : Program) (target : Target) (g : Group) (i : Fin waves) (own : Space → Nat → Prop)
    (sites : List SyncSite) (regs : MeetingRegs) (t passed open_ go hold : Nat) (m : Machine Group waves) : Prop :=
  let r := (m.wave g i).regs
  Arrived (gateSites sites regs open_) r → (∃ lane : Fin 64, r.exec[lane] = true) →
    ∃ (list : List Instr) (final : Regs), Instr.wellSpaced target list = true ∧
      ((∀ lane : Fin 64, r.exec[lane] = true → final.mask open_ lane = true) → Reaches program g i own m list.length go fun m' => (m'.wave g i).regs = final) ∧
      (¬(∀ lane : Fin 64, r.exec[lane] = true → final.mask open_ lane = true) → Reaches program g i own m list.length hold fun m' => (m'.wave g i).regs = final) ∧
      final.exec = r.exec ∧ Arrived (gateSites sites regs open_) final ∧
      (∀ index : Nat, index ≠ regs.c → final.vgpr index = r.vgpr index) ∧
      (∀ index : Nat, index ∉ gateSregs regs t ++ groupRegs regs.s ++ [regs.entered, regs.entered + 1, open_, open_ + 1, regs.scratch, regs.scratch + 1, execReg, execReg + 1] →
        final.sgpr index = r.sgpr index) ∧
      ∀ (Op : Type) [DecidableEq Op] (elect : Bool) (op : Op) (state : Fin 64 → LaneAt Op), Shows sites passed elect op r state →
        ∀ lane : Fin 64, r.exec[lane] = true →
          -- A lane may go if PTX lets every lane go that waits with its mask. A lane that is not in its own mask stops the others, as PTX refuses it.
          (final.mask open_ lane = true ↔ ∀ other : Fin 64, other.val / 32 = lane.val / 32 → state other = state lane → ∃ found, verdictAt elect state other = .go found) ∧
          (final.mask open_ lane = true → ∀ found, verdictAt elect state lane = .go found →
            ∀ members : Fin 64 → Word, (∀ lane site, WaitsAt sites r lane site → members lane = r.vsrc lane site.members) →
            ∀ other : Fin 64, other ∈ together r members lane ↔ other.val / 32 = lane.val / 32 ∧ ⟨other.val % 32, by omega⟩ ∈ found)

/-- The meeting of a `.sync` collective, from any state of the memory and with any operations outstanding. The wave gets to the gate with nothing outstanding. It
passes the gate exactly when PTX lets all lanes that wait go. So it does not pass while a member is busy, and not with a mask that PTX refuses. The lanes that go
together in PTX are those with which the rows of `SitesSpec` combine a lane, behind the gate. All steps of other waves are allowed in between. For `bar.warp.sync` this is the
whole row. -/
def RendezvousExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (target : Target) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves) (sites : List SyncSite)
    (regs : MeetingRegs) (t passed open_ pc gate go hold : Nat), RendezvousFits sites regs t passed open_ →
    RendezvousAt program target sites regs t passed open_ pc gate go hold → (start.wave g i).status = .running → (start.wave g i).pc = pc →
    Reaches program g i own start 1 gate (Gated program target g i own sites regs t passed open_ go hold)

/-- A walk of a wave with nothing outstanding, in every execution. -/
def WalkReachesExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves) (list : List Instr) (w : Wave),
    Rests g i (start.wave g i).pc start → Walk program (start.wave g i) list w → w.status = .running → w.outstanding = [] →
    Reaches program g i own start list.length w.pc fun m => (m.wave g i).regs = w.regs

end AMDGPU.Lowering.Rows
