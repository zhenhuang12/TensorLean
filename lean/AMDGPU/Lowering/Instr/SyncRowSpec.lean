import AMDGPU.Lowering.Instr.RendezvousSpec

/-!
A whole `.sync` collective: the rendezvous and, behind its gate, the row at all sites. The groups, the lanes that still have to come
and the masks that PTX refuses are those of `verdict`, which PTX's `group` gives (`tests/amdgpu/PtxFloat.lean`).
-/

namespace AMDGPU.Lowering.Rows

/-- The SGPRs that the gate writes. -/
def gateWrites (regs : MeetingRegs) (t open_ : Nat) : List Nat :=
  gateSregs regs t ++ groupRegs regs.s ++ [regs.entered, regs.entered + 1, open_, open_ + 1, regs.scratch, regs.scratch + 1, execReg, execReg + 1]

/-- The code of a collective at all its sites. The wait is at `pc`, the row follows the gate after its wait states, and it ends at
`stop`. The operands of the sites are not registers that the gate writes. -/
structure SyncRowAt (program : Program) (target : Target) (sites : List SyncSite) (regs : MeetingRegs) (body : List Instr)
    (vregs sregs : List Nat) (t passed open_ pc gate go hold stop : Nat) : Prop where
  rendezvous : RendezvousFits sites regs t passed open_
  gate : RendezvousAt program target sites regs t passed open_ pc gate go hold
  fits : SitesFit (sites.map (·.site regs.c regs.q)) regs.entered regs.scratch vregs (sregs ++ groupRegs regs.s)
  meeting : ∃ row loop top bottom leave, PlacedAt program go (idle Instr.maxStates) row ∧
    Meeting program target (sites.map (·.site regs.c regs.q)) regs.s regs.entered regs.scratch row loop top bottom leave stop regs.c body
  operands : ∀ site ∈ sites, ∀ operand ∈ site.members :: site.words, operand ≠ .vgpr regs.c ∧
    ∀ index : Nat, operand = .scalar (.reg index) → index ∉ gateWrites regs t open_

/-- The lanes of the wave that PTX performs the collective for together with `lane`, in the order of PTX. -/
def performedWith {Op : Type} [DecidableEq Op] (elect : Bool) (state : Fin 64 → LaneAt Op) (lane : Fin 64) : List (Fin 64) :=
  match verdictAt elect state lane with
  | .go found => found.map fun other => ⟨lane.val / 32 * 32 + other.val, by omega⟩
  | _ => []

/-- The rest of the row from the gate on. If PTX lets every lane that waits go, the wave comes to `stop`, and `result` holds for the
groups of PTX and the registers before and after. Else some lane has to wait for a member or has a mask that PTX refuses. The wave
then goes to `hold` with its operands as they were. -/
def Decided {Group : Type} [DecidableEq Group] {waves : Nat} (program : Program) (target : Target) (g : Group) (i : Fin waves) (own : Space → Nat → Prop)
    (sites : List SyncSite) (regs : MeetingRegs) (t passed open_ hold stop : Nat) (elect : Bool)
    (result : (Fin 64 → List (Fin 64)) → Regs → Regs → Prop) (m : Machine Group waves) : Prop :=
  let r := (m.wave g i).regs
  Arrived (gateSites sites regs open_) r → (∃ lane : Fin 64, r.exec[lane] = true) →
    ∀ (Op : Type) [DecidableEq Op] (op : Op) (state : Fin 64 → LaneAt Op), Shows sites passed elect op r state →
      ((∀ lane : Fin 64, r.exec[lane] = true → ∃ found, verdictAt elect state lane = .go found) →
        ∃ (list : List Instr) (final : Regs), Instr.wellSpaced target list = true ∧
          Reaches program g i own m list.length stop (fun m' => (m'.wave g i).regs = final) ∧ final.exec = r.exec ∧
          result (performedWith elect state) r final) ∧
      (¬(∀ lane : Fin 64, r.exec[lane] = true → ∃ found, verdictAt elect state lane = .go found) →
        ∃ (list : List Instr) (final : Regs), Instr.wellSpaced target list = true ∧
          Reaches program g i own m list.length hold (fun m' => (m'.wave g i).regs = final) ∧ final.exec = r.exec ∧
          (∀ index : Nat, index ≠ regs.c → final.vgpr index = r.vgpr index) ∧
          ∀ index : Nat, index ∉ gateWrites regs t open_ → final.sgpr index = r.sgpr index)

/-- `redux.sync` of integers. Every lane gets the result for its PTX group. All steps of other waves are allowed in between. -/
def ReduxExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (target : Target) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (op : Reduction) (signed : Bool) (temp : Scratch) (regs : MeetingRegs) (sites : List SyncSite) (t passed open_ pc gate go hold stop : Nat),
    LoopApart regs.s regs.c temp → temp.Avoids (.vgpr (regs.c + 4)) → temp.Avoids (.vgpr (regs.c + 1)) →
    (∀ site ∈ sites, site.words.length = 1 ∧ site.dst.isSome) →
    SyncRowAt program target sites regs (reduceInstrs op signed temp (regs.c + 4) (.vgpr (regs.c + 1))) ((regs.c + 4) :: temp.vregs) temp.sregs
      t passed open_ pc gate go hold stop →
    (start.wave g i).status = .running → (start.wave g i).pc = pc →
    Reaches program g i own start 1 gate (Decided program target g i own sites regs t passed open_ hold stop false fun groups r final =>
      ∀ value : Fin 64 → Word, (∀ lane site, WaitsAt sites r lane site → ∀ a, site.words = [a] → value lane = r.vsrc lane a) →
        ∀ lane site, WaitsAt sites r lane site → ∀ dst, site.dst = some dst →
          op.result signed ((groups lane).map fun other => (value other).toNat) = some ((final.vgpr dst)[lane]).toNat)

/-- `redux.sync.min|max{.abs}.f32`. A lane has its result if its PTX group has no NaN, whatever the other groups have. PTX has no
result for a group with one. -/
def ReduxFloatExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (target : Target) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (least abs : Bool) (temp : Scratch) (regs : MeetingRegs) (sites : List SyncSite) (t passed open_ pc gate go hold stop : Nat),
    LoopApart regs.s regs.c temp → temp.Avoids (.vgpr (regs.c + 4)) → temp.Avoids (.vgpr (regs.c + 1)) → temp.Avoids (.vgpr (regs.c + 2)) →
    (∀ site ∈ sites, site.words.length = 1 ∧ site.dst.isSome) →
    SyncRowAt program target sites regs (reduceFloat target least abs temp (regs.c + 4) (regs.c + 2) (.vgpr (regs.c + 1)))
      ((regs.c + 4) :: (regs.c + 2) :: temp.vregs) temp.sregs t passed open_ pc gate go hold stop →
    (start.wave g i).status = .running → (start.wave g i).pc = pc →
    Reaches program g i own start 1 gate (Decided program target g i own sites regs t passed open_ hold stop false fun groups r final =>
      ∀ (value : Fin 64 → Word) (values : Fin 64 → WithBot (WithTop ℚ)),
        (∀ lane site, WaitsAt sites r lane site → ∀ a, site.words = [a] → value lane = r.vsrc lane a) →
        ∀ lane site, WaitsAt sites r lane site → ∀ dst, site.dst = some dst →
          (∀ other ∈ groups lane, F32.order (F32.decode (if abs then 0x7fffffff &&& value other else value other)) = some (values other)) →
          F32.order (F32.decode (final.vgpr dst)[lane]) =
            if least then ((groups lane).map values).min? else ((groups lane).map values).max?)

end AMDGPU.Lowering.Rows
