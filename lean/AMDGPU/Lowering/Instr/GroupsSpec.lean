import AMDGPU.Lowering.Instr.CollectiveRowsSpec
import AMDGPU.Lowering.Instr.WalkSpec

/-!
A `.sync` collective whose lanes name different member masks. PTX lets the lanes of a warp that name one
mask act together, independently of the lanes that name another. The rows of `CollectiveRowsSpec` act on
all active lanes of a warp. The loop here runs such a row once for each mask, with `EXEC` reduced to the
lanes that name it.
-/

namespace AMDGPU.Lowering.Rows

/-- Eight SGPRs of the loop from `s` on: the mask of the turn, the lanes of the turn, the lanes still to
serve, and the lanes that entered. -/
def groupRegs (s : Nat) : List Nat := (List.range 8).map (s + ·)

def groupStart (s : Nat) : List Instr :=
  [.smov64 (s + 6) (.reg execReg), .smov64 (s + 4) (.reg execReg)]

/-- One turn. `key` holds the member mask of each lane. The first lane to serve chooses the mask. -/
def groupTurn (s key : Nat) (body : List Instr) : List Instr :=
  [.readfirstlane s key, .vcmp (.u32 .eq) (s + 2) (.vgpr key) (.scalar (.reg s)),
    .smov64 execReg (.reg (s + 2))] ++ body ++
    [.smov64 execReg (.reg (s + 4)), .sop64 .andn2 (s + 4) (.reg execReg) (.reg (s + 2)),
      .smov64 execReg (.reg (s + 4))]

def groupEnd (s : Nat) : List Instr := [.smov64 execReg (.reg (s + 6))]

/-- What a row says about the results `out` of its active lanes. -/
structure RowResult (Out : Type) where
  holds : (Fin 64 → Bool) → (Fin 64 → Out) → Prop
  /-- Only results of active lanes count. -/
  only : ∀ (active : Fin 64 → Bool) (out out' : Fin 64 → Out),
    (∀ lane, active lane = true → out lane = out' lane) → holds active out → holds active out'

/-- `body` gives its active lanes the results, from any registers with the operands in place. -/
structure RowBody {Out : Type} (s key : Nat) (body : List Instr) (vregs sregs : List Nat)
    (operands : Regs → Prop) (out : Regs → Fin 64 → Out) (result : RowResult Out) : Prop where
  run : ∀ r, operands r → (∃ lane : Fin 64, r.exec[lane] = true) → ∃ r', Run body r r' ∧ operands r' ∧
    result.holds (fun lane => r.exec[lane]) (out r') ∧
    (∀ lane : Fin 64, r.exec[lane] = false → out r' lane = out r lane) ∧ Keeps r r' vregs sregs
  key : key ∉ vregs
  /-- The body, the operands and the results do not use the registers of the loop. -/
  control : ∀ index ∈ groupRegs s ++ [execReg, execReg + 1], index ∉ sregs
  operands : ∀ r r', Keeps r r' [] (groupRegs s ++ [execReg, execReg + 1]) → operands r → operands r'
  out : ∀ r r', Keeps r r' [] (groupRegs s ++ [execReg, execReg + 1]) → out r' = out r

/-- The active lanes that name the mask of `lane`. -/
def group (r : Regs) (key : Nat) (lane other : Fin 64) : Bool :=
  r.exec[other] && decide ((r.vgpr key)[other] = (r.vgpr key)[lane])

/-- The loop ends, has its wait states, and gives every group the results of the row for that group
alone. Lanes that were not active keep their results, and `EXEC` is what it was. -/
def GroupLoopExpected : Prop :=
  ∀ {Out : Type} (program : Program) (target : Target) (s key start top bottom stop : Nat)
    (body : List Instr) (vregs sregs : List Nat) (operands : Regs → Prop) (out : Regs → Fin 64 → Out)
    (result : RowResult Out), s + 8 ≤ execReg → RowBody s key body vregs sregs operands out result →
    PlacedAt program start (padded target (groupStart s) ++ idle Instr.maxStates) top →
    LoopAt program top (idle Instr.maxStates ++ padded target (groupTurn s key body) ++ idle Instr.maxStates)
      bottom →
    PlacedAt program bottom (idle Instr.maxStates ++ groupEnd s) stop →
    ∀ w : Wave, w.status = .running → w.pc = start → operands w.regs →
      (∃ lane : Fin 64, w.regs.exec[lane] = true) →
      ∃ (list : List Instr) (r' : Regs), Walk program w list { w with regs := r', pc := stop } ∧
        Instr.wellSpaced target list = true ∧ operands r' ∧ r'.exec = w.regs.exec ∧
        (∀ lane : Fin 64, w.regs.exec[lane] = true → result.holds (group w.regs key lane) (out r')) ∧
        (∀ lane : Fin 64, w.regs.exec[lane] = false → out r' lane = out w.regs lane) ∧
        Keeps w.regs r' vregs (sregs ++ groupRegs s)

/-- When every lane is in the mask that it names and the members of a mask that have not exited name it
too, as PTX requires, the group of a lane is what its mask says. `live` are the lanes of the warp that
have not exited. They all have to arrive. -/
def GroupMembersExpected : Prop :=
  ∀ (r : Regs) (key : Nat) (live : Fin 64 → Bool),
    let mask (lane : Fin 64) : Word := (r.vgpr key)[lane]
    (∀ lane : Fin 64, r.exec[lane] = true → live lane = true ∧ (mask lane).getLsbD (lane.val % 32) = true) →
    (∀ lane other : Fin 64, r.exec[lane] = true → live other = true → lane.val / 32 = other.val / 32 →
      (mask lane).getLsbD (other.val % 32) = true → r.exec[other] = true ∧ mask other = mask lane) →
    ∀ lane other : Fin 64, r.exec[lane] = true → lane.val / 32 = other.val / 32 →
      group r key lane other = (live other && (mask lane).getLsbD (other.val % 32))

/-- The members of a row in one group. -/
def membersOf (active : Fin 64 → Bool) (lane : Fin 64) : List (Fin 64) :=
  (List.finRange 64).filter fun other => active other && decide (other.val / 32 = lane.val / 32)

/-! ### The rows as bodies -/

/-- The loop's registers do not overlap a row's temporaries. -/
def LoopApart (s key : Nat) (t : Scratch) : Prop :=
  (s + 8 ≤ t.s ∨ t.s + 16 ≤ s) ∧ s + 8 ≤ execReg ∧ t.s + 16 ≤ execReg ∧ (key < t.v ∨ t.v + 40 ≤ key)

def pairApart (s low : Nat) : Prop := low + 1 < s ∨ s + 8 ≤ low

def sourceApart (s : Nat) (source : VSrc) : Prop :=
  ∀ index : Nat, source = .scalar (.reg index) → (index < s ∨ s + 8 ≤ index) ∧ index < execReg

/-- `vote.sync.all|any|uni` with several member masks. -/
def VoteGroupsExpected : Prop :=
  ∀ (vote : Vote) (t : Scratch) (s key dst p : Nat) (holds : Fin 64 → Bool), LoopApart s key t →
    t.Apart dst → dst + 1 < execReg → t.Apart p → p + 1 < execReg → (dst + 1 < p ∨ p + 1 < dst) →
    pairApart s dst → pairApart s p →
    RowBody s key (vote.instrs t dst p) t.vregs (dst :: (dst + 1) :: t.sregs)
      (fun r => ∀ lane, r.mask p lane = holds lane) (fun r lane => r.mask dst lane)
      { holds := fun active out => ∀ lane, active lane = true →
          out lane = vote.result ((membersOf active lane).map holds)
        only := fun _ _ _ same given lane on => (same lane on).symm.trans (given lane on) }

/-- `vote.sync.ballot` with several member masks. -/
def BallotGroupsExpected : Prop :=
  ∀ (t : Scratch) (s key dst p : Nat) (holds : Fin 64 → Bool), LoopApart s key t →
    t.Avoids (.vgpr dst) → key ≠ dst → t.Apart p → p + 1 < execReg → pairApart s p →
    RowBody s key (ballotCode t dst p) (dst :: t.vregs) t.sregs
      (fun r => ∀ lane, r.mask p lane = holds lane) (fun r lane => (r.vgpr dst)[lane])
      { holds := fun active out => ∀ lane, active lane = true → (out lane).toNat =
          (membersOf active lane).foldl
            (fun bits other => if holds other then bits ||| 2 ^ (other.val % 32) else bits) 0
        only := fun _ _ _ same given lane on => (same lane on) ▸ given lane on }

/-- `elect.sync` with several member masks. Each group has a leader of its own. -/
def ElectGroupsExpected : Prop :=
  ∀ (t : Scratch) (s key dst p : Nat), LoopApart s key t → t.Avoids (.vgpr dst) → key ≠ dst →
    t.Apart p → p + 1 < execReg → pairApart s p →
    RowBody s key (electInstrs t dst p) (dst :: t.vregs) (p :: (p + 1) :: t.sregs)
      (fun _ => True) (fun r lane => ((r.vgpr dst)[lane], r.mask p lane))
      { holds := fun active out => ∀ lane, active lane = true →
          (∃ other ∈ membersOf active lane, other.val % 32 = (out lane).1.toNat) ∧
          (∀ other ∈ membersOf active lane, (out other).1 = (out lane).1) ∧
          (out lane).2 = decide (lane.val % 32 = (out lane).1.toNat)
        only := by
          intro active out out' same given lane on
          have member : ∀ other ∈ membersOf active lane, active other = true := fun other inside => by
            have both := (List.mem_filter.mp inside).2
            rw [Bool.and_eq_true] at both
            exact both.1
          rw [← same lane on]
          exact ⟨(given lane on).1, fun other inside =>
            (same other (member other inside)) ▸ (given lane on).2.1 other inside, (given lane on).2.2⟩ }

/-- `redux.sync` of integers with several member masks. -/
def ReduceGroupsExpected : Prop :=
  ∀ (op : Reduction) (signed : Bool) (t : Scratch) (s key dst : Nat) (a : VSrc) (value : Fin 64 → Word),
    LoopApart s key t → t.Avoids (.vgpr dst) → key ≠ dst → t.Avoids a → a ≠ .vgpr dst → sourceApart s a →
    RowBody s key (reduceInstrs op signed t dst a) (dst :: t.vregs) t.sregs
      (fun r => ∀ lane, r.vsrc lane a = value lane) (fun r lane => (r.vgpr dst)[lane])
      { holds := fun active out => ∀ lane, active lane = true →
          op.result signed ((membersOf active lane).map fun other => (value other).toNat) =
            some (out lane).toNat
        only := fun _ _ _ same given lane on => (same lane on) ▸ given lane on }

/-- `redux.sync.min|max{.abs}.f32` with several member masks. NaN is undefined in PTX. -/
def ReduceFloatGroupsExpected : Prop :=
  ∀ (target : Target) (least abs : Bool) (t : Scratch) (s key dst temp : Nat) (a : VSrc) (value : Fin 64 → Word),
    LoopApart s key t → t.Avoids (.vgpr dst) → t.Avoids (.vgpr temp) → temp ≠ dst → key ≠ dst → key ≠ temp →
    t.Avoids a → a ≠ .vgpr dst → a ≠ .vgpr temp → sourceApart s a →
    RowBody s key (reduceFloat target least abs t dst temp a) (dst :: temp :: t.vregs) t.sregs
      (fun r => ∀ lane, r.vsrc lane a = value lane) (fun r lane => (r.vgpr dst)[lane])
      { holds := fun active out => ∀ lane, active lane = true → ∀ values : Fin 64 → WithBot (WithTop ℚ),
          (∀ other ∈ membersOf active lane, F32.order (F32.decode
            (if abs then 0x7fffffff &&& value other else value other)) = some (values other)) →
          F32.order (F32.decode (out lane)) =
            if least then ((membersOf active lane).map values).min? else ((membersOf active lane).map values).max?
        only := fun _ _ _ same given lane on => (same lane on) ▸ given lane on }

/-- `shfl.sync` with several member masks. -/
def ShuffleGroupsExpected : Prop :=
  ∀ (mode : Shuffle) (t : Scratch) (s key dst p : Nat) (a b c : VSrc) (value distance bound : Fin 64 → Word),
    LoopApart s key t → t.Avoids (.vgpr dst) → key ≠ dst → t.Apart p → p + 1 < execReg → pairApart s p →
    (∀ source ∈ [a, b, c], t.Avoids source ∧ source ≠ .vgpr dst ∧ sourceApart s source ∧
      source ≠ .scalar (.reg p) ∧ source ≠ .scalar (.reg (p + 1))) →
    RowBody s key (mode.instrs t dst p a b c) (dst :: t.vregs) (p :: (p + 1) :: t.sregs)
      (fun r => ∀ lane, r.vsrc lane a = value lane ∧ r.vsrc lane b = distance lane ∧ r.vsrc lane c = bound lane)
      (fun r lane => ((r.vgpr dst)[lane], r.mask p lane))
      { holds := fun active out => ∀ lane, active lane = true →
          let result := mode.source (lane.val % 32) (distance lane).toNat (bound lane).toNat
          (out lane).2 = result.2 ∧
            ∀ other ∈ membersOf active lane, other.val % 32 = result.1 → (out lane).1 = value other
        only := fun _ _ _ same given lane on => (same lane on) ▸ given lane on }

end AMDGPU.Lowering.Rows
