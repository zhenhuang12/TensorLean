import AMDGPU.Lowering.Instr.ControlRowsSpec
import AMDGPU.Lowering.Instr.WalkSpec

/-!
`@p bra` back to the top of a loop, and `@p trap`, for lanes that disagree. In PTX every lane runs the loop on
its own and may leave it in another turn. The wave runs the body for the lanes that are still in the loop.
-/

namespace AMDGPU.Lowering.Rows

/-- A body with its predicate `p`, for each lane. `state` is what a lane has, `step` one turn of a lane, and
`again` the predicate that the lane computes for `@p bra`. The body changes active lanes only. -/
structure LaneBody {State : Type} (saved p : Nat) (body : List Instr) (vregs sregs : List Nat) (valid : Regs → Prop)
    (state : Regs → Fin 64 → State) (step : State → State) (again : State → Bool) : Prop where
  run : ∀ r, valid r → ∃ r', Run body r r' ∧ valid r' ∧
    (∀ lane : Fin 64, state r' lane = if r.exec[lane] then step (state r lane) else state r lane) ∧
    (∀ lane : Fin 64, r.exec[lane] = true → r'.mask p lane = again (state r' lane)) ∧ Keeps r r' vregs sregs
  /-- The loop has `saved` and `EXEC` for itself. -/
  control : ∀ index ∈ [saved, saved + 1, execReg, execReg + 1], index ∉ sregs
  same : ∀ r r', Keeps r r' [] [saved, saved + 1, execReg, execReg + 1] → valid r → valid r' ∧ state r' = state r

/-- A lane leaves the loop with its turn `turns`. The predicate is tested at the end of a turn. -/
def LeavesAfter {State : Type} (step : State → State) (again : State → Bool) (first : State) (turns : Nat) : Prop :=
  0 < turns ∧ again (step^[turns] first) = false ∧ ∀ before, 0 < before → before < turns → again (step^[before] first) = true

/-- `L: body; @p bra L`. The loop ends when every active lane leaves it in some turn. Each has then done exactly
its own turns, the other lanes none, and all lanes that entered are active again. -/
def GuardedLoopExpected : Prop :=
  ∀ {State : Type} (program : Program) (target : Target) (saved p start top bottom stop : Nat) (body : List Instr)
    (vregs sregs : List Nat) (valid : Regs → Prop) (state : Regs → Fin 64 → State) (step : State → State)
    (again : State → Bool), saved + 1 < execReg →
    LaneBody saved p body vregs sregs valid state step again →
    PlacedAt program start (padded target [.smov64 saved (.reg execReg)] ++ idle Instr.maxStates) top →
    LoopAt program top (idle Instr.maxStates ++ padded target (body ++ [.sand64 execReg (.reg execReg) (.reg p)]) ++
      idle Instr.maxStates) bottom →
    PlacedAt program bottom (idle Instr.maxStates ++ [.smov64 execReg (.reg saved)]) stop →
    ∀ w : Wave, w.status = .running → w.pc = start → valid w.regs →
      (∀ lane : Fin 64, w.regs.exec[lane] = true → ∃ turns, LeavesAfter step again (state w.regs lane) turns) →
      ∃ (list : List Instr) (r' : Regs), Walk program w list { w with regs := r', pc := stop } ∧
        Instr.wellSpaced target list = true ∧ valid r' ∧ r'.exec = w.regs.exec ∧
        (∀ lane : Fin 64, w.regs.exec[lane] = true → ∀ turns, LeavesAfter step again (state w.regs lane) turns →
          state r' lane = step^[turns] (state w.regs lane)) ∧
        (∀ lane : Fin 64, w.regs.exec[lane] = false → state r' lane = state w.regs lane) ∧
        Keeps w.regs r' vregs (sregs ++ [saved, saved + 1])

/-- `@p trap`: `s_trap` behind a branch that skips it when no active lane has the predicate. -/
def guardedTrap (temp p id : Nat) (skip : Int) : List Instr :=
  [.sand64 temp (.reg p) (.reg execReg), .cbranch .scc0 skip, .trap id]

/-- The kernel aborts exactly when an active lane has the predicate. Otherwise the wave goes on behind the trap
with its registers. -/
def GuardedTrapExpected : Prop :=
  ∀ (program : Program) (access : Access) (temp p id start size size' size'' : Nat) (skip : Int),
    program start = some (.sand64 temp (.reg p) (.reg execReg), size) →
    program (start + size) = some (.cbranch .scc0 skip, size') →
    program (start + size + size') = some (.trap id, size'') →
    ((start + size + size' : Nat) + skip).toNat = start + size + size' + size'' →
    ∀ w : Wave, w.status = .running → w.pc = start →
      ∃ (r' : Regs), Keeps w.regs r' [] [temp, temp + 1] ∧
        let guards := [Instr.sand64 temp (.reg p) (.reg execReg), .cbranch .scc0 skip]
        ((∃ lane : Fin 64, w.regs.exec[lane] = true ∧ w.regs.mask p lane = true) →
          ∃ w', Walk program w guards w' ∧ w' = { w with regs := r', pc := start + size + size' } ∧
            w'.Faulty program access ∧ ∀ w'', ¬Machine.Issue program w' w'') ∧
        ((∀ lane : Fin 64, w.regs.exec[lane] = true → w.regs.mask p lane = false) →
          Walk program w guards { w with regs := r', pc := start + size + size' + size'' })

end AMDGPU.Lowering.Rows
