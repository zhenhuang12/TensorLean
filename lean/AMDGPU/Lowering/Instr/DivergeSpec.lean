import AMDGPU.Lowering.Instr.ControlRowsSpec
import AMDGPU.Lowering.Instr.WalkSpec

/-!
A branch on which the lanes of a wave disagree, the point where they meet again, and `ret` or `exit` of
some lanes. A pair `live` holds the lanes that have not ended. The statements name the registers at the
ends of the two sides, so a side may contain any instructions.
-/

namespace AMDGPU.Lowering.Rows

/-- After both sides: the lanes that entered and have not ended. -/
def rejoin (saved live : Nat) : List Instr := [.sand64 execReg (.reg saved) (.reg live)]

/-- The active lanes with the predicate `p` end. `temp` is a free pair. With `p = execReg` all active lanes end. -/
def endLanes (temp live p : Nat) : List Instr :=
  [.sand64 temp (.reg p) (.reg execReg), .sop64 .andn2 execReg (.reg execReg) (.reg temp),
    .sop64 .andn2 live (.reg live) (.reg temp)]

/-- What a side keeps for the code after it. -/
def SideKeeps (saved p : Nat) (r r' : Regs) : Prop :=
  ∀ lane : Fin 64, r'.mask saved lane = r.mask saved lane ∧ r'.mask p lane = r.mask p lane

/-- A side changes registers of its active lanes only. -/
def OwnLanes (active : Fin 64 → Bool) (r r' : Regs) : Prop :=
  ∀ (lane : Fin 64) (index : Nat), active lane = false → (r'.vgpr index)[lane] = (r.vgpr index)[lane]

/-- `@p bra` with lanes that disagree, up to the common successor. `r₁` to `r₂` is the side of the lanes
with the predicate, `r₃` to `r₄` the other side. Each lane runs its own side, a lane that ended on
its side does not come back, and every other lane that entered is active after the join. A lane keeps
through the other side what its own side gave it. -/
def DivergeExpected : Prop :=
  ∀ (saved p live : Nat) (r : Regs), saved + 1 < execReg → p + 1 < execReg → live + 1 < execReg →
    (p + 1 < saved ∨ saved + 1 < p) → (live + 1 < saved ∨ saved + 1 < live) →
    ∃ r₁, Run (guardLanes saved p true) r r₁ ∧
      (∀ lane : Fin 64, r₁.exec[lane] = (r.exec[lane] && r.mask p lane)) ∧
      ∀ r₂, SideKeeps saved p r₁ r₂ →
        ∃ r₃, Run (guardLanes saved p false) r₂ r₃ ∧
          (∀ lane : Fin 64, r₃.exec[lane] = (r.exec[lane] && !r.mask p lane)) ∧
          ∀ r₄, SideKeeps saved p r₃ r₄ →
            ∃ r₅, Run (rejoin saved live) r₄ r₅ ∧
              (∀ lane : Fin 64, r₅.exec[lane] = (r.exec[lane] && r₄.mask live lane)) ∧
              Keeps r₄ r₅ [] [execReg, execReg + 1] ∧
              (OwnLanes (fun lane => r₁.exec[lane]) r₁ r₂ → OwnLanes (fun lane => r₃.exec[lane]) r₃ r₄ →
                ∀ (lane : Fin 64) (index : Nat), (r₅.vgpr index)[lane] =
                  if r.exec[lane] then
                    if r.mask p lane then (r₂.vgpr index)[lane] else (r₄.vgpr index)[lane]
                  else (r.vgpr index)[lane])

/-- `@p ret` and `@p exit`: the lanes with the predicate leave `EXEC` and `live`, and no other lane does. `SCC` says whether a lane of the wave has not ended.
`EXEC` may be empty before that, because the lanes of another side wait. `ReturnRowExpected` has the branch to `s_endpgm`. -/
def EndLanesExpected : Prop :=
  ∀ (temp live p : Nat) (r : Regs), temp + 1 < execReg → live + 1 < execReg →
    (temp + 1 < live ∨ live + 1 < temp) →
    ∃ r', Run (endLanes temp live p) r r' ∧
      (∀ lane : Fin 64, r'.exec[lane] = (r.exec[lane] && !r.mask p lane)) ∧
      (∀ lane : Fin 64, r'.mask live lane = (r.mask live lane && !(r.exec[lane] && r.mask p lane))) ∧
      (r'.scc = true ↔ ∃ lane : Fin 64, r'.mask live lane = true) ∧
      Keeps r r' [] [temp, temp + 1, live, live + 1, execReg, execReg + 1]

end AMDGPU.Lowering.Rows
