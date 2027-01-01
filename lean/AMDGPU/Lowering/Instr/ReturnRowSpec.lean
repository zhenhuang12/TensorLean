import AMDGPU.Lowering.Instr.AmongSpec
import AMDGPU.Lowering.Instr.DivergeSpec
import AMDGPU.Lowering.Instr.SpacedSpec

/-!
`ret` and `exit` as a whole row, with the branch to `s_endpgm`. In PTX each lane that returns has ended, and the others go on. The pair `live` has the lanes that
have not ended. When all active lanes end, other lanes may still wait for their side of a branch. So the wave ends exactly when `live` is empty, and else it goes on
to the next side, with an empty `EXEC` if need be.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- The instructions before the branch. -/
def returnCode (target : Target) (temp live p : Nat) : List Instr := padded target (endLanes temp live p) ++ idle Instr.maxStates

/-- The row is placed from `pc` to `stop`. Its branch goes to an `s_endpgm` at `finish`. -/
def ReturnAt (program : Program) (target : Target) (temp live p pc stop finish : Nat) : Prop :=
  ∃ branch offset size last, PlacedAt program pc (returnCode target temp live p) branch ∧ program branch = some (.cbranch .scc0 offset, size) ∧
    branch + size = stop ∧ ((stop : Nat) + offset).toNat = finish ∧ program finish = some (.endpgm, last)

/-- The lane has not ended after `@p ret`. -/
def Stays (live p : Nat) (r : Regs) (lane : Fin 64) : Bool := r.mask live lane && !(r.exec[lane] && r.mask p lane)

/-- `@p ret`, and `ret` with `p = execReg`. The wave begins with nothing outstanding. If a lane stays, active or not, it comes to the code behind the row. If no lane
stays, it comes to `s_endpgm`, where its next instruction ends it and nothing else. All steps of other waves are allowed in between. -/
def ReturnRowExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (target : Target) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (temp live p pc stop finish : Nat), ReturnAt program target temp live p pc stop finish → temp + 1 < execReg → live + 1 < execReg →
    (temp + 1 < live ∨ live + 1 < temp) → Rests g i pc start →
    let r := (start.wave g i).regs
    let after (m : Machine Group waves) : Prop :=
      let r' := (m.wave g i).regs
      (∀ lane : Fin 64, r'.exec[lane] = (r.exec[lane] && !r.mask p lane)) ∧ (∀ lane : Fin 64, r'.mask live lane = Stays live p r lane) ∧
        Keeps r r' [] [temp, temp + 1, live, live + 1, execReg, execReg + 1]
    Instr.wellSpaced target (returnCode target temp live p) = true ∧
    ((∃ lane, Stays live p r lane = true) → Reaches program g i own start ((returnCode target temp live p).length + 1) stop after) ∧
    ((∀ lane, Stays live p r lane = false) → Reaches program g i own start ((returnCode target temp live p).length + 1) finish fun m => after m ∧
      ∀ w, Machine.Issue program (m.wave g i) w ↔ w = { m.wave g i with status := .done })

/-- The instructions that start the side of the lanes with `p`, or the other side. -/
def sideCode (target : Target) (saved p : Nat) (jump : Bool) : List Instr := padded target (guardLanes saved p jump) ++ idle Instr.maxStates

/-- `@p bra` to a side on which the lanes with `q` return, and then the other side. Every lane that enters has not ended.
If some lane of the wave stays, the wave comes to the other side with exactly the lanes that entered without `p`, all of them live, although `EXEC` may have been
empty before. They have their registers from before the branch. Where the sides meet, `rejoin` makes those lanes active that entered and have not returned. If no lane
stays, the wave comes to `s_endpgm`. -/
def ReturnOnSideExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (target : Target) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (saved temp live p q pc side behind other finish : Nat), PlacedAt program pc (sideCode target saved p true) side →
    ReturnAt program target temp live q side behind finish → PlacedAt program behind (sideCode target saved p false) other →
    saved + 1 < execReg → temp + 1 < execReg → live + 1 < execReg → p + 1 < execReg → q + 1 < execReg →
    (temp + 1 < live ∨ live + 1 < temp) → (temp + 1 < saved ∨ saved + 1 < temp) → (temp + 1 < p ∨ p + 1 < temp) →
    (live + 1 < saved ∨ saved + 1 < live) → (live + 1 < p ∨ p + 1 < live) → (p + 1 < saved ∨ saved + 1 < p) → (q + 1 < saved ∨ saved + 1 < q) →
    Rests g i pc start →
    let r := (start.wave g i).regs
    let returns (lane : Fin 64) : Bool := r.exec[lane] && r.mask p lane && r.mask q lane
    (∀ lane : Fin 64, r.exec[lane] = true → r.mask live lane = true) →
    ((∃ lane, (r.mask live lane && !returns lane) = true) → ∃ count, Reaches program g i own start count other fun m =>
      let r' := (m.wave g i).regs
      (∀ lane : Fin 64, r'.exec[lane] = (r.exec[lane] && !r.mask p lane)) ∧ (∀ lane : Fin 64, r'.exec[lane] = true → r'.mask live lane = true) ∧
        (∀ lane : Fin 64, r'.mask live lane = (r.mask live lane && !returns lane)) ∧ r'.vgpr = r.vgpr ∧
        ∃ joined, Run (rejoin saved live) r' joined ∧ ∀ lane : Fin 64, joined.exec[lane] = (r.exec[lane] && !returns lane)) ∧
    ((∀ lane, (r.mask live lane && !returns lane) = false) → ∃ count, Reaches program g i own start count finish fun m =>
      ∀ w, Machine.Issue program (m.wave g i) w ↔ w = { m.wave g i with status := .done })

end AMDGPU.Lowering.Rows
