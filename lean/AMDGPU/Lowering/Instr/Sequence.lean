import AMDGPU.Semantics.Machine

/-!
Straight-line instruction sequences. `Run` follows `Instr.effect` on one wave. `Run.reachable` turns
such a run into steps of the interleaved machine, with every other wave and all memory untouched.
-/

namespace AMDGPU.Lowering.Rows

/-- `code` only writes registers and takes `r` to `r'`, wherever it is placed. -/
inductive Run : List Instr → Regs → Regs → Prop where
  | nil (r : Regs) : Run [] r r
  | cons {instr code r r' writes} (effect : ∀ next, instr.effect r next = .regs writes next)
      (rest : Run code (r.setAll writes) r') : Run (instr :: code) r r'

/-- Active lanes of `dst` hold `value`. Inactive lanes keep what they held. -/
def Writes (r r' : Regs) (dst : VReg) (value : Fin 64 → Word) : Prop :=
  ∀ lane : Fin 64, (r'.vgpr dst)[lane] = if r.exec[lane] then value lane else (r.vgpr dst)[lane]

/-- Registers outside the two lists are unchanged. -/
def Keeps (r r' : Regs) (vregs sregs : List Nat) : Prop :=
  (∀ index : Nat, index ∉ vregs → r'.vgpr index = r.vgpr index) ∧
  (∀ index : Nat, index ∉ sregs → r'.sgpr index = r.sgpr index)

/-- `code` occupies the program from `pc` up to `stop`. -/
inductive PlacedAt (program : Program) : Nat → List Instr → Nat → Prop where
  | nil (pc : Nat) : PlacedAt program pc [] pc
  | cons {pc instr size code stop} (fetch : program pc = some (instr, size))
      (rest : PlacedAt program (pc + size) code stop) : PlacedAt program pc (instr :: code) stop

theorem Run.append {first second : List Instr} {r r' r'' : Regs} (left : Run first r r')
    (right : Run second r' r'') : Run (first ++ second) r r'' := by
  induction left with
  | nil => exact right
  | cons effect _ ih => exact .cons effect (ih right)

section Machine

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem setWave_setWave (m : Machine Group waves) (g : Group) (i : Fin waves) (a b : Wave) :
    (m.setWave g i a).setWave g i b = m.setWave g i b := by
  simp [Machine.setWave]

theorem setWave_wave (m : Machine Group waves) (g : Group) (i : Fin waves) (w : Wave) :
    (m.setWave g i w).wave g i = w := by
  simp [Machine.setWave]

theorem setWave_self (m : Machine Group waves) (g : Group) (i : Fin waves) :
    m.setWave g i (m.wave g i) = m := by
  simp [Machine.setWave]

/-- A run is executed by its wave in any reachable state, whatever is outstanding. -/
theorem Run.reachable {program : Program} {start : Machine Group waves} {code : List Instr}
    {r r' : Regs} (run : Run code r r') (g : Group) (i : Fin waves) {pc stop : Nat}
    (placed : PlacedAt program pc code stop) :
    ∀ (m : Machine Group waves), start.Reachable program m → (m.wave g i).status = .running →
      (m.wave g i).pc = pc → (m.wave g i).regs = r →
      start.Reachable program (m.setWave g i { m.wave g i with regs := r', pc := stop }) := by
  induction run generalizing pc with
  | nil r =>
    rintro m reachable - rfl rfl
    cases placed
    have same : m.setWave g i (m.wave g i) = m := setWave_self m g i
    exact same.symm ▸ reachable
  | cons effect _ ih =>
    rintro m reachable running rfl rfl
    cases placed with
    | cons fetch rest =>
      have step := Machine.Step.issue g i (Machine.Issue.regs running fetch (effect _))
      have result := ih rest _ (reachable.step step) (by simpa [setWave_wave] using running)
        (by simp [setWave_wave]) (by simp [setWave_wave])
      simpa [setWave_wave, setWave_setWave] using result

end Machine

/-! ### Reading registers after writes -/

@[simp] theorem setAll_nil (r : Regs) : r.setAll [] = r := rfl

@[simp] theorem setAll_cons (r : Regs) (write : RegWrite) (writes : List RegWrite) :
    r.setAll (write :: writes) = (r.set write).setAll writes := rfl

@[simp] theorem vgpr_set_v (r : Regs) (dst index : VReg) (mask : Lanes Bool) (value : Lanes Word) :
    (r.set (.v dst mask value)).vgpr index =
      if index = dst then mergeLanes mask value (r.vgpr dst) else r.vgpr index := by
  simp [Regs.set, Function.update_apply]

@[simp] theorem sgpr_set_v (r : Regs) (dst : VReg) (mask : Lanes Bool) (value : Lanes Word) :
    (r.set (.v dst mask value)).sgpr = r.sgpr := rfl

@[simp] theorem vgpr_set_s (r : Regs) (dst : SReg) (value : Word) :
    (r.set (.s dst value)).vgpr = r.vgpr := rfl

@[simp] theorem sgpr_set_s (r : Regs) (dst index : SReg) (value : Word) :
    (r.set (.s dst value)).sgpr index = if index = dst then value else r.sgpr index := by
  simp [Regs.set, Function.update_apply]

@[simp] theorem vgpr_set_scc (r : Regs) (value : Bool) : (r.set (.scc value)).vgpr = r.vgpr := rfl

@[simp] theorem sgpr_set_scc (r : Regs) (value : Bool) : (r.set (.scc value)).sgpr = r.sgpr := rfl

@[simp] theorem scc_set_scc (r : Regs) (value : Bool) : (r.set (.scc value)).scc = value := rfl

@[simp] theorem scc_set_s (r : Regs) (dst : SReg) (value : Word) :
    (r.set (.s dst value)).scc = r.scc := rfl

@[simp] theorem scc_set_v (r : Regs) (dst : VReg) (mask : Lanes Bool) (value : Lanes Word) :
    (r.set (.v dst mask value)).scc = r.scc := rfl

@[simp] theorem exec_set_v (r : Regs) (dst : VReg) (mask : Lanes Bool) (value : Lanes Word) :
    (r.set (.v dst mask value)).exec = r.exec := rfl

@[simp] theorem exec_set_scc (r : Regs) (value : Bool) : (r.set (.scc value)).exec = r.exec := rfl

/-- Stated for a natural index, the form `simp` gives lane accesses. -/
@[simp] theorem mergeLanes_get (mask : Lanes Bool) (value old : Lanes Word) (lane : Nat)
    (bound : lane < 64) : (mergeLanes mask value old)[lane] =
      if mask[lane] then value[lane] else old[lane] := by
  simp [mergeLanes]

theorem writeS64_pair (value : BitVec 64) :
    value.extractLsb' 32 32 ++ value.extractLsb' 0 32 = value := by
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  split
  · simp [BitVec.getLsbD_eq_getElem hi]
  · rw [show 32 + (i - 32) = i by omega, BitVec.getLsbD_eq_getElem hi]

@[simp] theorem pair_setAll_writeS64 (r : Regs) (dst : SReg) (value : BitVec 64) :
    (r.setAll (writeS64 dst value)).pair dst = value := by
  simp [writeS64, Regs.pair, writeS64_pair]

theorem run_single {instr : Instr} {r : Regs} {writes : List RegWrite}
    (effect : ∀ next, instr.effect r next = .regs writes next) : Run [instr] r (r.setAll writes) :=
  .cons effect (.nil _)

end AMDGPU.Lowering.Rows
