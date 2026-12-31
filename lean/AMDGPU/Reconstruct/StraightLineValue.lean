import AMDGPU.Reconstruct.StraightLine
import AMDGPU.Reconstruct.Commute

/-!
Register values along a straight-line program. A register is described by the instruction that
last wrote it, found by evaluating the instruction list. The state itself is never expanded.

`straight_line [facts]` rewrites a register read at step `n` to the point just after its last
write, uses `facts` stated at that point, and otherwise replaces the read by the value the writing
instruction computes. All instructions must run with a full `EXEC`.
-/

namespace AMDGPU

/-- Register reads at one point, with the memory a load would see. -/
structure Reads where
  s : SReg → Word
  /-- A scalar pair, named by its low register. -/
  q : SReg → BitVec 64
  c : Bool
  v : VReg → Fin 64 → Word
  memory : Space → Memory

namespace Reads

variable (R : Reads)

def ssrc : SSrc → Word
  | .reg index => R.s index
  | .lit value => value

def ssrc64 : SSrc64 → BitVec 64
  | .reg low => R.q low
  | .lit value => value

def vsrc (lane : Fin 64) : VSrc → Word
  | .vgpr index => R.v index lane
  | .scalar source => R.ssrc source

def fsrc (target : Target) (lane : Fin 64) (source : FSrc) : Word :=
  if source.negative then F32.negate target (R.vsrc lane source.source) else R.vsrc lane source.source

def buffer? (resource : SReg) : Option Buffer :=
  if (R.s (resource + 1)).extractLsb' 16 16 = 0 ∧ rawFormat (R.s (resource + 3)) = true then
    some ⟨((R.s (resource + 1)).extractLsb' 0 16 ++ R.s resource).toNat,
      (R.s (resource + 2)).toNat⟩
  else none

end Reads

namespace Instr

/-- Vector registers an instruction writes, including loaded ones. -/
def definedV : Instr → List VReg
  | .vop1 _ dst _ | .vop2 _ dst _ _ | .vop3 _ dst _ _ _ | .vcndmask dst _ _ _ | .movDpp dst _ _
  | .fop2 _ _ dst _ _ | .addDpp _ dst _ _ _ => [dst]
  | .pk2 _ _ dst _ _ | .pkFma _ dst _ _ _ => [dst, dst + 1]
  | instr => instr.loadedV

/-- Scalar registers an instruction writes, including loaded ones. -/
def definedS : Instr → List SReg
  | .smov dst _ | .sop2 _ dst _ _ | .readfirstlane dst _ => [dst]
  | .smov64 dst _ | .sand64 dst _ _ | .scselect64 dst _ _ | .vcmpGtI32 dst _ _ => [dst, dst + 1]
  | instr => instr.loadedS

def definesScc : Instr → Bool
  | .sop2 .. | .sand64 .. | .scmpEqU32 .. => true
  | _ => false

/-- The value of a 64-bit scalar result. -/
def pairValue (R : Reads) : Instr → BitVec 64
  | .smov64 _ src => R.ssrc64 src
  | .sand64 _ a b => R.ssrc64 a &&& R.ssrc64 b
  | .scselect64 _ a b => if R.c then R.ssrc64 a else R.ssrc64 b
  | .vcmpGtI32 _ a b => BitVec.ofFnLE fun lane : Fin 64 => (R.vsrc lane b).slt (R.vsrc lane a)
  | _ => 0

/-- The pair an instruction writes as one value. -/
def definedPair : Instr → Option SReg
  | .smov64 dst _ | .sand64 dst _ _ | .scselect64 dst _ _ | .vcmpGtI32 dst _ _ => some dst
  | _ => none

def scalarValue (R : Reads) (instr : Instr) (reg : SReg) : Word :=
  match instr with
  | .smov _ src => R.ssrc src
  | .sop2 op _ a b => op.eval (R.ssrc a) (R.ssrc b)
  | .readfirstlane _ src => R.v src 0
  | .sload _ dst base offset =>
    (R.memory .global).read ((R.q base).toNat + offset + 4 * (reg - dst))
  | .smov64 dst _ | .sand64 dst _ _ | .scselect64 dst _ _ | .vcmpGtI32 dst _ _ =>
    if reg = dst then (instr.pairValue R).extractLsb' 0 32
    else (instr.pairValue R).extractLsb' 32 32
  | _ => 0

def sccValue (R : Reads) : Instr → Bool
  | .sop2 op _ a b => op.carry (R.ssrc a) (R.ssrc b) R.c
  | .sand64 _ a b => R.ssrc64 a &&& R.ssrc64 b != 0
  | .scmpEqU32 a b => R.ssrc a == R.ssrc b
  | _ => R.c

/-- The operand of a DPP instruction under a full `EXEC`. -/
def _root_.AMDGPU.Reads.fetch (R : Reads) (select : Dpp) (src : VReg) (lane : Fin 64) : Word :=
  if select.inRange lane then R.v src (select.source lane) else 0

/-- The value of one lane of a vector result under a full `EXEC`. -/
def laneValue (R : Reads) (instr : Instr) (reg : VReg) (lane : Fin 64) : Word :=
  match instr with
  | .vop1 op _ a => op.eval (R.vsrc lane a)
  | .vop2 op _ a b => op.eval (R.vsrc lane a) (R.vsrc lane b)
  | .vop3 op _ a b c => op.eval (R.vsrc lane a) (R.vsrc lane b) (R.vsrc lane c)
  | .vcndmask _ a b mask => if (R.q mask).getLsbD lane then R.vsrc lane b else R.vsrc lane a
  | .movDpp _ src select => R.fetch select src lane
  | .fop2 target op _ a b => op.eval target (R.fsrc target lane a) (R.fsrc target lane b)
  | .addDpp target _ a b select => F32.add target (R.fetch select a lane) (R.v b lane)
  | .pk2 target op dst a b =>
    if reg = dst then op.eval target (R.v a lane) (R.v b lane)
    else op.eval target (R.v (a + 1) lane) (R.v (b + 1) lane)
  | .pkFma target dst a b c =>
    if reg = dst then F32.fma target (R.v a lane) (R.v b lane) (R.v c lane)
    else F32.fma target (R.v (a + 1) lane) (R.v (b + 1) lane) (R.v (c + 1) lane)
  | .bufferLoad _ dst addr resource offset =>
    match R.buffer? resource with
    | some buffer =>
      ((buffer.address? ((R.v addr lane).toNat + offset + 4 * (reg - dst))).map
        (R.memory .global).read).getD 0
    | none => R.v reg lane
  | .dsRead32 _ addr offset => (R.memory .lds).read ((R.v addr lane).toNat + offset)
  | _ => 0

end Instr

/-- What an instruction can read in a state. -/
def Regs.reads (r : Regs) (memory : Space → Memory) : Reads where
  s := r.sgpr
  q := r.pair
  c := r.scc
  v reg lane := (r.vgpr reg)[lane]
  memory := memory

namespace Regs

variable (r : Regs) (memory : Space → Memory)

theorem reads_ssrc (source : SSrc) : (r.reads memory).ssrc source = r.ssrc source := by
  cases source <;> rfl

theorem reads_ssrc64 (source : SSrc64) : (r.reads memory).ssrc64 source = r.ssrc64 source := by
  cases source <;> rfl

theorem reads_vsrc (lane : Fin 64) (source : VSrc) :
    (r.reads memory).vsrc lane source = r.vsrc lane source := by
  cases source with
  | vgpr => rfl
  | scalar source => exact reads_ssrc r memory source

theorem reads_fsrc (target : Target) (lane : Fin 64) (source : FSrc) :
    (r.reads memory).fsrc target lane source = r.fsrc target lane source := by
  simp only [Reads.fsrc, Regs.fsrc, reads_vsrc]

theorem reads_scc : (r.reads memory).c = r.scc := rfl
theorem reads_lane (reg : VReg) (lane : Fin 64) :
    (r.reads memory).v reg lane = (r.vgpr reg)[lane] := rfl
theorem reads_memory : (r.reads memory).memory = memory := rfl

theorem reads_buffer (resource : SReg) :
    (r.reads memory).buffer? resource = r.buffer? resource := rfl

def Full : Prop := r.pair execReg = BitVec.allOnes 64

variable {r}

theorem Full.exec (full : r.Full) (lane : Fin 64) : r.exec[lane] = true := by
  have := lane.isLt
  simp only [Regs.exec, show r.pair execReg = _ from full, Fin.getElem_fin, Vector.getElem_ofFn]
  exact BitVec.getLsbD_allOnes.trans (decide_eq_true this)

theorem Full.fetch (full : r.Full) (select : Dpp) (src : VReg) (lane : Fin 64) :
    (r.reads memory).fetch select src lane = r.fetch select src lane := by
  simp only [Reads.fetch, Regs.fetch, full.exec, Bool.and_true, reads_lane]

theorem mergeLanes_full (full : r.Full) (value old : Lanes Word) (lane : Fin 64) :
    (mergeLanes r.exec value old)[lane] = value[lane] := by
  have := full.exec lane
  simp_all [mergeLanes]

theorem set_v_self (dst : VReg) (mask value) :
    (r.set (.v dst mask value)).vgpr dst = mergeLanes mask value (r.vgpr dst) := by
  simp [set]

theorem pair_writeS64 (dst : SReg) (value : BitVec 64) (rest : List RegWrite)
    (clear : ∀ index value, .s index value ∉ rest) :
    (r.setAll (writeS64 dst value ++ rest)).pair dst = value := by
  have (index : SReg) : ((r.setAll (writeS64 dst value)).setAll rest).sgpr index =
      (r.setAll (writeS64 dst value)).sgpr index := setAll_sgpr _ _ _ (clear index)
  rw [setAll_append, pair, this, this]
  simp only [writeS64, setAll, List.foldl_cons, List.foldl_nil, set, Function.update_self,
    Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self dst))]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  split
  · rw [Nat.zero_add, BitVec.getLsbD_eq_getElem hi]
  · rw [show 32 + (i - 32) = i by omega, BitVec.getLsbD_eq_getElem hi]

theorem set_lane (full : r.Full) (dst : VReg) (value : Fin 64 → Word) (lane : Fin 64) :
    ((r.setAll [.v dst r.exec (Vector.ofFn value)]).vgpr dst)[lane] = value lane := by
  rw [show r.setAll [.v dst r.exec (Vector.ofFn value)] =
    r.set (.v dst r.exec (Vector.ofFn value)) from rfl, set_v_self, mergeLanes_full full]
  simp

theorem set_lane_pair (full : r.Full) (dst : VReg) (low high : Fin 64 → Word) (lane : Fin 64) :
    ((r.setAll [.v dst r.exec (Vector.ofFn low), .v (dst + 1) r.exec (Vector.ofFn high)]).vgpr
      dst)[lane] = low lane ∧
    ((r.setAll [.v dst r.exec (Vector.ofFn low), .v (dst + 1) r.exec (Vector.ofFn high)]).vgpr
      (dst + 1))[lane] = high lane := by
  have merged := fun value old => mergeLanes_full full value old lane
  constructor
  · rw [← set_lane full dst low lane]
    exact congrArg (·[lane]) (setAll_vgpr (r.setAll [.v dst r.exec (Vector.ofFn low)])
      [.v (dst + 1) r.exec (Vector.ofFn high)] dst (by simp))
  · rw [show r.setAll [.v dst r.exec (Vector.ofFn low), .v (dst + 1) r.exec (Vector.ofFn high)] =
      (r.set (.v dst r.exec (Vector.ofFn low))).set (.v (dst + 1) r.exec (Vector.ofFn high))
      from rfl, set_v_self, merged]
    simp

/-- The registers of a completed vector load. -/
theorem setAll_vload {α : Type} (full : r.Full) (dst : VReg) (list : List α) (value : α → Lanes Word)
    (k : Nat) (lt : k < list.length) (lane : Fin 64) :
    ((r.setAll (list.zipIdx.map fun entry => .v (dst + entry.2) r.exec (value entry.1))).vgpr (dst + k))[lane] =
      (value list[k])[lane] := by
  have key : ∀ (list : List α) (start k : Nat) (r' : Regs) (lt : k < list.length),
      ((r'.setAll ((list.zipIdx start).map fun entry => .v (dst + entry.2) r.exec (value entry.1))).vgpr
        (dst + (start + k)))[lane] = (value list[k])[lane] := by
    intro list
    induction list with
    | nil => intro _ _ _ lt; exact absurd lt (Nat.not_lt_zero _)
    | cons first rest ih =>
      intro start k r' lt
      cases k with
      | zero =>
        have := setAll_vgpr (r'.set (.v (dst + start) r.exec (value first)))
          ((rest.zipIdx (start + 1)).map fun entry => .v (dst + entry.2) r.exec (value entry.1))
          (dst + start) (by
            intro mask other member
            obtain ⟨entry, inside, same⟩ := List.mem_map.mp member
            have := (List.mem_zipIdx inside).1
            simp only [RegWrite.v.injEq] at same
            have := Nat.add_left_cancel same.1
            omega)
        exact (congrArg (·[lane]) (this.trans (set_v_self ..))).trans (mergeLanes_full full ..)
      | succ k =>
        rw [show start + (k + 1) = start + 1 + k by omega]
        exact ih (start + 1) k (r'.set (.v (dst + start) r.exec (value first))) (by simpa using lt)
  simpa using key list 0 k r lt

/-- The registers of a completed scalar load. -/
theorem setAll_sload {α : Type} (dst : SReg) (list : List α) (value : α → Word)
    (k : Nat) (lt : k < list.length) :
    (r.setAll (list.zipIdx.map fun entry => .s (dst + entry.2) (value entry.1))).sgpr (dst + k) =
      value list[k] := by
  have key : ∀ (list : List α) (start k : Nat) (r' : Regs) (lt : k < list.length),
      (r'.setAll ((list.zipIdx start).map fun entry => .s (dst + entry.2) (value entry.1))).sgpr
        (dst + (start + k)) = value list[k] := by
    intro list
    induction list with
    | nil => intro _ _ _ lt; exact absurd lt (Nat.not_lt_zero _)
    | cons first rest ih =>
      intro start k r' lt
      cases k with
      | zero =>
        have := setAll_sgpr (r'.set (.s (dst + start) (value first)))
          ((rest.zipIdx (start + 1)).map fun entry => .s (dst + entry.2) (value entry.1))
          (dst + start) (by
            intro other member
            obtain ⟨entry, inside, same⟩ := List.mem_map.mp member
            have := (List.mem_zipIdx inside).1
            simp only [RegWrite.s.injEq] at same
            have := Nat.add_left_cancel same.1
            omega)
        exact this.trans (by simp [set])
      | succ k =>
        rw [show start + (k + 1) = start + 1 + k by omega]
        exact ih (start + 1) k (r'.set (.s (dst + start) (value first))) (by simpa using lt)
  simpa using key list 0 k r lt

end Regs

namespace StraightLine

variable {Group : Type} {waves : Nat} {P : Plan Group waves} {g : Group} {x : Point}

theorem setAll_loadV {op : Pending} {memory : Space → Memory} (r : Regs) {reg : VReg}
    (calm : op.spills = []) (same : reg ∉ op.vregs) :
    (r.setAll (op.writes memory)).vgpr reg = r.vgpr reg := by
  rw [Pending.writes, calm, List.nil_append]
  exact Regs.setAll_vgpr _ _ _ fun _ _ member => same (Pending.regWrites_dst member)

theorem setAll_loadS {op : Pending} {memory : Space → Memory} (r : Regs) {reg : SReg}
    (calm : op.spills = []) (same : reg ∉ op.sregs) :
    (r.setAll (op.writes memory)).sgpr reg = r.sgpr reg := by
  rw [Pending.writes, calm, List.nil_append]
  exact Regs.setAll_sgpr _ _ _ fun _ member => same (Pending.regWrites_dst member)

theorem advance_vgpr_frame (step : Step) {reg : VReg} (straight : step.1.straight = true)
    (same : reg ∉ step.1.definedV) :
    (advance P g x step).regs.vgpr reg = x.regs.vgpr reg := by
  obtain ⟨instr, size⟩ := step
  cases instr with
  | bufferLoad count dst addr resource offset =>
    simp only [advance, Instr.effect]
    split <;> rename_i found <;> split at found <;> cases found
    · exact setAll_loadV _ rfl (by simpa [Pending.vregs, Instr.definedV, Instr.loadedV] using same)
    · rfl
  | bufferStore src addr resource offset =>
    simp only [advance, Instr.effect]
    split <;> rename_i found <;> split at found <;> cases found <;> rfl
  | dsWrite64 => rfl
  | dsWrite align addr words => simp only [advance, Instr.effect]; split <;> rename_i found <;>
      split at found <;> cases found <;> rfl
  | dsRead32 dst addr offset =>
    exact setAll_loadV _ rfl (by simpa [Pending.vregs, Instr.definedV, Instr.loadedV] using same)
  | sload count dst base offset =>
    exact setAll_loadV _ rfl (by simp [Pending.vregs])
  | _ =>
    simp_all [Instr.straight, advance, Instr.effect, Instr.definedV, Instr.loadedV, Regs.setAll, Regs.set,
      writeS64, Function.update_of_ne]

theorem advance_sgpr_frame (step : Step) {reg : SReg} (straight : step.1.straight = true)
    (same : reg ∉ step.1.definedS) :
    (advance P g x step).regs.sgpr reg = x.regs.sgpr reg := by
  obtain ⟨instr, size⟩ := step
  cases instr with
  | bufferLoad count dst addr resource offset =>
    simp only [advance, Instr.effect]
    split <;> rename_i found <;> split at found <;> cases found
    · exact setAll_loadS _ rfl (by simp [Pending.sregs])
    · rfl
  | bufferStore src addr resource offset =>
    simp only [advance, Instr.effect]
    split <;> rename_i found <;> split at found <;> cases found <;> rfl
  | dsWrite64 => rfl
  | dsWrite align addr words => simp only [advance, Instr.effect]; split <;> rename_i found <;>
      split at found <;> cases found <;> rfl
  | dsRead32 dst addr offset => exact setAll_loadS _ rfl (by simp [Pending.sregs])
  | sload count dst base offset =>
    exact setAll_loadS _ rfl (by simpa [Pending.sregs, Instr.definedS, Instr.loadedS] using same)
  | _ =>
    simp_all [Instr.straight, advance, Instr.effect, Instr.definedS, Instr.loadedS, Regs.setAll, Regs.set,
      writeS64, Function.update_of_ne]

theorem advance_scc_frame (step : Step) (straight : step.1.straight = true)
    (same : step.1.definesScc = false) :
    (advance P g x step).regs.scc = x.regs.scc := by
  have load (op : Pending) (memory) (r : Regs) (calm : op.spills = []) :
      (r.setAll (op.writes memory)).scc = r.scc := by
    rw [Pending.writes, calm, List.nil_append]
    exact Regs.setAll_scc _ _ fun _ member => Pending.regWrites_dst member
  obtain ⟨instr, size⟩ := step
  cases instr with
  | bufferLoad | bufferStore | dsWrite =>
    simp only [advance, Instr.effect]
    split <;> rename_i found <;> split at found <;> cases found <;> first | exact load _ _ _ rfl | rfl
  | sload | dsRead32 | dsWrite64 => exact load _ _ _ rfl
  | _ =>
    simp_all [Instr.straight, advance, Instr.effect, Instr.definesScc, Regs.setAll, Regs.set, writeS64]

theorem advance_lane (full : x.regs.Full) (step : Step) {reg : VReg}
    (writes : reg ∈ step.1.definedV) (lane : Fin 64) :
    ((advance P g x step).regs.vgpr reg)[lane] =
      step.1.laneValue (x.regs.reads (P.view g x.interval)) reg lane := by
  obtain ⟨instr, size⟩ := step
  cases instr with
  | bufferLoad count dst addr resource offset =>
    simp only [Instr.definedV, Instr.loadedV, List.mem_map, List.mem_range] at writes
    obtain ⟨k, lt, rfl⟩ := writes
    cases found : x.regs.buffer? resource with
    | none => simp only [advance, Instr.effect, Instr.laneValue, Regs.reads_buffer, found]; rfl
    | some buffer =>
      simp only [advance, Instr.effect, Instr.laneValue, Regs.reads_buffer, found,
        Pending.writes, Pending.spills, Pending.regWrites, List.nil_append]
      rw [Regs.setAll_vload full _ _ _ k (by simpa using lt)]
      simp only [Regs.reads_lane, Regs.reads_memory, Fin.getElem_fin, Vector.getElem_map,
        List.getElem_map, List.getElem_range, Vector.getElem_ofFn, Nat.add_sub_cancel_left]
  | dsRead32 dst addr offset =>
    simp only [Instr.definedV, Instr.loadedV, List.mem_map, List.mem_range] at writes
    obtain ⟨k, lt, rfl⟩ := writes
    simp only [advance, Instr.effect, Instr.laneValue, Pending.writes, Pending.spills, Pending.regWrites, List.nil_append]
    rw [Regs.setAll_vload full _ _ _ k (by simpa using lt)]
    simp only [Regs.reads_lane, Regs.reads_memory, Fin.getElem_fin, Vector.getElem_map,
      List.getElem_singleton, Vector.getElem_ofFn, Option.map_some, Option.getD_some]
  | pk2 target op dst a b =>
    simp only [Instr.definedV, List.mem_cons, List.not_mem_nil, or_false] at writes
    simp only [advance, Instr.effect, Instr.laneValue, Regs.reads_lane]
    rcases writes with rfl | rfl
    · rw [(Regs.set_lane_pair full ..).1, ite_eq_left rfl]
    · rw [(Regs.set_lane_pair full ..).2, ite_eq_right (Nat.succ_ne_self _)]
  | pkFma target dst a b c =>
    simp only [Instr.definedV, List.mem_cons, List.not_mem_nil, or_false] at writes
    simp only [advance, Instr.effect, Instr.laneValue, Regs.reads_lane]
    rcases writes with rfl | rfl
    · rw [(Regs.set_lane_pair full ..).1, ite_eq_left rfl]
    · rw [(Regs.set_lane_pair full ..).2, ite_eq_right (Nat.succ_ne_self _)]
  | addDpp target dst a b select =>
    simp only [Instr.definedV, List.mem_cons, List.not_mem_nil, or_false] at writes
    subst writes
    simp only [advance, Instr.effect, Instr.laneValue, Regs.reads_lane, Regs.set_lane full,
      full.fetch]
  | fop2 =>
    simp only [Instr.definedV, List.mem_cons, List.not_mem_nil, or_false] at writes
    subst writes
    simp only [advance, Instr.effect, Instr.laneValue, Regs.reads_fsrc, Regs.set_lane full]
  | movDpp dst src select =>
    simp only [Instr.definedV, List.mem_cons, List.not_mem_nil, or_false] at writes
    subst writes
    simp only [advance, Instr.effect, Instr.laneValue, Regs.reads_lane, Regs.set_lane full,
      full.fetch]
  | vop1 | vop2 | vop3 | vcndmask =>
    simp only [Instr.definedV, List.mem_cons, List.not_mem_nil, or_false] at writes
    subst writes
    simp only [advance, Instr.effect, Instr.laneValue, Regs.reads_vsrc, Regs.set_lane full]
    try rfl
  | _ => simp [Instr.definedV, Instr.loadedV] at writes

theorem advance_pair (full : x.regs.Full) (step : Step) {low : SReg}
    (writes : step.1.definedPair = some low) :
    (advance P g x step).regs.pair low =
      step.1.pairValue (x.regs.reads (P.view g x.interval)) := by
  obtain ⟨instr, size⟩ := step
  cases instr with
  | vcmpGtI32 dst a b =>
    cases writes
    simp only [advance, Instr.effect, Instr.pairValue, Regs.reads_vsrc]
    have := Regs.pair_writeS64 (r := x.regs) low (BitVec.ofFnLE fun lane : Fin 64 =>
      x.regs.exec[lane] && (x.regs.vsrc lane b).slt (x.regs.vsrc lane a)) [] (by simp)
    rw [List.append_nil] at this
    rw [this]
    simp only [full.exec, Bool.true_and]
  | sand64 dst a b =>
    cases writes
    simp only [advance, Instr.effect, Instr.pairValue, Regs.reads_ssrc64]
    exact Regs.pair_writeS64 _ _ _ (by simp)
  | smov64 dst a | scselect64 dst a b =>
    cases writes
    simp only [advance, Instr.effect, Instr.pairValue, Regs.reads_ssrc64, Regs.reads_scc]
    have := fun value => Regs.pair_writeS64 (r := x.regs) low value [] (by simp)
    simp only [List.append_nil] at this
    exact this _
  | _ => simp [Instr.definedPair] at writes

theorem advance_sgpr (full : x.regs.Full) (step : Step) {reg : SReg}
    (writes : reg ∈ step.1.definedS) :
    (advance P g x step).regs.sgpr reg =
      step.1.scalarValue (x.regs.reads (P.view g x.interval)) reg := by
  obtain ⟨instr, size⟩ := step
  have halves (dst : SReg) (value : BitVec 64) (r : Regs) (rest : List RegWrite)
      (clear : ∀ index value, .s index value ∉ rest) (hit : reg = dst ∨ reg = dst + 1) :
      (r.setAll (writeS64 dst value ++ rest)).sgpr reg =
        if reg = dst then value.extractLsb' 0 32 else value.extractLsb' 32 32 := by
    rw [Regs.setAll_append, Regs.setAll_sgpr _ _ _ (clear reg)]
    rcases hit with rfl | rfl <;> simp [writeS64, Regs.setAll, Regs.set]
  have pair := fun low writes => advance_pair (P := P) (g := g) full (instr, size) (low := low) writes
  cases instr with
  | sload count dst base offset =>
    simp only [Instr.definedS, Instr.loadedS, List.mem_map, List.mem_range] at writes
    obtain ⟨k, lt, rfl⟩ := writes
    simp only [advance, Instr.effect, Instr.scalarValue, Pending.writes, Pending.spills, Pending.regWrites, List.nil_append]
    rw [Regs.setAll_sload _ _ _ k (by simpa using lt)]
    simp [Regs.reads]
  | readfirstlane dst src =>
    simp only [Instr.definedS, List.mem_cons, List.not_mem_nil, or_false] at writes
    subst writes
    have first : (List.finRange 64).find? (fun lane => x.regs.exec[lane]) = some 0 := by
      rw [show List.finRange 64 = 0 :: (List.finRange 64).tail from rfl, List.find?_cons,
        full.exec 0]
    simp only [advance, Instr.effect, first]
    simp [Instr.scalarValue, Regs.setAll, Regs.set, Regs.reads]
  | smov | sop2 =>
    simp only [Instr.definedS, List.mem_cons, List.not_mem_nil, or_false] at writes
    subst writes
    simp [advance, Instr.effect, Instr.scalarValue, Regs.setAll, Regs.set, Regs.reads_ssrc]
  | sand64 dst a b =>
    simp only [Instr.definedS, List.mem_cons, List.not_mem_nil, or_false] at writes
    rw [Instr.scalarValue, ← pair dst rfl]
    simp only [advance, Instr.effect]
    rw [halves _ _ _ _ (by simp) writes, Regs.pair_writeS64 _ _ _ (by simp)]
  | smov64 dst a | scselect64 dst a b | vcmpGtI32 dst a b =>
    simp only [Instr.definedS, List.mem_cons, List.not_mem_nil, or_false] at writes
    rw [Instr.scalarValue, ← pair dst rfl]
    simp only [advance, Instr.effect]
    have := fun value => halves dst value x.regs [] (by simp) writes
    have low := fun value => Regs.pair_writeS64 (r := x.regs) dst value [] (by simp)
    simp only [List.append_nil] at this low
    rw [this, low]
  | _ => simp [Instr.definedS, Instr.loadedS] at writes

theorem advance_scc (step : Step) (writes : step.1.definesScc = true) :
    (advance P g x step).regs.scc = step.1.sccValue (x.regs.reads (P.view g x.interval)) := by
  obtain ⟨instr, size⟩ := step
  cases instr with
  | sop2 | sand64 | scmpEqU32 =>
    simp [advance, Instr.effect, Instr.sccValue, Regs.setAll, Regs.set, writeS64, Regs.reads_ssrc,
      Regs.reads_ssrc64]
    try rfl
  | _ => simp [Instr.definesScc] at writes

end StraightLine

end AMDGPU
