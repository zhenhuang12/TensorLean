import AMDGPU.Semantics.Wave

/-!
Interleaved execution of a grid of workgroups. Every wave issues in program order. Outstanding
vector memory completes in issue order. Outstanding LDS and scalar memory completes in any order,
which includes every order the hardware may choose. All waves see one coherent memory.
-/

namespace AMDGPU

/-- Decoded instructions with their size, by program counter in 32-bit words. -/
abbrev Program := Nat → Option (Instr × Nat)

inductive Status | running | barrier | done
  deriving DecidableEq, Repr

structure Wave where
  regs : Regs
  pc : Nat
  status : Status := .running
  vm : List Pending := []
  lgkm : List Pending := []

def Wave.outstanding (w : Wave) : List Pending := w.vm ++ w.lgkm

def Wave.enqueue (w : Wave) (queue : Queue) (op : Pending) : Wave :=
  match queue with
  | .vm => { w with vm := w.vm ++ [op] }
  | .lgkm => { w with lgkm := w.lgkm ++ [op] }

/-- Whether the outstanding operations satisfy a wait. -/
def Wave.waited (w : Wave) (vm : Option Nat) (lgkm : Bool) : Prop :=
  (∀ count, vm = some count → w.vm.length ≤ count) ∧ (lgkm = true → w.lgkm = [])

structure Machine (Group : Type) (waves : Nat) where
  global : Memory
  lds : Group → Memory
  wave : Group → Fin waves → Wave

variable {Group : Type} [DecidableEq Group] {waves : Nat}

namespace Machine

def memory (m : Machine Group waves) (g : Group) : Space → Memory
  | .global => m.global
  | .lds => m.lds g

def setWave (m : Machine Group waves) (g : Group) (i : Fin waves) (w : Wave) :
    Machine Group waves :=
  { m with wave := Function.update m.wave g (Function.update (m.wave g) i w) }

/-- Complete `op` of wave `i`, whose remaining state is `rest`. -/
def complete (m : Machine Group waves) (g : Group) (i : Fin waves) (op : Pending) (rest : Wave) :
    Machine Group waves :=
  let landed := { m with
    global := m.global.writes (op.stores .global)
    lds := Function.update m.lds g ((m.lds g).writes (op.stores .lds)) }
  landed.setWave g i { rest with regs := rest.regs.setAll (op.regWrites (m.memory g)) }

/-- Issue the current instruction of a wave. -/
inductive Issue (program : Program) (w : Wave) : Wave → Prop where
  | regs {instr size writes pc} (running : w.status = .running)
      (fetch : program w.pc = some (instr, size))
      (effect : instr.effect w.regs (w.pc + size) = .regs writes pc) :
      Issue program w { w with regs := w.regs.setAll writes, pc := pc }
  | memory {instr size queue op} (running : w.status = .running)
      (fetch : program w.pc = some (instr, size))
      (effect : instr.effect w.regs (w.pc + size) = .memory queue op) :
      Issue program w { w.enqueue queue op with pc := w.pc + size }
  | wait {instr size vm lgkm} (running : w.status = .running)
      (fetch : program w.pc = some (instr, size))
      (effect : instr.effect w.regs (w.pc + size) = .wait vm lgkm) (waited : w.waited vm lgkm) :
      Issue program w { w with pc := w.pc + size }
  | barrier {instr size} (running : w.status = .running)
      (fetch : program w.pc = some (instr, size))
      (effect : instr.effect w.regs (w.pc + size) = .barrier) :
      Issue program w { w with pc := w.pc + size, status := .barrier }
  /-- A wave is counted as finished once its outstanding operations are complete. -/
  | exit {instr size} (running : w.status = .running)
      (fetch : program w.pc = some (instr, size))
      (effect : instr.effect w.regs (w.pc + size) = .exit) (idle : w.outstanding = []) :
      Issue program w { w with status := .done }

inductive Step (program : Program) (m : Machine Group waves) : Machine Group waves → Prop where
  | issue (g : Group) (i : Fin waves) {w : Wave} (issue : Issue program (m.wave g i) w) :
      Step program m (m.setWave g i w)
  | completeVm (g : Group) (i : Fin waves) {op rest} (head : (m.wave g i).vm = op :: rest) :
      Step program m (m.complete g i op { m.wave g i with vm := rest })
  | completeLgkm (g : Group) (i : Fin waves) {before op after}
      (member : (m.wave g i).lgkm = before ++ op :: after) :
      Step program m (m.complete g i op { m.wave g i with lgkm := before ++ after })
  /-- A barrier opens when every wave of the workgroup has reached it. -/
  | release (g : Group) (arrived : ∀ i, (m.wave g i).status = .barrier) :
      Step program m { m with
        wave := Function.update m.wave g fun i => { m.wave g i with status := .running } }

inductive Reachable (program : Program) (start : Machine Group waves) :
    Machine Group waves → Prop where
  | start : Reachable program start start
  | step {m m'} (reachable : Reachable program start m) (step : Step program m m') :
      Reachable program start m'

def Finished (m : Machine Group waves) : Prop := ∀ g i, (m.wave g i).status = .done

end Machine

def Pending.WritesAt (op : Pending) (space : Space) (byte : Nat) : Prop :=
  ∃ entry ∈ op.stores space, entry.1 ≤ byte ∧ byte < entry.1 + 4

def Pending.ReadsAt (op : Pending) (space : Space) (byte : Nat) : Prop :=
  ∃ entry ∈ op.reads, entry.1 = space ∧ entry.2 ≤ byte ∧ byte < entry.2 + 4

/-- Two waves have operations outstanding on one byte and the first writes it. LDS bytes are only
shared within a workgroup. -/
def Machine.Race {Group : Type} {waves : Nat} (m : Machine Group waves) : Prop :=
  ∃ g i h j, (g, i) ≠ (h, j) ∧
    ∃ a ∈ (m.wave g i).outstanding, ∃ b ∈ (m.wave h j).outstanding, ∃ space byte,
      (space = .lds → g = h) ∧ a.WritesAt space byte ∧
        (b.WritesAt space byte ∨ b.ReadsAt space byte)

/-- What the launch allows a wave to touch. -/
structure Access where
  readable : Nat → Prop
  writable : Nat → Prop
  ldsBytes : Nat

/-- Every accessed word is aligned and allowed. -/
def Pending.Allowed (access : Access) (op : Pending) : Prop :=
  (∀ entry ∈ op.reads, entry.2 % 4 = 0 ∧ match entry.1 with
    | .global => ∀ k < 4, access.readable (entry.2 + k)
    | .lds => entry.2 + 4 ≤ access.ldsBytes) ∧
  (∀ entry ∈ op.stores .global, entry.1 % 4 = 0 ∧ ∀ k < 4, access.writable (entry.1 + k)) ∧
  (∀ entry ∈ op.stores .lds, entry.1 % 4 = 0 ∧ entry.1 + 4 ≤ access.ldsBytes)

/-- The next instruction is undefined, uses a register before its load completes, faults, or
accesses memory the launch does not allow. -/
def Wave.Faulty (program : Program) (access : Access) (w : Wave) : Prop :=
  w.status = .running ∧ match program w.pc with
  | none => True
  | some (instr, size) =>
    (∃ op ∈ w.outstanding, op.hazard instr) ∨
    match instr.effect w.regs (w.pc + size) with
    | .fault => True
    | .memory _ op => ¬op.Allowed access
    | _ => False

end AMDGPU
