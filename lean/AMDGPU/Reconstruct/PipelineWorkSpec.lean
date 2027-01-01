import AMDGPU.Reconstruct.HandOffSpec
import AMDGPU.Reconstruct.PipelineCodeSpec

/-! Expected statements for waves that work on data between their arrivals and waits.

The code of a wave alternates between work and synchronization. Work is any code that `Serial` holds of: it may use all 64 lanes, have
several operations outstanding and wait for them in any way, as long as it is over when nothing is outstanding, and it gives back
the single active lane and the parity that the synchronization keeps in `s0`. The conditions are about one wave. They say
nothing of the other waves, and of memory only that the counters stay. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {ι : Type}

/-- The wave is between two pieces of code: it runs, nothing is outstanding, one lane is active, and `s0` has the parity `t`. -/
structure Between (t : Nat) (w : Wave) : Prop where
  running : w.status = .running
  idle : w.outstanding = []
  one : ∃ lane : Fin 64, ∀ other : Fin 64, w.regs.exec[other] = decide (other = lane)
  ticket : w.regs.sgpr 0 = BitVec.ofNat 32 t

/-- An operation does not write a counter that workgroup `g` can reach. -/
def Counters.Spared (C : Counters Group) (g : Group) (op : Pending) : Prop :=
  ∀ o < C.number, (∀ h, C.home o = some h → h = g) → ∀ k < 4,
    ¬op.WritesAt (if (C.home o).isSome then .lds else .global) (C.place o + k)

/-- What is asked of the work of a wave of workgroup `g`. `inside t n w` describes the wave before instruction `n`, and `uses` has the
bytes that its operations touch. -/
structure Serial (waves : Nat) (C : Counters Group) (g : Group) (code : List (Instr × Nat)) (uses : Space → Nat → Use → Prop)
    (inside : Nat → Nat → Wave → Prop) : Prop where
  positive : ∀ entry ∈ code, 0 < entry.2
  enter : ∀ t w, Between t w → inside t 0 w
  leave : ∀ t w, inside t code.length w → Between t w
  running : ∀ t n w, inside t n w → w.status = .running
  /-- The instructions follow each other. -/
  issue : ∀ t n w w' (program : Program) entry, inside t n w → code[n]? = some entry → program w.pc = some entry →
    Machine.Issue program w w' → inside t (n + 1) w' ∧ w'.pc = w.pc + entry.2 ∧ w'.outstanding.length ≤ w.outstanding.length + 1
  awake : ∀ t n w (program : Program) entry, inside t n w → code[n]? = some entry → program w.pc = some entry →
    w.outstanding ≠ [] ∨ ∃ w', Machine.Issue program w w'
  /-- Any operation may complete, with any result that the machine allows. -/
  complete : ∀ t n (m : Machine Group waves) (i : Fin waves) before op after rest result, inside t n (m.wave g i) →
    (m.wave g i).outstanding = before ++ op :: after → rest.outstanding = before ++ after → rest.regs = (m.wave g i).regs →
    rest.status = (m.wave g i).status → m.Allows g op result → inside t n ((m.complete g i op rest result).wave g i)
  spared : ∀ t n w, inside t n w → ∀ op ∈ w.outstanding, C.Spared g op
  uses : ∀ t n w, inside t n w → ∀ op ∈ w.outstanding, ∀ space byte,
    (op.WritesAt space byte → uses space byte (.of op .write)) ∧ (op.ReadsAt space byte → uses space byte (.of op .read))

/-- The code of a wave from action `k` on: the work before each action, the action, and the work at the end. -/
def workCode (C : Counters Group) (work : Nat → List (Instr × Nat)) : Nat → List Act → List (Instr × Nat)
  | k, [] => work k ++ [(.endpgm, 1)]
  | k, a :: acts => work k ++ a.code C ++ workCode C work (k + 1) acts

/-- `Ready` for waves that also work. -/
structure WorkReady (program : Program) (C : Counters Group) (site : ι → Group × Fin waves) (work : ι → Nat → List (Instr × Nat))
    (prog : ι → List Act) (start : Machine Group waves) : Prop where
  laid : ∀ i, Lays program (start.wave (site i).1 (site i).2).pc (workCode C (work i) 0 (prog i))
  between : ∀ i, Between 0 (start.wave (site i).1 (site i).2)
  zero : ∀ o < C.number, C.word start o = 0
  clean : C.Clean start

/-- The words that code takes. -/
def size (code : List (Instr × Nat)) : Nat := (code.map (·.2)).sum

/-- Where the work before action `k` is, in the code of a wave that begins at `first`. -/
def workAt (C : Counters Group) (work : Nat → List (Instr × Nat)) (prog : List Act) (first k : Nat) : Nat :=
  first + ((List.range k).map fun j => size (work j) + size ((prog[j]?.map (·.code C)).getD [])).sum

/-- Where the code of action `k` is. -/
def actAt (C : Counters Group) (work : Nat → List (Instr × Nat)) (prog : List Act) (first k : Nat) : Nat :=
  workAt C work prog first k + size (work k)

/-- What the program counter says of the number `k` of actions that the wave has done. An action is done when its operation on the counter
completes. This operation is the fourth instruction of the action, and its code goes on 8 words behind the start. -/
inductive Stands (C : Counters Group) (work : Nat → List (Instr × Nat)) (prog : List Act) (first k : Nat) (w : Wave) : Prop
  /-- In the work before action `k`, or right behind it. -/
  | before (running : w.status = .running) (most : k ≤ prog.length) (low : workAt C work prog first k ≤ w.pc) (high : w.pc ≤ actAt C work prog first k)
      (over : w.pc = actAt C work prog first k → w.outstanding = [])
  /-- In the code of action `k`, which is not done. Only its operation may be outstanding. -/
  | within (running : w.status = .running) (act : k < prog.length)
      (place : ∃ off ∈ [2, 4, 6, 8, 9, 10, 12, 13, 14], w.pc = actAt C work prog first k + off) (high : w.pc < workAt C work prog first (k + 1))
      (sent : w.outstanding ≠ [] → w.pc = actAt C work prog first k + 8)
      (counter : ∀ op ∈ w.outstanding, ∀ space byte, op.WritesAt space byte → ∃ a, prog[k]? = some a ∧
        space = (if (C.home a.counter).isSome then .lds else .global) ∧ C.place a.counter ≤ byte ∧ byte < C.place a.counter + 4)
  /-- In the code of action `k - 1`, behind its operation. -/
  | behind (j : Nat) (next : k = j + 1) (running : w.status = .running) (act : j < prog.length) (idle : w.outstanding = [])
      (place : ∃ off ∈ [8, 9, 10, 12, 13, 14], w.pc = actAt C work prog first j + off) (high : w.pc < workAt C work prog first k)
  | ended (done : w.status = .done) (idle : w.outstanding = []) (all : prog.length ≤ k)

/-- What wave `i` uses after `k` actions: the bytes of its work and the counter of its next action. -/
def workUses (C : Counters Group) (uses : ι → Nat → Space → Nat → Use → Prop) (prog : ι → List Act) (i : ι) (k : Nat) (space : Space)
    (byte : Nat) (use : Use) : Prop :=
  uses i k space byte use ∨ use = .atomic ∧ ∃ a, (prog i)[k]? = some a ∧
    space = (if (C.home a.counter).isSome then .lds else .global) ∧ C.place a.counter ≤ byte ∧ byte < C.place a.counter + 4

/-- Code with work follows its list as the code without work does, is where its program counter says, and uses no more than the work and
the counters. -/
def WorkExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (ι : Type) (program : Program) (start : Machine Group waves)
    (C : Counters Group) (site : ι → Group × Fin waves) (prog : ι → List Act) (work : ι → Nat → List (Instr × Nat))
    (uses : ι → Nat → Space → Nat → Use → Prop) (inside : ι → Nat → Nat → Nat → Wave → Prop),
    C.Fits → Function.Injective site → (∀ i, ∀ a ∈ prog i, a.Single C (site i).1) →
    (∀ i, ∀ k ≤ (prog i).length, Serial waves C (site i).1 (work i k) (uses i k) (inside i k)) →
    WorkReady program C site work prog start → Quiet program C site start →
    ∃ S : Stages Group waves ι, S.counters = C ∧ S.site = site ∧ S.prog = prog ∧ Obeys program start S ∧
      (∀ i k t w, S.stage i k t w → Stands C (work i) (prog i) (start.wave (site i).1 (site i).2).pc k w) ∧
      ∀ i k t w, S.stage i k t w → ∀ op ∈ w.outstanding, ∀ space byte,
        (op.WritesAt space byte → workUses C uses prog i k space byte (.of op .write)) ∧
          (op.ReadsAt space byte → workUses C uses prog i k space byte (.of op .read))

/-- Without work this is the code of `CodeExpected`, and no work is such work. -/
def NoWorkExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (C : Counters Group) (g : Group) (acts : List Act),
    workCode C (fun _ => []) 0 acts = codeOf C acts ∧ Serial waves C g [] (fun _ _ _ => False) fun t _ w => Between t w

/-- One piece of work after the other is work. -/
def JoinExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (C : Counters Group) (g : Group) (first second : List (Instr × Nat))
    (uses uses' : Space → Nat → Use → Prop) (inside inside' : Nat → Nat → Wave → Prop),
    Serial waves C g first uses inside → Serial waves C g second uses' inside' →
    ∃ both, Serial waves C g (first ++ second) (fun space byte use => uses space byte use ∨ uses' space byte use) both

/-- Programs and launches exist for all work that meets the conditions, and for all contents of global memory with 0 in the counters that are there. -/
def WorkReadyExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (C : Counters Group) (work : Group × Fin waves → Nat → List (Instr × Nat))
    (prog : Group × Fin waves → List Act) (content : Memory), (∀ i k, ∀ entry ∈ work i k, 0 < entry.2) →
    (∀ o < C.number, C.home o = none → (content.read (C.place o)).toNat = 0) →
    ∃ (program : Program) (start : Machine Group waves), WorkReady program C id work prog start ∧ Quiet program C id start ∧ start.Launched ∧ start.global = content

end AMDGPU.Pipeline
