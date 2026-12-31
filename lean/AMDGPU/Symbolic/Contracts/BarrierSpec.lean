import AMDGPU.Frontend.DecodeMode
import AMDGPU.Semantics.Machine
import AMDGPU.Symbolic.Meaning.Steps

/-!
Expected treatment of memory operations that are outstanding at `s_barrier`. The machine lets a wave issue the
barrier with any number of them and faults a later use of a register that one has yet to write. A symbolic run
passes such a barrier too, refuses such a use, and reports the barrier.
-/

namespace AMDGPU.Symbolic.Contracts

/-- `s_barrier` waits for no counter: a wave issues it whatever is outstanding, and keeps it outstanding. -/
def BarrierIssuesExpected : Prop := ∀ (program : Program) (w : Wave) (size : Nat),
  w.status = .running → program w.pc = some (.barrier, size) →
    Machine.Issue program w { w with pc := w.pc + size, status := .barrier }

/-- An instruction faults if it uses a register that an outstanding operation will write. -/
def UnfinishedUseFaultsExpected : Prop := ∀ (program : Program) (access : Access) (w : Wave)
    (op : Pending) (instr : Instr) (size : Nat),
  w.status = .running → program w.pc = some (instr, size) → op ∈ w.outstanding →
    op.hazard instr = true → w.Faulty program access

/-- The symbolic step refuses such an instruction, whatever was passed since the load. -/
def UnfinishedUseRefusedExpected : Prop := ∀ (code : Code) (readbacks : List Nat) (decisions : List Bool)
    (p : SymPoint) (dest : Dest) (instr : Instr) (size : Nat),
  code.get p.pc = some (some (instr, size)) → dest ∈ p.vm ++ p.lgkm → dest.hazard instr = true →
    step code readbacks decisions p = .error (.hazard p.pc)

/-- The symbolic step passes a barrier with any operations outstanding and keeps them outstanding. An LDS or
scalar one is reported. -/
def BarrierPassedExpected : Prop := ∀ (code : Code) (readbacks : List Nat) (decisions : List Bool)
    (p : SymPoint) (size : Nat),
  code.get p.pc = some (some (.barrier, size)) →
    step code readbacks decisions p = .ok ({ p with pc := p.pc + size, interval := p.interval + 1 },
      decisions, if p.lgkm = [] ∧ p.olderLgkm = false then [] else [.unwaited p.pc])

/-- No plan satisfies such a report, so a run with one gives no certificate. `Plan.Next.barrier` has no rule
for an LDS operation that is outstanding at a barrier. -/
def UnwaitedExpected : Prop := ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (access : Access)
    (g : Group) (i : Fin waves) (env : Env) (G : Graph) (pc : Nat),
  ¬(Event.unwaited pc).Holds P access g i env G

/-- The symbolic run of these words from the first one: whether the program ended, and the barriers that
were passed with LDS or scalar operations outstanding. -/
def runWords (target : AMDGPU.Target) (words : List Nat) (steps : Nat := 100) : Except Failure (Bool × List Nat) :=
  match Decode.codeInMode target .standard words with
  | .error _ => .error (.undefined 0)
  | .ok entries =>
    (run (Code.ofEntries entries) [] steps [] { regs := .launch [], pc := 0 }).map fun result =>
      (result.1.finished, result.2.filterMap fun
        | .unwaited pc => some pc
        | _ => none)

/-- `ds_read_b32 v2, v1`, then `first`, `second`, `v_mov_b32 v3, v2` and `s_endpgm`. -/
def readThen (first second : Nat) : List Nat :=
  [0xd86c0000, 0x02000001, first, second, 0x7e060302, 0xbf810000]

/-- With `s_waitcnt lgkmcnt(0)` before the barrier nothing is reported. Without any wait the use of `v2` is
refused, also behind a barrier, which is the defect of the captured `dq_convert` of gfx942. With the wait
between barrier and use the run ends and the barrier is reported. -/
def BarrierRunsExpected : Prop := ∀ target,
  runWords target (readThen 0xbf8cc07f 0xbf8a0000) = .ok (true, []) ∧
  runWords target (readThen 0xbf800000 0xbf800000) = .error (.hazard 4) ∧
  runWords target (readThen 0xbf8a0000 0xbf800000) = .error (.hazard 4) ∧
  runWords target (readThen 0xbf8a0000 0xbf8cc07f) = .ok (true, [2])

end AMDGPU.Symbolic.Contracts
