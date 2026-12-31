import AMDGPU.Frontend.Decode
import AMDGPU.Semantics.Machine
import AMDGPU.Symbolic.Run

/-!
Expected treatment of memory operations that are outstanding at `s_barrier`. The machine lets a wave issue the
barrier with any number of them and faults a later use of a register that one has yet to write. A symbolic run
never accepts such a use.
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

/-- The symbolic run of these words from the first one. -/
def runWords (target : AMDGPU.Target) (words : List Nat) : Except Failure Bool :=
  match Decode.code target words with
  | .error _ => .error (.undefined 0)
  | .ok entries =>
    (run (Code.ofEntries entries) [] 100 [] { regs := .launch [], pc := 0 }).map (·.1.finished)

/-- `ds_read_b32 v2, v1`, then `first`, `second`, `v_mov_b32 v3, v2` and `s_endpgm`. -/
def readThen (first second : Nat) : List Nat :=
  [0xd86c0000, 0x02000001, first, second, 0x7e060302, 0xbf810000]

/-- With `s_waitcnt lgkmcnt(0)` before the barrier the run ends. Without a wait the use is refused, and so is
the barrier. `Plan.Next` has no rule for an LDS operation that is outstanding at a barrier, so the run refuses
the barrier too where the wait comes after it, which the machine allows. -/
def BarrierRunsExpected : Prop := ∀ target,
  runWords target (readThen 0xbf8cc07f 0xbf8a0000) = .ok true ∧
  runWords target (readThen 0xbf800000 0xbf800000) = .error (.hazard 4) ∧
  runWords target (readThen 0xbf8a0000 0xbf800000) = .error (.barrier 2) ∧
  runWords target (readThen 0xbf8a0000 0xbf8cc07f) = .error (.barrier 2)

end AMDGPU.Symbolic.Contracts
