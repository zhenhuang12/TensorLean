import AMDGPU.Frontend.DecodeMode
import AMDGPU.Semantics.Machine
import AMDGPU.Symbolic.Meaning.Grids
import AMDGPU.Symbolic.Meaning.Steps

/-!
Expected treatment of memory operations that are outstanding at `s_barrier`. The machine lets a wave issue the
barrier with any number of them and faults a later use of a register that one has yet to write. A symbolic run
passes such a barrier too, refuses such a use, and reports the LDS operations that the plan has to keep valid behind it.
-/

namespace AMDGPU.Symbolic.Contracts

/-- `s_barrier` waits for no counter: a wave issues it whatever is outstanding, and keeps it outstanding. -/
def BarrierIssuesExpected : Prop := ∀ (program : Program) (w : Wave) (size : Nat),
  w.status = .running → program w.pc = some (.barrier, size) →
    Machine.Issue program w { w with pc := w.pc + size, status := .barrier }

/-- An instruction faults if it uses a register that an outstanding operation will write. The one exception is a
load that writes registers of an earlier load of its kind (`Pending.blocks`), see `RegisterUseExpected`. -/
def UnfinishedUseFaultsExpected : Prop := ∀ (program : Program) (access : Access) (w : Wave)
    (op : Pending) (instr : Instr) (size : Nat),
  w.status = .running → program w.pc = some (instr, size) → op ∈ w.outstanding →
    op.hazard instr = true → (op ∈ w.vm → op.blocks instr = true) → w.Faulty program access

/-- The symbolic step refuses such an instruction, whatever was passed since the load. It has the same
exception. -/
def UnfinishedUseRefusedExpected : Prop := ∀ (code : Code) (readbacks : List Nat) (decisions : List Bool)
    (p : SymPoint) (dest : Dest) (instr : Instr) (size : Nat),
  code.get p.pc = some (some (instr, size)) → dest ∈ p.vm ++ p.lgkm → dest.hazard instr = true →
    (dest ∈ p.vm → dest.blocks instr = true) → step code readbacks decisions p = .error (.hazard p.pc)

/-- The symbolic step passes a barrier with any operations outstanding and keeps them outstanding. It reports
those that access LDS, and whether there may be others whose addresses are not known. -/
def BarrierPassedExpected : Prop := ∀ (code : Code) (readbacks : List Nat) (decisions : List Bool)
    (p : SymPoint) (size : Nat),
  code.get p.pc = some (some (.barrier, size)) →
    step code readbacks decisions p = .ok ({ p with pc := p.pc + size, interval := p.interval + 1 },
      decisions, if p.lgkm.filterMap (·.known) = [] ∧ (p.olderLgkm || p.lgkm.any (·.isForgotten)) = false then []
        else [.unwaited p.pc p.interval (p.olderLgkm || p.lgkm.any (·.isForgotten)) (p.lgkm.filterMap (·.known))])

/-- An operation is kept for the report exactly if it accesses LDS. -/
def LdsKeptExpected : Prop := ∀ op : SymOp, op.dest.lds = if op.isGlobal then .none else .known op

/-- The report holds in a plan if all addresses are known and each reported one is valid in the next
interval too: a byte it stores still belongs to the wave and keeps its value, and nobody writes one it loads. -/
def UnwaitedExpected : Prop := ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (access : Access)
    (g : Group) (i : Fin waves) (env : Env) (G : Graph) (pc interval : Nat) (older : Bool) (ops : List SymOp),
  (Event.unwaited pc interval older ops).Holds P access g i env G ↔ older = false ∧ ∀ op ∈ ops,
    (∀ entry ∈ (op.denote env G).stores .lds, ∀ k < (op.denote env G).size,
      P.Owned g i (env.start + interval + 1) .lds (entry.1 + k) ∧
      P.target g (env.start + interval + 1) .lds (entry.1 + k) = wordByte entry.2 k) ∧
    ∀ entry ∈ (op.denote env G).reads, entry.1 = .lds → ∀ k < (op.denote env G).size,
      P.Free g (env.start + interval + 1) .lds (entry.2 + k) ∧
      P.target g (env.start + interval + 1) .lds (entry.2 + k) =
        P.view g (env.start + interval + 1) .lds (entry.2 + k)

/-- In the plan that a run determines, a load into registers may cross a barrier if no wave of its workgroup writes the bytes
it reads in the next interval. -/
def LoadCrossesExpected : Prop := ∀ (Group : Type) (waves : Nat) (stores : Stores Group waves)
    (global : Memory) (lds : Group → Memory) (g : Group) (i : Fin waves) (interval : Nat)
    (outstanding : List Pending) (op : Pending),
  (∀ entry ∈ op.reads, stores.Unwritten g (interval + 1) entry.2 op.size .lds) → op.placed .lds = [] →
    (stores.plan global lds).Carries .none g i interval outstanding op

/-- The symbolic run of these words from the first one: whether the program ended, and the barriers that
were passed with LDS operations outstanding, with their number. -/
def runWords (target : AMDGPU.Target) (words : List Nat) (steps : Nat := 100) :
    Except Failure (Bool × List (Nat × Nat)) :=
  match Decode.codeInMode target .standard words with
  | .error _ => .error (.undefined 0)
  | .ok entries =>
    (run (Code.ofEntries entries) [] steps [] { regs := .launch [], pc := 0 }).map fun result =>
      (result.1.finished, result.2.filterMap fun
        | .unwaited pc _ _ ops => some (pc, ops.length)
        | _ => none)

/-- `ds_bpermute_b32 v2, v1, v2`, which accesses no LDS, then `s_barrier`, `s_waitcnt lgkmcnt(0)`,
`v_mov_b32 v3, v2` and `s_endpgm`. -/
def permuteThenBarrier : List Nat := [0xd87e0000, 0x02000201, 0xbf8a0000, 0xbf8cc07f, 0x7e060302, 0xbf810000]

/-- `ds_read_b32 v2, v1`, then `first`, `second`, `v_mov_b32 v3, v2` and `s_endpgm`. -/
def readThen (first second : Nat) : List Nat :=
  [0xd86c0000, 0x02000001, first, second, 0x7e060302, 0xbf810000]

/-- With `s_waitcnt lgkmcnt(0)` before the barrier nothing is reported. Without any wait the use of `v2` is
refused, also behind a barrier, which is the defect of the captured `dq_convert` of gfx942. With the wait
between barrier and use the run ends and the barrier is reported. An outstanding `ds_bpermute_b32` is not. -/
def BarrierRunsExpected : Prop := ∀ target,
  runWords target (readThen 0xbf8cc07f 0xbf8a0000) = .ok (true, []) ∧
  runWords target (readThen 0xbf800000 0xbf800000) = .error (.hazard 4) ∧
  runWords target (readThen 0xbf8a0000 0xbf800000) = .error (.hazard 4) ∧
  runWords target (readThen 0xbf8a0000 0xbf8cc07f) = .ok (true, [(2, 1)]) ∧
  runWords target permuteThenBarrier = .ok (true, [])

end AMDGPU.Symbolic.Contracts
