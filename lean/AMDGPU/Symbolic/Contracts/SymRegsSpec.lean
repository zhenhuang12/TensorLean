import AMDGPU.Symbolic.Meaning.Steps

/-!
Expected behaviour of symbolic registers: they describe the launch state, reads give the value of the
register, writes do what the machine does, and the symbolic effect covers every instruction except a
fixed list.
-/

namespace AMDGPU.Symbolic.Contracts

/-- Launch registers with known scalars describe every register file that has these scalars. -/
def LaunchExpected : Prop := ∀ (env : Env) (known : List (SReg × Word)),
  (∀ entry ∈ known, env.regs.sgpr entry.1 = entry.2) →
    (SymRegs.launch known).Describes env env.regs

/-- A read returns a node with the value of the register in every lane, and changes no register. -/
def RegisterReadsExpected : Prop := ∀ (env : Env) (r : Regs) (S : SymRegs), S.Describes env r →
  (∀ index, let read := readS index S
    read.1.Describes env r ∧ Denotes env read.1.graph read.2 fun _ => r.sgpr index) ∧
  (∀ index, let read := readV index S
    read.1.Describes env r ∧ Denotes env read.1.graph read.2 fun lane => (r.vgpr index)[lane]) ∧
  (readScc S).1.Describes env r ∧ Denotes env (readScc S).1.graph (readScc S).2 fun _ => flag r.scc

/-- Symbolic writes describe the register file after the writes of the machine, with inactive lanes
kept. -/
def RegisterWritesExpected : Prop := ∀ (env : Env) (r : Regs) (S : SymRegs) (writes : List Write)
    (concrete : List RegWrite), S.Describes env r → List.Forall₂ (WriteIs env S.graph) writes concrete →
  (applyAll writes S).1.Describes env (r.setAll concrete)

/-- Symbolic registers determine the registers. -/
def RegisterValuesExpected : Prop := ∀ (env : Env) (r : Regs) (S : SymRegs), S.Describes env r →
  r = S.values env

/-- Addresses without a symbolic place. The machine has a rule for `bufferBase`, the symbolic run does not yet. -/
def Unplaced : AMDGPU.Address → Prop
  | .flat .. | .bufferBase .. | .bufferIndex .. => True
  | _ => False

/-- The instructions without a symbolic effect: traps, unplaced addresses, a swap of a register with itself,
and atomics that return a value or whose lanes do not commute. No rule of `Plan.Next` covers them
either, apart from the swap. -/
def Rejected : Instr → Prop
  | .trap _ => True
  | .permlane32Swap a b | .permlane16Swap a b => a = b
  | .flushCompare op _ a b => op ≠ .unordF32 ∨ a.absolute ∨ a.negative ∨ b.absolute ∨ b.negative
  | .load _ _ address | .store _ _ address | .narrowLoad _ _ address | .narrowStore _ _ _ address =>
    Unplaced address
  | .atomic op result address _ _ => result ≠ none ∨ op.rmw? = none ∨ Unplaced address
  | .lshlAdd64 _ _ shift _ => 64 ≤ shift
  -- The decoder has not found the mode of the instructions that follow, and the machine faults.
  | .setMode _ _ _ resolved => resolved = false
  -- The machine has these, the symbolic run does not yet.
  | .cacheControl .. | .cvtSdwa .. | .vcmpSdwa .. | .cndmaskSign .. | .movDppKeep .. | .fop2Dpp .. | .fmaMix .. | .indexOn ..
  | .movIndexed .. | .sloadOffset .. | .dsPermute ..
  | .saveexec .. | .cndmaskSdwa .. | .vcmp64 .. | .vcmpSign ..
  | .madConst ..
  | .f64 .. | .f64Scale .. | .f64Fmas .. | .cvtF32F64 .. | .cvtF64F32 .. | .vcmpLtF64 .. | .ldsLoad ..
  | .f64Ldexp .. | .cvtIntF64 .. | .cvtF64Int .. | .vcmpF64 .. | .f16 .. | .pkF16 .. | .packBf8 ..
  | .matrixScaled .. | .unpackFp8 .. | .wideAtomic .. => True
  | _ => False

/-- Every other instruction has a symbolic effect. -/
def InstructionsExpected : Prop := ∀ (instr : Instr) (next : Nat) (S : SymRegs),
  (effect instr next S).2 = .unsupported → Rejected instr

end AMDGPU.Symbolic.Contracts
