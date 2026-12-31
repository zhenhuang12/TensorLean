import AMDGPU.Symbolic.Meaning.Steps

/-!
Expected relation between the symbolic effect of an instruction and its effect in the machine, for every
constructor of `Instr`.
-/

namespace AMDGPU.Symbolic.Contracts

/-- From symbolic registers that describe the registers of a wave, the symbolic effect still describes them
and its result stands for `Instr.effect`: the same writes, the same next instruction, the same memory
operation. The checks of the result are the conditions under which the machine does not fault here. -/
def EffectExpected : Prop := ∀ (env : Env) (r : Regs) (S : SymRegs) (instr : Instr) (next : Nat),
  S.Describes env r →
    (effect instr next S).1.Describes env r ∧ S.graph.Le (effect instr next S).1.graph ∧
      EffectIs env (effect instr next S).1.graph (effect instr next S).2 (instr.effect r next)

/-- A symbolic effect that writes registers gives the registers of the machine after the instruction. -/
def EffectWritesExpected : Prop := ∀ (env : Env) (r : Regs) (S : SymRegs) (instr : Instr) (next : Nat)
    (writes : List Write) (target : Jump) (checks : List Check), S.Describes env r →
  (effect instr next S).2 = .regs writes target checks →
    (∀ check ∈ checks, check.Holds env (effect instr next S).1.graph) →
      ∃ concrete pc, instr.effect r next = .regs concrete pc ∧
        JumpIs env (effect instr next S).1.graph target pc ∧
        (applyAll writes (effect instr next S).1).1.Describes env (r.setAll concrete)

/-- A symbolic memory operation is the operation of the machine, in the same queue. -/
def EffectMemoryExpected : Prop := ∀ (env : Env) (r : Regs) (S : SymRegs) (instr : Instr) (next : Nat)
    (queue : Queue) (op : SymOp) (checks : List Check), S.Describes env r →
  (effect instr next S).2 = .memory queue op checks →
    (∀ check ∈ checks, check.Holds env (effect instr next S).1.graph) →
      instr.effect r next = .memory queue (op.denote env (effect instr next S).1.graph)

end AMDGPU.Symbolic.Contracts
