import AMDGPU.Lowering.Instr.CopySpec

/-!
Transfers that PTX gives to a copy engine and AMDGPU does in the lanes: a box of a tensor
(`cp.async.bulk.tensor`), a reduction into global memory (`cp.reduce.async.bulk`), and waiting for all but the
last groups of transfers (`wait_group`).

An address of a box element is the base plus a sum of coordinates times strides, which the integer rows
compute. An element outside the tensor has no address. The code for the bounds leaves its lanes in a mask.
-/

namespace AMDGPU.Lowering.Rows

/-- The code before and after the load of one word: the lanes of the mask `within` load, the others keep 0. -/
def boxBefore (temp saved within : Nat) : List Instr :=
  [.vop1 .mov temp (.scalar (.lit 0)), .smov64 saved (.reg execReg), .sand64 execReg (.reg execReg) (.reg within)]

/-- One word of a box in each active lane, as `cp.async.bulk.tensor` loads it: the element in global memory, or
0 outside the tensor, where no memory is read.  The load
runs under a smaller `EXEC`, which may change the window of a flat address, so its address is not flat. -/
def BoxWordExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (src dst : Address) (from' to' : Location) (loadQueue storeQueue : Queue)
    (temp saved within next next' : Nat),
    r.locate src = some from' → from'.queue = some loadQueue → r.locate dst = some to' → to'.queue = some storeQueue →
    loadQueue ≠ .flat →
    (∀ index : Nat, index ∈ Instr.addressRegs src ++ Instr.addressRegs dst → index ≠ temp) →
    saved + 1 < within → within + 1 < execReg →
    (∀ index : Nat, index ∈ Instr.addressScalars src ++ Instr.addressScalars dst → index < saved) →
    let inside (lane : Fin 64) := r.exec[lane] = true ∧ r.mask within lane = true
    let stores' (index : Fin 64 × Fin 1) := r.exec[index.1] = true
    let target (index : Fin 64 × Fin 1) := ((to'.address (4 * index.2.val))[index.1]).getD 0
    (∀ lane, inside lane → ((from'.address 0)[lane]).isSome) →
    (∀ index, stores' index → ((to'.address (4 * index.2.val))[index.1]).isSome) → BytesApart 4 stores' target →
    ∃ (r₁ r₂ : Regs) (loads : Pending), Run (boxBefore temp saved within) r r₁ ∧
      (Instr.load 1 temp src).effect r₁ next = .memory loadQueue loads ∧
      Run (fillAfter saved) r₁ r₂ ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g loads result → rest.regs = r₂ →
        let r₃ := ((m.complete g i loads rest result).wave g i).regs
        r₃.exec = r.exec ∧ Keeps r r₃ [temp] ([saved, saved + 1] ++ [execReg, execReg + 1]) ∧
        ∃ stores, (Instr.store 1 temp dst).effect r₃ next' = .memory storeQueue stores ∧
          ∀ (m₂ : Machine Group waves) (rest₂ : Wave) (result₂ : Completion), m₂.Allows g stores result₂ →
            let m₃ := m₂.complete g i stores rest₂ result₂
            (∀ index, stores' index → ∀ k < 4,
              if r.mask within index.1 then
                m.Visible g .vector from'.space (((from'.address 0)[index.1]).getD 0 + k)
                  (m₃.memory g to'.space (target index + k))
              else m₃.memory g to'.space (target index + k) = 0) ∧
            (∀ byte, (∀ index, stores' index → byte < target index ∨ target index + 4 ≤ byte) →
              m₃.memory g to'.space byte = m₂.memory g to'.space byte) ∧
            OnlyMemory m₂ m₃ g i rest₂ to'.space

/-- `cp.reduce.async.bulk` and `cp.reduce.async.bulk.tensor`, one word for each active lane: a load, and after
it an atomic operation with the loaded word. The lanes take turns in some order, as in `AtomRowExpected`, where the workgroup finds the last value
of each word. -/
def ReduceWordExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (src dst : Address) (from' to' : Location) (loadQueue atomQueue : Queue) (op : AtomicOp)
    (temp next next' : Nat),
    r.locate src = some from' → from'.queue = some loadQueue → r.locate dst = some to' → to'.queue = some atomQueue →
    (∀ index : Nat, index ∈ Instr.addressRegs dst → index ≠ temp) →
    (∀ lane : Fin 64, r.exec[lane] = true → ((from'.address 0)[lane]).isSome) →
    ∃ loads, (Instr.load 1 temp src).effect r next = .memory loadQueue loads ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g loads result → rest.regs = r →
        let r₁ := ((m.complete g i loads rest result).wave g i).regs
        Keeps r r₁ [temp] [] ∧
        (∀ lane : Fin 64, r.exec[lane] = true → ∀ k < 4,
          m.Visible g .vector from'.space (((from'.address 0)[lane]).getD 0 + k)
            (wordByte (r₁.vgpr temp)[lane] k)) ∧
        ∃ atoms, (Instr.atomic op none dst temp 0).effect r₁ next' = .memory atomQueue atoms ∧
          ∀ (m₂ : Machine Group waves) (rest₂ : Wave) (result₂ : Completion), m₂.Allows g atoms result₂ →
            (to'.space = .global → ∀ lane : Fin 64, r.exec[lane] = true → ∀ place, (to'.address 0)[lane] = some place →
              ∀ k < 4, m₂.Current g (place + k)) →
            let m₃ := m₂.complete g i atoms rest₂ result₂
            (∃ order : List (Fin 64),
              order.Perm ((List.finRange 64).filter fun lane => r.exec[lane] && (to'.address 0)[lane].isSome) ∧
              m₃.memory g to'.space =
                order.foldl (atomTurn r₁ op (to'.address 0) temp 0) (m₂.memory g to'.space)) ∧
            (∀ other, other ≠ to'.space → m₃.memory g other = m₂.memory g other) ∧
            ∀ h, h ≠ g → m₃.lds h = m₂.lds h

/-- `cp.async.wait_group n`, `cp.async.bulk.wait_group n` and `wgmma.wait_group n`. `groups` holds the memory
operations of the groups that the wave has issued, in order, and `vm` those that are not complete, which are
the last ones. `s_waitcnt vmcnt` (`WaitGroupExpected`) with the number of operations in the last `n` groups
passes exactly when none of the earlier groups has an operation left. -/
def GroupCountExpected : Prop :=
  ∀ {Operation : Type} (groups : List (List Operation)) (vm : List Operation) (n : Nat),
    vm <:+ groups.flatten →
    let last := groups.drop (groups.length - n)
    vm.length ≤ last.flatten.length ↔ vm <:+ last.flatten

end AMDGPU.Lowering.Rows
