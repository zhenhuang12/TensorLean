import AMDGPU.Reconstruct.Replay.AttnFwd950.Layout
import AMDGPU.Reconstruct.Replay.AttnFwd950.Lds

/-! The captured `attn_fwd` kernel of gfx950, for grids in which each workgroup takes the branch that its launch
registers select. Left to prove for a launch are the ranges of the global accesses, and that the two values which
lanes `k` and `k + 32` store to one LDS word in interval 6 are equal. -/

namespace AMDGPU.Footprint.AttnFwd950

open Symbolic Separation Symbolic.Replay.AttnFwd950

set_option maxRecDepth 1000000

/-- The condition of the first branch, for the number of a block of rows. -/
def firstBlock (x : Word) : Bool := (x <<< 7).slt 1

def branchNodes : List (Id × Node) :=
  [(34, ⟨.sgpr 17, []⟩), (35, ⟨.const 7, []⟩), (36, ⟨.lanes (.bin .shl), [34, 35]⟩), (73, ⟨.const 1, []⟩),
    (1825, ⟨.lanes (.scmp .ltI32), [36, 73]⟩), (1935, ⟨.const 0xffffffff, []⟩), (2275, ⟨.const 0, []⟩),
    (2284, ⟨.lanes .select, [1825, 1935, 2275]⟩), (2285, ⟨.lanes .select, [1825, 1935, 2275]⟩),
    (2290, ⟨.lanes (.bin .or), [2284, 2285]⟩), (2291, ⟨.lanes .nonzero, [2290]⟩)]

theorem branch_nodes : ∀ taken, ∀ entry ∈ branchNodes, (graph taken).get entry.1 = some entry.2 := by
  have all : ([true, false].all fun taken => branchNodes.all fun entry => (graph taken).get entry.1 == some entry.2) =
      true := by kernel_rfl
  intro taken entry member
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp all taken (by cases taken <;> simp)) entry member)

theorem branch_value {G : Graph} {env : Env} (wf : G.Wf)
    (nodes : ∀ entry ∈ branchNodes, G.get entry.1 = some entry.2) (lane : Fin 64) :
    (G.value env 2291 lane != 0) = firstBlock (env.regs.sgpr 17) := by
  have value (index : Nat) {entry : Id × Node} (found : branchNodes[index]? = some entry) :=
    Graph.value_of_get env wf (nodes _ (List.mem_of_getElem? found))
  generalize same : env.regs.sgpr 17 = x
  have shifted : G.value env 36 lane = x <<< 7 := by
    rw [value 2 rfl]
    change G.value env 34 lane <<< ((G.value env 35 lane).toNat % 32) = _
    rw [value 0 rfl, value 1 rfl, ← same]; rfl
  have one : G.value env 73 lane = 1 := by rw [value 3 rfl]; rfl
  have condition : G.value env 1825 lane = flag ((x <<< 7).slt 1) := by
    rw [value 4 rfl]
    change flag ((G.value env 36 lane).slt (G.value env 73 lane)) = _
    rw [shifted, one]
  have ones : G.value env 1935 lane = 0xffffffff := by rw [value 5 rfl]; rfl
  have zero : G.value env 2275 lane = 0 := by rw [value 6 rfl]; rfl
  have low : G.value env 2284 lane = if firstBlock x then 0xffffffff else 0 := by
    rw [value 7 rfl]
    change (if G.value env 1825 lane = 0 then G.value env 2275 lane else G.value env 1935 lane) = _
    rw [condition, ones, zero]
    unfold firstBlock
    cases (x <<< 7).slt 1 <;> rfl
  have high : G.value env 2285 lane = if firstBlock x then 0xffffffff else 0 := by
    rw [← low, value 7 rfl, value 8 rfl]
  rw [value 10 rfl]
  change (flag (G.value env 2290 lane != 0) != 0) = _
  rw [value 9 rfl]
  change (flag ((G.value env 2284 lane ||| G.value env 2285 lane) != 0) != 0) = _
  rw [low, high]
  cases firstBlock x <;> decide

/-- What the check leaves are the accesses of global memory and this branch. -/
theorem left_kinds : ∀ taken, ∀ event ∈ remaining (List.ofFn facts) (graph taken) (events taken),
    (∃ interval op, event = .access interval op) ∨ event = .decided 2291 taken := by
  have all : ([true, false].all fun taken => (remaining (List.ofFn facts) (graph taken) (events taken)).all fun
      | .access _ _ => true
      | .decided condition holds => condition == 2291 && holds == taken
      | _ => false) = true := by kernel_rfl
  intro taken event member
  have := List.all_eq_true.mp (List.all_eq_true.mp all taken (by cases taken <;> simp)) event member
  split at this
  · exact .inl ⟨_, _, rfl⟩
  · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at this
    exact .inr (by rw [this.1, this.2])
  · cases this

/-- The route of the workgroups whose number of a block of rows is `x`. -/
def route (x : Word) : Route 4 where
  known
  decisions := [firstBlock x]
  readbacks := []
  last := (path (firstBlock x)).1
  events := events (firstBlock x)
  facts
  twice := [6]

/-- The stores of a grid. -/
noncomputable def stores {Group : Type} (machine : Machine Group 4) (scalars : Group → SReg → Word) : Stores Group 4 :=
  routeStores machine fun g => route (scalars g 17)

/-- Every launch is free of races, faults and deadlock, ends within a bound, and leaves the memory that its stores
describe. -/
theorem grid {Group : Type} [Fintype Group] [DecidableEq Group] {access : Access} {machine : Machine Group 4}
    {scalars : Group → SReg → Word} {shape : Shape} (lds : access.ldsBytes = 32768)
    (launch : Launch machine scalars shape)
    (launched : Launched ((stores machine scalars).plan machine.global machine.lds) machine 64 known)
    (equal : ∀ g i, Machine.Runs machine g i → ∀ a ∈ (stores machine scalars).lds g 6 i,
      ∀ b ∈ (stores machine scalars).lds g 6 i, ∀ byte, At a byte → At b byte → byteOf a byte = byteOf b byte)
    (ranges : ∀ g i, Machine.Runs machine g i → ∀ interval op,
      .access interval op ∈ remaining (List.ofFn facts) (graph (firstBlock (scalars g 17)))
        (events (firstBlock (scalars g 17))) →
      let P := (stores machine scalars).plan machine.global machine.lds
      P.OpValid access g i interval
        (op.denote (launchEnv P machine g i) (graph (firstBlock (scalars g 17))))) :
    ∃ bound, machine.Correct (Decode.program entries) access
      ((stores machine scalars).plan machine.global machine.lds).globalEnd bound := by
  have of : code.Of (Decode.program entries) := code_eq ▸ Code.of_entries entries
  have formed (taken : Bool) (g : Group) (i : Fin 4) (runs : Machine.Runs machine g i) : (graph taken).Wf :=
    (formed_of_run access of (ran taken) launched runs).1
  have unnamed : Launched ((stores machine scalars).plan machine.global machine.lds) machine 64 [] :=
    { launched with wave := fun g i => (launched.wave g i).imp id fun here => ⟨here.1, by simp⟩ }
  refine routes_expected Group 4 (Decode.program entries) access machine code 64 5000 (fun g => route (scalars g 17)) of
    (fun g => ran _) (fun g => finished _) unnamed (fun g i runs => ?_) (fun g i runs => ?_) (fun g => ?_)
    (fun g i runs interval member => ?_) ?_ (fun g i runs event member => ?_)
  · rcases launched.wave g i with absent | ⟨_, words⟩
    · rw [Machine.Runs, absent] at runs; cases runs
    · exact words
  · exact facts_hold (launch.items g i runs)
  · rw [lds]; exact lds_checked _
  · obtain rfl := List.mem_singleton.mp member
    exact equal g i runs
  · exact one_writer launch _ (fun g => firstBlock (scalars g 17)) (fun _ => rfl) (fun _ => rfl) formed
  · rcases left_kinds _ event member with ⟨interval, op, rfl⟩ | rfl
    · have valid := ranges g i runs interval op member
      show Plan.OpValid _ _ _ _ (0 + interval) _
      rw [Nat.zero_add]
      exact valid
    · refine (branch_value (formed _ g i runs) (branch_nodes _) 0).trans ?_
      exact congrArg firstBlock (launch.registers g i runs 17 (by decide))

end AMDGPU.Footprint.AttnFwd950
