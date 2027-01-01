import AMDGPU.Frontend.Decode
import AMDGPU.Lowering.Instr.SyncSpec

/-!
`cp.async.commit_group`, `cp.async.wait_group`, `cp.async.wait_all`, `cp.async.bulk.commit_group` and
`cp.async.bulk.wait_group`.

A copy between global memory and LDS has operations in both counters. `VM_CNT` counts the accesses to global
memory and completes them in order. `LGKM_CNT` counts the accesses to LDS. So a wait has to name both. The
code for `wait_group n` is `s_waitcnt vmcnt(count) lgkmcnt(0)`, where `count` is at most the number of global
accesses in the last `n` groups. A copy through a flat address counts in both counters, and only a wait for 0 on
both covers it, so `count` is 0 then. `lgkmcnt(0)` also waits for the newer groups, which PTX allows, as copies may
complete at any time. Committing a group takes no instruction.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- The memory operations of a group in the order of issue, each with its counter. -/
abbrev IssuedGroup := List (Queue × Pending)

/-- The operations that one counter counts. -/
def queued (queue : Queue) (groups : List IssuedGroup) : List Pending :=
  groups.flatten.filterMap fun entry => if entry.1 = queue then some entry.2 else none

/-- What the wave issued since `start`, by group. The last group is not committed yet. -/
inductive Grouped (program : Program) (g : Group) (i : Fin waves) (start : Machine Group waves) :
    Machine Group waves → List IssuedGroup → Prop where
  | start (idle : (start.wave g i).outstanding = []) : Grouped program g i start start [[]]
  | commit {m groups} (before : Grouped program g i start m groups) :
      Grouped program g i start m (groups ++ [[]])
  | issue {m groups last instr size queue op} (before : Grouped program g i start m (groups ++ [last]))
      (running : (m.wave g i).status = .running) (fetch : program (m.wave g i).pc = some (instr, size))
      (effect : instr.effect (m.wave g i).regs ((m.wave g i).pc + size) = .memory queue op) :
      Grouped program g i start
        (m.setWave g i { (m.wave g i).enqueue queue op with pc := (m.wave g i).pc + size })
        (groups ++ [last ++ [(queue, op)]])
  /-- Any other step. It adds no operation to the wave. -/
  | other {m m' groups} (before : Grouped program g i start m groups) (step : m.Step program m')
      (fewer : (m'.wave g i).vm.length ≤ (m.wave g i).vm.length ∧
        (m'.wave g i).lgkm.length ≤ (m.wave g i).lgkm.length ∧ (m'.wave g i).flat.length ≤ (m.wave g i).flat.length) : Grouped program g i start m' groups

/-- Every step of the machine continues the record. -/
def GroupedCompleteExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (start m m' : Machine Group waves) (groups : List IssuedGroup),
    Grouped program g i start m groups → m.Step program m' →
    ∃ groups', Grouped program g i start m' groups' ∧
      (groups' = groups ∨ ∃ done last entry, groups = done ++ [last] ∧ groups' = done ++ [last ++ [entry]])

def groupWait (count : Nat) : Instr := .waitcnt (some count) true

/-- `wait_group n`, after the groups `groups`. When the wave passes the wait, its outstanding operations are
all from the last `n` committed groups and the group that is still open. From every reachable state it can
pass, without a step of another wave. With `count = 0`, the code of `wait_all`, nothing is outstanding. -/
def GroupWaitExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (start m : Machine Group waves) (groups : List IssuedGroup)
    (n count size : Nat),
    Grouped program g i start m groups → (m.wave g i).status = .running →
    program (m.wave g i).pc = some (groupWait count, size) →
    let recent := groups.drop (groups.length - (n + 1))
    count ≤ (queued .vm recent).length → (queued .flat groups ≠ [] → count = 0) →
    (∀ w', Machine.Issue program (m.wave g i) w' → w' = { m.wave g i with pc := (m.wave g i).pc + size } ∧
      w'.vm <:+ queued .vm recent ∧ w'.lgkm = [] ∧ w'.flat = [] ∧ (count = 0 → w'.outstanding = [])) ∧
    ∃ m', start.Reachable program m' ∧ (m'.wave g i).pc = (m.wave g i).pc + size ∧
      (m'.wave g i).status = .running ∧ ∀ h j, (h, j) ≠ (g, i) → m'.wave h j = m.wave h j

/-- The code word of the wait. -/
def groupWaitWord (count : Nat) : Nat := 0xbf8c0070 + count % 16 + 2 ^ 14 * (count / 16)

/-- `VM_CNT` has 6 bits, and the count 63 of the instruction means no wait. Every smaller count can be
encoded. A counter that stops at 63 passes such a wait exactly when the count of operations does. More than 62
global accesses in the last `n` groups are waited for down to 62. -/
def GroupWaitEncodingExpected : Prop :=
  (∀ count ≤ 62, Decode.sopp (groupWaitWord count) = .ok (groupWait count)) ∧
  Decode.sopp (groupWaitWord 63) = .ok (.waitcnt none true) ∧
  (∀ outstanding count : Nat, count ≤ 62 → (min outstanding 63 ≤ count ↔ outstanding ≤ count)) ∧
  ∀ recent : Nat, min recent 62 ≤ 62 ∧ min recent 62 ≤ recent

/-- The count for a wait after which `recent` accesses to global memory may stay outstanding. -/
def waitCount (recent : Nat) (flat : Bool) : Nat := if flat then 0 else min recent 62

/-- The waits cover `cp.async.wait_group n` and `cp.async.bulk.wait_group n` for every `n`, for any number of copies in a
group and with flat copies. The count has a code word, and the wait leaves nothing older than the last `n` groups. A
program that does not know its groups can use the count 0, which holds for every `n` too. -/
def EveryWaitExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (start m : Machine Group waves) (groups : List IssuedGroup)
    (n count size : Nat),
    Grouped program g i start m groups → (m.wave g i).status = .running →
    let recent := groups.drop (groups.length - (n + 1))
    count = 0 ∨ count = waitCount (queued .vm recent).length (queued .flat groups ≠ []) →
    Decode.sopp (groupWaitWord count) = .ok (groupWait count) ∧
    (program (m.wave g i).pc = some (groupWait count, size) →
      (∀ w', Machine.Issue program (m.wave g i) w' → w'.vm <:+ queued .vm recent ∧ w'.lgkm = [] ∧ w'.flat = []) ∧
      ∃ m', start.Reachable program m' ∧ (m'.wave g i).pc = (m.wave g i).pc + size ∧ (m'.wave g i).status = .running ∧
        ∀ h j, (h, j) ≠ (g, i) → m'.wave h j = m.wave h j)

/-- Why both counters: `s_waitcnt vmcnt(0)` passes while a store to LDS is outstanding. Any wave of the
workgroup may then load the old byte or the new one, also after `s_barrier`, which waits for no counter. -/
def VectorWaitMissesShared (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (m : Machine Group waves) (g : Group) (i : Fin waves) (size address : Nat) (value : Word),
    (m.wave g i).status = .running → program (m.wave g i).pc = some (.waitcnt (some 0) false, size) →
    (m.wave g i).vm = [] → (m.wave g i).lgkm = [.store .lds [(address, value)]] →
    Machine.Issue program (m.wave g i) { m.wave g i with pc := (m.wave g i).pc + size } ∧
    ∀ k < 4, m.Visible g .vector .lds (address + k) (m.lds g (address + k)) ∧
      m.Visible g .vector .lds (address + k) (wordByte value k)

/-- When no wave of the workgroup has an operation outstanding, as after `wait_all` and `s_barrier` in each,
all of them load the bytes that are in LDS. -/
def SharedAfterWaitExpected (Group : Type) (waves : Nat) : Prop :=
  ∀ (m : Machine Group waves) (g : Group), (∀ i, (m.wave g i).outstanding = []) →
    ∀ (cache : Cache) (byte : Nat) (value : BitVec 8), m.Visible g cache .lds byte value ↔ value = m.lds g byte

end AMDGPU.Lowering.Rows
