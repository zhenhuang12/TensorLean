import AMDGPU.Reconstruct.Run

/-!
Plans that meet every check of `Plan.Phases`, so its hypotheses are satisfiable. The programs are
test inputs of the verifier and correspond to no kernel. The first leaves a load outstanding across
a barrier, as the captured `attn_fwd` does. In the second one wave of the workgroup is absent and
the other reads back what it stored.
-/

namespace AMDGPU.Plan.Cases

/-- Lane 0 is active, and registers 0 to 3 describe a buffer of 64 bytes at address 0. -/
def regs : Regs where
  sgpr index := if index = execReg then 1 else if index = 2 then 64
    else if index = 3 then 0x27000 else 0
  vgpr _ := Vector.replicate 64 0
  scc := false

def program : Program := fun pc =>
  [Instr.bufferLoad 1 1 0 0 0, .barrier, .waitcnt (some 0) false, .endpgm][pc]?.map (·, 1)

def access : Access := ⟨fun _ => True, fun _ => False, 0⟩

def start : Machine Unit 2 where
  global _ := 0
  lds _ _ := 0
  wave _ _ := { regs, pc := 0 }

def plan : Plan Unit 2 where
  globalStart _ := 0
  globalEnd _ := 0
  ldsAt _ _ _ := 0
  globalOwner _ := none
  ldsOwner _ _ _ := none

/-- The issued load. -/
def load : Pending :=
  .vload .global 1 regs.exec [Vector.ofFn fun lane : Fin 64 =>
    (⟨0, 64⟩ : Buffer).address? ((regs.vgpr 0)[lane].toNat + 0 + 4 * 0)]

def loaded : Point where
  regs := regs.setAll (load.regWrites (plan.view () 0))
  pc := 1
  vm := [load]
  issued := [load]
  recent := [load]

def after : Point := { loaded with pc := 2, interval := 1, recent := [] }

def waited : Point := { after with pc := 3, vm := [] }

def last : Point := { waited with finished := true }

theorem load_valid (i : Fin 2) : plan.OpValid access () i 0 load where
  allowed := by
    refine ⟨fun entry member => ⟨?_, ?_⟩, by simp [load, Pending.written, Pending.stores], by
      simp [load, Pending.written, Pending.stores]⟩
    · have : ∀ entry ∈ load.reads, entry.2 % 4 = 0 := by decide
      exact this entry member
    · rw [Pending.reads_space member]; exact fun _ _ => trivial
  reads := fun entry _ k _ => by cases entry.1 <;> exact ⟨rfl, rfl⟩
  stores := by simp [load, Pending.stores]

theorem issue_load (i : Fin 2) : plan.Next program access () i (.initial regs 0) loaded :=
  .vm (size := 1) (op := load) rfl rfl (fun _ member => nomatch member) rfl (load_valid i)

theorem cross_barrier (i : Fin 2) : plan.Next program access () i loaded after :=
  .barrier (size := 1) rfl rfl rfl rfl fun op member => by rw [List.mem_singleton.mp member]; rfl

theorem wait_load (i : Fin 2) : plan.Next program access () i after waited :=
  .wait (size := 1) (vm := some 0) (lgkm := none) rfl rfl
    (fun op member => by rw [List.mem_singleton.mp member]; rfl) rfl

theorem finish (i : Fin 2) : plan.Next program access () i waited last :=
  .exit (size := 1) rfl rfl (fun _ member => nomatch member) rfl

theorem phases : plan.Phases program access start (fun _ _ => 1)
    (fun _ _ k => if k = 0 then .initial regs 0 else after)
    (fun _ _ k => if k = 0 then loaded else last) where
  first _ _ := rfl
  launched _ _ := rfl
  global_start := rfl
  lds_start _ := rfl
  stale_start _ _ _ _ h := h
  within _ i k bound := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with rfl | rfl
    · exact .single (issue_load i)
    · exact .tail (.single (wait_load i)) (finish i)
  barrier _ i k small := by
    obtain rfl : k = 0 := by omega
    exact ⟨cross_barrier i, rfl, rfl⟩
  finished _ _ := ⟨rfl, rfl⟩
  global_covered _ _ := .inl rfl
  lds_covered _ _ _ _ _ := .inl rfl

example : ∃ bound, start.Correct program access (fun _ => 0) bound :=
  phases_expected _ _ _ _ _ _ _ _ _ phases

/-! ### Reading back a store in a partial workgroup -/

namespace Readback

/-- Lane 0 stores the value 1 to address 0. -/
def regs : Regs := { Cases.regs with
  vgpr index := if index = 0 then Vector.replicate 64 1 else Vector.replicate 64 0 }

def program : Program := fun pc =>
  [Instr.bufferStore 0 1 0 0, .waitcnt (some 0) false, .bufferLoad 1 2 1 0 0, .barrier,
    .endpgm][pc]?.map (·, 1)

def access : Access := ⟨fun byte => byte < 4, fun byte => byte < 4, 0⟩

def start : Machine Unit 2 where
  global _ := 0
  lds _ _ := 0
  wave _ i := { regs, pc := 0, status := if i = 0 then .running else .done }

def plan : Plan Unit 2 where
  globalStart _ := 0
  globalEnd := Memory.write (fun _ => 0) 0 1
  ldsAt _ _ _ := 0
  globalOwner byte := if byte < 4 then some ((), 0) else none
  ldsOwner _ _ _ := none

def store : Pending := .store .global [(0, 1)]

def load : Pending :=
  .vload .global 2 regs.exec [Vector.ofFn fun lane : Fin 64 =>
    (⟨0, 64⟩ : Buffer).address? ((regs.vgpr 1)[lane].toNat + 0 + 4 * 0)]

@[simp] theorem store_size : store.size = 4 := rfl

@[simp] theorem load_size : load.size = 4 := rfl

def stored : Point := { regs, pc := 1, vm := [store], issued := [store], recent := [store] }

def waited : Point := { stored with pc := 2, vm := [] }

def loaded : Point := plan.push () waited .vm load 3

def after : Point := { loaded with pc := 4, interval := 1, recent := [] }

def last : Point := { after with vm := [], finished := true }

def absent : Point := { regs, pc := 0, finished := true }

theorem store_valid : plan.OpValid access () 0 0 store where
  allowed := by
    refine ⟨by simp [store, Pending.reads], fun entry member => ?_,
      by simp [store, Pending.written, Pending.stores]⟩
    obtain rfl := List.mem_singleton.mp member
    exact ⟨rfl, fun k bound => by simpa [access] using bound⟩
  reads := by simp [store, Pending.reads]
  stores := by
    rintro (_ | _) entry member k bound
    · obtain rfl := List.mem_singleton.mp member
      rw [store_size] at bound
      refine ⟨ite_eq_left (by simpa using bound), ?_⟩
      simp [Plan.target, plan, Memory.write, bound]
    · cases member

theorem issue_store : plan.Next program access () 0 (.initial regs 0) stored :=
  .vm (size := 1) (op := store) rfl rfl (fun _ member => nomatch member) rfl store_valid

theorem wait_store : plan.Next program access () 0 stored waited :=
  .wait (size := 1) (vm := some 0) (lgkm := none) rfl rfl
    (fun op member => by rw [List.mem_singleton.mp member]; rfl) rfl

theorem load_reads : ∀ entry ∈ load.reads, entry = (.global, 0) := by decide

theorem issue_load : plan.Next program access () 0 waited loaded :=
  .readback (size := 1) (queue := .vm) (op := load) rfl rfl (fun _ member => nomatch member) rfl
    ⟨fun entry member => by rw [load_reads entry member]; exact ⟨rfl, fun k bound => by
        simpa [access] using bound⟩, by simp [load, Pending.written, Pending.stores],
        by simp [load, Pending.written, Pending.stores]⟩
    (fun _ => rfl) fun entry member k bound => by
      rw [load_reads entry member]
      refine .inr ⟨rfl, ite_eq_left (by simpa using bound), store, List.mem_singleton.mpr rfl,
        by simp [waited, stored], (0, 1), List.mem_singleton.mpr rfl, by simp, by simpa using bound⟩

theorem cross_barrier : plan.Next program access () 0 loaded after :=
  .barrier (size := 1) rfl rfl rfl rfl fun op member => by rw [List.mem_singleton.mp member]; rfl

theorem finish : plan.Next program access () 0 after last :=
  .exit (size := 1) rfl rfl (fun op member => by rw [List.mem_singleton.mp member]; rfl) rfl

theorem phases : plan.Phases program access start (fun _ i => if i = 0 then 1 else 0)
    (fun _ i k => if i = 0 then if k = 0 then .initial regs 0 else after else absent)
    (fun _ i k => if i = 0 then if k = 0 then loaded else last else absent) where
  first _ i := by match i with | 0 => rfl | 1 => rfl
  launched _ i := by match i with | 0 => rfl | 1 => rfl
  global_start := rfl
  lds_start _ := rfl
  stale_start _ _ _ _ h := h
  within _ i k bound := by
    match i, k with
    | 0, 0 => exact .tail (.tail (.single issue_store) wait_store) issue_load
    | 0, 1 => exact .single finish
    | 1, _ => exact .refl
  barrier _ i k small := by
    match i, k with
    | 0, 0 => exact ⟨cross_barrier, rfl, rfl⟩
  finished _ i := by match i with | 0 => exact ⟨rfl, rfl⟩ | 1 => exact ⟨rfl, rfl⟩
  global_covered byte _ := by
    by_cases inside : byte < 4
    · refine .inr ⟨(), 0, 0, Nat.zero_le _, store, ?_, (0, 1), List.mem_singleton.mpr rfl, ?_⟩
      · simp [loaded, push, waited, stored]
      · exact ⟨Nat.zero_le _, inside⟩
    · exact .inl (ite_eq_right fun h => inside h.2)
  lds_covered _ _ _ _ _ := .inl rfl

/-- The stored word is in memory after every execution. -/
example : ∃ bound, start.Correct program access (Memory.write (fun _ => 0) 0 1) bound :=
  phases_expected _ _ _ _ _ _ _ _ _ phases

end Readback

end AMDGPU.Plan.Cases
