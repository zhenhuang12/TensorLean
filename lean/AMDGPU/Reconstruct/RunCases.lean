import AMDGPU.Reconstruct.Run

/-!
A plan that meets every check of `Plan.Phases`, so its hypotheses are satisfiable. The program is a
test input of the verifier and corresponds to no kernel. It leaves a load outstanding across a
barrier, as the captured `attn_fwd` does.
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
    refine ⟨fun entry member => ⟨?_, ?_⟩, by simp [load, Pending.stores], by
      simp [load, Pending.stores]⟩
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
  .wait (size := 1) (vm := some 0) (lgkm := false) rfl rfl
    (fun op member => by rw [List.mem_singleton.mp member]; rfl) rfl

theorem finish (i : Fin 2) : plan.Next program access () i waited last :=
  .exit (size := 1) rfl rfl (fun _ member => nomatch member) rfl

theorem phases : plan.Phases program access start (fun _ => 1)
    (fun _ _ k => if k = 0 then .initial regs 0 else after)
    (fun _ _ k => if k = 0 then loaded else last) where
  first _ _ := rfl
  launched _ _ := rfl
  global_start := rfl
  lds_start _ := rfl
  stale_start _ _ h := h
  within _ i k bound := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with rfl | rfl
    · exact .single (issue_load i)
    · exact .tail (.single (wait_load i)) (finish i)
  barrier _ i k small := by
    obtain rfl : k = 0 := by omega
    exact ⟨cross_barrier i, rfl, rfl⟩
  finished _ _ := ⟨rfl, rfl⟩
  global_covered _ := .inl rfl
  lds_covered _ _ _ _ := .inl rfl

example : ∃ bound, start.Correct program access (fun _ => 0) bound :=
  phases_expected _ _ _ _ _ _ _ _ _ (by omega) phases

end AMDGPU.Plan.Cases
