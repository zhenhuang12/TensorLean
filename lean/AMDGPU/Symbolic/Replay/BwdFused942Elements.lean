import AMDGPU.Symbolic.Replay.BwdFusedSetting
import AMDGPU.Symbolic.Replay.BwdFused942Paths

/-!
The global accesses of the fused backward kernel of gfx942, for every pass of its loops. The tables hold the forms
of the registers at the heads of the loops and after them, one for each wave. The kernel checks that every run
leads from one table to the next and that each access lies in its tensor.
-/

namespace AMDGPU.Symbolic.Replay.Loops942

open BwdFused
export BwdFused (rowsOf perQuery setting atLaunch)

set_option maxRecDepth 1000000

/-- Atoms 240 and 241 count the passes of the two loops, atom 243 is the number of blocks of queries and atom 244 the
number of blocks of keys. Atoms 245 and 246 are `s[2:3]`, the lanes with a row of the queries. The kernel compares the
rows before the second loop and uses the mask after it. -/
def enterNames : List (Id × Nat) := [(34, 242), (946, 243)]
def betweenNames : List (Id × Nat) := [(2085, 244), (1662, 245), (1663, 246)]
def queriesNames : List (Id × Nat) := [(34, 242), (795, 244), (366, 245), (367, 246)]

/-- The rows of wave `wave` in the block of queries of the workgroup. -/
def queryRows (wave : Nat) : Wide :=
  ⟨Lanes.pack 64 fun lane => 16 * wave + lane % 16, [(17, 64 * Lanes.ones)]⟩

def queryMask (wave : Nat) : RowMask := ⟨245, 246, queryRows wave, Wide.same ⟨0, [(179, 1)]⟩⟩

/-- `setting` with the rows that `s[2:3]` holds after the second loop. -/
def leaveSetting (wave : Nat) : Setting :=
  { setting with coordinates := { setting.coordinates with masks := [queryMask wave] } }

def headName : List (Id × Nat) := [(34, 242)]

evaluate_def head₁_0 := loopForms 512 240 (endForms 512 (atLaunch 0) enterNames enter) again₁
evaluate_def middle_0 := (.ok (endForms 512 head₁_0 [] exit₁) : Except Unit Heads)
evaluate_def head₂_0 := loopForms 512 241
  ((endForms 512 middle_0 betweenNames between).common (endForms 512 (atLaunch 0) queriesNames queriesOnly)) again₂
evaluate_def final_0 := (.ok (endForms 512 head₂_0 [] exit₂) : Except Unit Heads)
evaluate_def head₁_1 := loopForms 512 240 (endForms 512 (atLaunch 1) enterNames enter) again₁
evaluate_def middle_1 := (.ok (endForms 512 head₁_1 [] exit₁) : Except Unit Heads)
evaluate_def head₂_1 := loopForms 512 241
  ((endForms 512 middle_1 betweenNames between).common (endForms 512 (atLaunch 1) queriesNames queriesOnly)) again₂
evaluate_def final_1 := (.ok (endForms 512 head₂_1 [] exit₂) : Except Unit Heads)
evaluate_def head₁_2 := loopForms 512 240 (endForms 512 (atLaunch 2) enterNames enter) again₁
evaluate_def middle_2 := (.ok (endForms 512 head₁_2 [] exit₁) : Except Unit Heads)
evaluate_def head₂_2 := loopForms 512 241
  ((endForms 512 middle_2 betweenNames between).common (endForms 512 (atLaunch 2) queriesNames queriesOnly)) again₂
evaluate_def final_2 := (.ok (endForms 512 head₂_2 [] exit₂) : Except Unit Heads)
evaluate_def head₁_3 := loopForms 512 240 (endForms 512 (atLaunch 3) enterNames enter) again₁
evaluate_def middle_3 := (.ok (endForms 512 head₁_3 [] exit₁) : Except Unit Heads)
evaluate_def head₂_3 := loopForms 512 241
  ((endForms 512 middle_3 betweenNames between).common (endForms 512 (atLaunch 3) queriesNames queriesOnly)) again₂
evaluate_def final_3 := (.ok (endForms 512 head₂_3 [] exit₂) : Except Unit Heads)

def head₁Table : Fin 4 → Heads := ![head₁_0, head₁_1, head₁_2, head₁_3]
def middleTable : Fin 4 → Heads := ![middle_0, middle_1, middle_2, middle_3]
def head₂Table : Fin 4 → Heads := ![head₂_0, head₂_1, head₂_2, head₂_3]
def finalTable : Fin 4 → Heads := ![final_0, final_1, final_2, final_3]

theorem enterLeads_0 : Heads.leads (atLaunch 0) enterNames setting enter [(head₁_0, fun x => some (x.initial 240))] = true := by
  kernel_rfl
theorem enterLeads_1 : Heads.leads (atLaunch 1) enterNames setting enter [(head₁_1, fun x => some (x.initial 240))] = true := by
  kernel_rfl
theorem enterLeads_2 : Heads.leads (atLaunch 2) enterNames setting enter [(head₁_2, fun x => some (x.initial 240))] = true := by
  kernel_rfl
theorem enterLeads_3 : Heads.leads (atLaunch 3) enterNames setting enter [(head₁_3, fun x => some (x.initial 240))] = true := by
  kernel_rfl

theorem again₁Leads_0 : Heads.leads head₁_0 [] setting again₁ [(head₁_0, (·.advance 240))] = true := by
  kernel_rfl
theorem again₁Leads_1 : Heads.leads head₁_1 [] setting again₁ [(head₁_1, (·.advance 240))] = true := by
  kernel_rfl
theorem again₁Leads_2 : Heads.leads head₁_2 [] setting again₁ [(head₁_2, (·.advance 240))] = true := by
  kernel_rfl
theorem again₁Leads_3 : Heads.leads head₁_3 [] setting again₁ [(head₁_3, (·.advance 240))] = true := by
  kernel_rfl

theorem exit₁Leads_0 : Heads.leads head₁_0 [] setting exit₁ [(middle_0, some)] = true := by
  kernel_rfl
theorem exit₁Leads_1 : Heads.leads head₁_1 [] setting exit₁ [(middle_1, some)] = true := by
  kernel_rfl
theorem exit₁Leads_2 : Heads.leads head₁_2 [] setting exit₁ [(middle_2, some)] = true := by
  kernel_rfl
theorem exit₁Leads_3 : Heads.leads head₁_3 [] setting exit₁ [(middle_3, some)] = true := by
  kernel_rfl

theorem betweenLeads_0 : Heads.leads middle_0 betweenNames setting between [(head₂_0, fun x => some (x.initial 241))] = true := by
  kernel_rfl
theorem betweenLeads_1 : Heads.leads middle_1 betweenNames setting between [(head₂_1, fun x => some (x.initial 241))] = true := by
  kernel_rfl
theorem betweenLeads_2 : Heads.leads middle_2 betweenNames setting between [(head₂_2, fun x => some (x.initial 241))] = true := by
  kernel_rfl
theorem betweenLeads_3 : Heads.leads middle_3 betweenNames setting between [(head₂_3, fun x => some (x.initial 241))] = true := by
  kernel_rfl

theorem again₂Leads_0 : Heads.leads head₂_0 [] setting again₂ [(head₂_0, (·.advance 241))] = true := by
  kernel_rfl
theorem again₂Leads_1 : Heads.leads head₂_1 [] setting again₂ [(head₂_1, (·.advance 241))] = true := by
  kernel_rfl
theorem again₂Leads_2 : Heads.leads head₂_2 [] setting again₂ [(head₂_2, (·.advance 241))] = true := by
  kernel_rfl
theorem again₂Leads_3 : Heads.leads head₂_3 [] setting again₂ [(head₂_3, (·.advance 241))] = true := by
  kernel_rfl

theorem exit₂Leads_0 : Heads.leads head₂_0 [] setting exit₂ [(final_0, some)] = true := by
  kernel_rfl
theorem exit₂Leads_1 : Heads.leads head₂_1 [] setting exit₂ [(final_1, some)] = true := by
  kernel_rfl
theorem exit₂Leads_2 : Heads.leads head₂_2 [] setting exit₂ [(final_2, some)] = true := by
  kernel_rfl
theorem exit₂Leads_3 : Heads.leads head₂_3 [] setting exit₂ [(final_3, some)] = true := by
  kernel_rfl

theorem leaveLeads_0 : Heads.leads final_0 [] (leaveSetting 0) leave [] = true := by
  kernel_rfl
theorem leaveLeads_1 : Heads.leads final_1 [] (leaveSetting 1) leave [] = true := by
  kernel_rfl
theorem leaveLeads_2 : Heads.leads final_2 [] (leaveSetting 2) leave [] = true := by
  kernel_rfl
theorem leaveLeads_3 : Heads.leads final_3 [] (leaveSetting 3) leave [] = true := by
  kernel_rfl

theorem idleLeads_0 : Heads.leads (atLaunch 0) [] setting idle [] = true := by
  kernel_rfl
theorem idleLeads_1 : Heads.leads (atLaunch 1) [] setting idle [] = true := by
  kernel_rfl
theorem idleLeads_2 : Heads.leads (atLaunch 2) [] setting idle [] = true := by
  kernel_rfl
theorem idleLeads_3 : Heads.leads (atLaunch 3) [] setting idle [] = true := by
  kernel_rfl

theorem noQueriesLeads_0 : Heads.leads (atLaunch 0) headName setting noQueries [] = true := by
  kernel_rfl
theorem noQueriesLeads_1 : Heads.leads (atLaunch 1) headName setting noQueries [] = true := by
  kernel_rfl
theorem noQueriesLeads_2 : Heads.leads (atLaunch 2) headName setting noQueries [] = true := by
  kernel_rfl
theorem noQueriesLeads_3 : Heads.leads (atLaunch 3) headName setting noQueries [] = true := by
  kernel_rfl

theorem keysOnlyLeads_0 : Heads.leads middle_0 [] setting keysOnly [] = true := by
  kernel_rfl
theorem keysOnlyLeads_1 : Heads.leads middle_1 [] setting keysOnly [] = true := by
  kernel_rfl
theorem keysOnlyLeads_2 : Heads.leads middle_2 [] setting keysOnly [] = true := by
  kernel_rfl
theorem keysOnlyLeads_3 : Heads.leads middle_3 [] setting keysOnly [] = true := by
  kernel_rfl

theorem queriesOnlyLeads_0 : Heads.leads (atLaunch 0) queriesNames setting queriesOnly [(head₂_0, fun x => some (x.initial 241))] = true := by
  kernel_rfl
theorem queriesOnlyLeads_1 : Heads.leads (atLaunch 1) queriesNames setting queriesOnly [(head₂_1, fun x => some (x.initial 241))] = true := by
  kernel_rfl
theorem queriesOnlyLeads_2 : Heads.leads (atLaunch 2) queriesNames setting queriesOnly [(head₂_2, fun x => some (x.initial 241))] = true := by
  kernel_rfl
theorem queriesOnlyLeads_3 : Heads.leads (atLaunch 3) queriesNames setting queriesOnly [(head₂_3, fun x => some (x.initial 241))] = true := by
  kernel_rfl

theorem noKeysLeads_0 : Heads.leads (atLaunch 0) headName setting noKeys [] = true := by
  kernel_rfl
theorem noKeysLeads_1 : Heads.leads (atLaunch 1) headName setting noKeys [] = true := by
  kernel_rfl
theorem noKeysLeads_2 : Heads.leads (atLaunch 2) headName setting noKeys [] = true := by
  kernel_rfl
theorem noKeysLeads_3 : Heads.leads (atLaunch 3) headName setting noKeys [] = true := by
  kernel_rfl

end AMDGPU.Symbolic.Replay.Loops942
