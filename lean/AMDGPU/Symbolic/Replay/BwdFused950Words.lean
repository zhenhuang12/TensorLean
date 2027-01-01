import AMDGPU.Symbolic.Replay.BwdFused950Paths

/-! The fused backward kernel of gfx950 stores words and half words, and no single bytes. -/

namespace AMDGPU.Symbolic.Replay.Loops950

set_option maxRecDepth 1000000

def storesWords (run : SymPoint × List Event) : Bool := run.2.all fun
  | .access _ (.nstore short ..) => short
  | .access _ (.rmw ..) | .update .. | .readback .. => false
  | _ => true

theorem enter_words : storesWords enter = true := by kernel_rfl
theorem again₁_words : storesWords again₁ = true := by kernel_rfl
theorem exit₁_words : storesWords exit₁ = true := by kernel_rfl
theorem between_words : storesWords between = true := by kernel_rfl
theorem again₂_words : storesWords again₂ = true := by kernel_rfl
theorem exit₂_words : storesWords exit₂ = true := by kernel_rfl
theorem leave_words : storesWords leave = true := by kernel_rfl
theorem idle_words : storesWords idle = true := by kernel_rfl
theorem noQueries_words : storesWords noQueries = true := by kernel_rfl
theorem keysOnly_words : storesWords keysOnly = true := by kernel_rfl
theorem queriesOnly_words : storesWords queriesOnly = true := by kernel_rfl
theorem noKeys_words : storesWords noKeys = true := by kernel_rfl

/-- An operation that stores to memory reads nothing and stores 4 or 2 bytes at a time. -/
def Whole (op : Pending) : Prop := op.stores .lds ≠ [] → op.reads = [] ∧ (op.size = 4 ∨ op.size = 2)

theorem run_whole {run : SymPoint × List Event} (h : storesWords run = true) (env : Env) :
    ∀ entry ∈ operations env run.1.regs.graph run.2, Whole entry.2 := by
  intro entry member
  obtain ⟨event, listed, same⟩ := List.mem_filterMap.mp member
  have here := List.all_eq_true.mp h event listed
  cases event with
  | access interval op =>
    obtain rfl := Option.some.inj same
    cases op with
    | store => exact fun _ => ⟨rfl, .inl rfl⟩
    | nstore short =>
      obtain rfl : short = true := here
      exact fun _ => ⟨rfl, .inr rfl⟩
    | rmw => cases here
    | _ => exact fun stores => (stores rfl).elim
  | update => cases here
  | readback => cases here
  | _ => cases same

end AMDGPU.Symbolic.Replay.Loops950
