import AMDGPU.Symbolic.Contracts.GridSoundValSpec
import AMDGPU.Semantics.MemoryBytes
import AMDGPU.Symbolic.MetaTheory.GridSoundVal

namespace AMDGPU.Symbolic.Contracts

theorem grid_expected : GridExpected := by
  intro Group _ _ waves P program access start code known pc steps decisions readbacks last events of ran
    finished launch valid covered
  exact grid_of_run of ran finished launch valid covered

theorem read_of_bytes {memory : Memory} {address : Nat} {value : Word}
    (bytes : ∀ k < 4, memory (address + k) = wordByte value k) : memory.read address = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  have same : wordByte (memory.read address) (bit / 8) = wordByte value (bit / 8) := by
    rw [Memory.wordByte_read _ _ _ (by omega)]
    exact bytes _ (by omega)
  have := congrArg (·.getLsbD (bit % 8)) same
  simp only [wordByte, BitVec.getLsbD_extractLsb', show bit % 8 < 8 by omega, decide_true,
    Bool.true_and, Nat.div_add_mod] at this
  exact this

theorem final_memory_expected : FinalMemoryExpected := by
  intro Group _ _ waves P program access start code known pc steps decisions readbacks last events of ran
    finished launch valid covered m reachable ended memory left
  obtain ⟨_, correct⟩ := grid_of_run of ran finished launch valid covered
  rw [correct.leaves m reachable ended memory left]
  constructor
  · intro g i runs interval op member pending entry stored
    have bytes : ∀ k < pending.size, P.globalEnd (entry.1 + k) = wordByte entry.2 k := fun k lt =>
      ((valid g i runs _ member).stores .global entry stored k lt).2
    exact ⟨bytes, fun word => read_of_bytes fun k lt => bytes k (word ▸ lt)⟩
  · intro byte plain free
    rw [← launch.global_start]
    rcases covered.global byte plain with same | ⟨g, i, entry, member, stores⟩
    · exact same
    · exact absurd stores (free g i entry member)

theorem composed_grid_expected : ComposedGridExpected := by
  intro Group _ _ waves P program access start pc last issued final barriers launch finished reaches
    within covered
  exact grid_of_waves launch finished reaches within covered

theorem stored_plan_expected : StoredPlanExpected := by
  intro Group waves stores global lds access oneGlobal oneLds
  refine ⟨fun g i interval op allowed plain reads toGlobal toLds => ?_,
    fun ops barriers issuedGlobal issuedLds => Stores.covered issuedGlobal issuedLds⟩
  exact stores.opValid oneGlobal oneLds allowed reads toGlobal toLds plain

end AMDGPU.Symbolic.Contracts
