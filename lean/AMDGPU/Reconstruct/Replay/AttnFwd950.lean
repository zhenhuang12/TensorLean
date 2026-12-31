import AMDGPU.Reconstruct.FootprintSound
import AMDGPU.Symbolic.Replay.AttnFwd950

/-! The check of LDS accesses on the captured `attn_fwd` kernel of gfx950, which has nine barriers
and four waves with full `EXEC` in every workgroup. Pointers, extents, strides and memory are
arbitrary. What is left are the accesses of global memory, the raw buffer words, the branch
decisions and the equality of the two values that lanes `k` and `k + 32` store to one LDS word in
intervals 6 and 8. -/

namespace AMDGPU.Footprint.AttnFwd950

open Symbolic Symbolic.Replay.AttnFwd950

set_option maxRecDepth 1000000
set_option exponentiation.threshold 5000

/-- Wave `i` has the work items from `64 * i` on in `v0`, and every lane is active. -/
def facts (i : Fin 4) : Known :=
  [(.vgpr 0, Lanes.pack 64 fun lane => 64 * i.val + lane),
    (.sgpr 126, (2 ^ 32 - 1) * Lanes.ones), (.sgpr 127, (2 ^ 32 - 1) * Lanes.ones)]

/-- The intervals in which one wave stores to a word twice. -/
def twice : List Nat := [6, 8]

theorem checked : check (List.ofFn facts) graph result.2 result.1.interval 32768 twice = true := by
  kernel_rfl

/-- LDS of 32 KiB is needed, and the double stores are not overlooked. -/
theorem rejected : check (List.ofFn facts) graph result.2 result.1.interval 30000 twice = false ∧
    check (List.ofFn facts) graph result.2 result.1.interval 32768 [6] = false := by
  constructor <;> kernel_rfl

evaluate_def left := (.ok (remaining (List.ofFn facts) graph result.2) : Except Unit (List Event))

theorem left_eq : remaining (List.ofFn facts) graph result.2 = left := by kernel_rfl

theorem facts_hold {env : Env} {i : Fin 4}
    (items : ∀ lane : Fin 64, (env.regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * i.val + lane))
    (exec : env.regs.pair execReg = BitVec.allOnes 64) : (facts i).Holds env := by
  have low : env.regs.sgpr 126 = 0xffffffff := by
    have := congrArg (half false) exec
    exact (Simplify.half_pair false _ _).symm.trans this
  have high : env.regs.sgpr 127 = 0xffffffff := by
    have := congrArg (half true) exec
    exact (Simplify.half_pair true _ _).symm.trans this
  have uniform (word : Word) : word.toNat * Lanes.ones = Lanes.ofWords fun _ => word :=
    ofWords_uniform word.isLt fun _ => rfl
  intro entry member
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · refine (Lanes.pack_eq fun lane => ?_).symm
    show _ = ((env.regs.vgpr 0)[lane]).toNat
    rw [items lane, BitVec.toNat_ofNat]
    have := i.isLt; have := lane.isLt
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · refine Eq.trans ?_ (uniform 0xffffffff).symm
    exact congrArg Lanes.ofWords (funext fun _ => low)
  · refine Eq.trans ?_ (uniform 0xffffffff).symm
    exact congrArg Lanes.ofWords (funext fun _ => high)

/-- Every launch of the kernel with these work-item ids is correct if the listed events hold, the
global stores have one writer and the doubled LDS stores agree. -/
theorem grid {Group : Type} [Fintype Group] [DecidableEq Group] {access : Access}
    {machine : Machine Group 4} (lds : access.ldsBytes = 32768)
    (launch : Launched (planOf machine graph result.2) machine 64 [])
    (items : ∀ g i, Machine.Runs machine g i → ∀ lane : Fin 64,
      ((machine.wave g i).regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * i.val + lane))
    (exec : ∀ g i, Machine.Runs machine g i →
      (machine.wave g i).regs.pair execReg = BitVec.allOnes 64)
    (equal : ∀ g i, Machine.Runs machine g i → ∀ interval ∈ twice,
      ∀ a ∈ (allStores machine graph result.2).lds g interval i,
      ∀ b ∈ (allStores machine graph result.2).lds g interval i, ∀ byte, At a byte → At b byte →
        byteOf a byte = byteOf b byte)
    (global : OneWriter (allStores machine graph result.2).global)
    (rest : ∀ g i, Machine.Runs machine g i → ∀ event ∈ left,
      event.Holds (planOf machine graph result.2) access g i
        (launchEnv (planOf machine graph result.2) machine g i) graph) :
    ∃ bound, machine.Correct (Decode.program entries) access
      (planOf machine graph result.2).globalEnd bound := by
  have of : code.Of (Decode.program entries) := code_eq ▸ Code.of_entries entries
  exact check_expected Group 4 _ access machine code [] facts 64 5000 [false,
      false] [] result.1 result.2
    twice of ran finished launch (fun g i runs => facts_hold (items g i runs) (exec g i runs))
    (lds ▸ checked) equal global (left_eq ▸ rest)

end AMDGPU.Footprint.AttnFwd950
