import AMDGPU.Lowering.Contract.MachineLaunchSpec
import AMDGPU.Semantics.MachineLaunchProofs

namespace AMDGPU.Lowering.Contract

theorem machine_start_shared : MachineStartShared := by
  intro d supported rest lds
  refine ⟨rfl, fun _ _ _ _ h => h, rfl, fun g i => ?_⟩
  obtain ⟨x, y, z⟩ := ((AMDGPU.Dispatch.position_expected d.grid).1 g g.isLt).1
  have user := supported.user
  refine ⟨⟨⟨_, x⟩, ⟨_, y⟩, ⟨_, z⟩⟩, rfl, rfl, rfl, ⟨?_, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · simp only [AMDGPU.Dispatch.start]
    cases on : d.preloads
    · rfl
    · have := supported.preload on
      have some : (sharedAbi d).preloadLength ≠ 0 := Nat.pos_iff_ne_zero.mp this
      simp only [ite_true, Abi.firstPc, some, ite_false, Nat.zero_add]
  · intro (k : ℕ) word found
    have pointer : (BitVec.ofNat 64 d.kernarg.toNat) = d.kernarg := by simp
    have pointers : (sharedAbi d).pointerWords (sharedDispatch d) =
        [d.kernarg.extractLsb' 0 32, d.kernarg.extractLsb' 32 32] := by
      simp [Abi.pointerWords, sharedAbi, sharedDispatch, halves]
    change (d.regs (rest g i) g i).sgpr k = word
    simp only [AMDGPU.Dispatch.regs]
    rcases k with _ | _ | k
    · cases on : d.preloads <;> simp_all [Abi.userWords]
    · cases on : d.preloads <;> simp_all [Abi.userWords]
    · cases on : d.preloads
      · simp [on, Abi.userWords, pointers] at found
      · simp only [on, ite_true, Abi.userWords, pointers, List.cons_append, List.nil_append,
          List.getElem?_cons_succ, Abi.preloadWords, List.getElem?_map] at found
        obtain ⟨j, inside, rfl⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp inside
        simp only [List.length_range, sharedAbi] at bound
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [ite_true, List.getElem_range, sharedDispatch, sharedAbi, Memory.read, Nat.add_assoc]
        rfl
  · intro (k : ℕ) word found
    change (d.regs (rest g i) g i).sgpr (2 + d.preloadWords + k) = word
    simp only [Abi.groupWords, sharedAbi, ite_true, List.cons_append, List.nil_append] at found
    simp only [AMDGPU.Dispatch.regs]
    rcases k with _ | _ | _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
      exact found
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at found
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
      exact found
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at found
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      exact found
    · simp at found
  · intro lane
    exact (AMDGPU.Dispatch.exec_expected d supported (rest g i) g i lane).trans rfl
  · intro lane active
    change ((d.regs (rest g i) g i).vgpr 0)[lane] = _
    have running : d.Active i lane := active
    have value : ((d.regs (rest g i) g i).vgpr 0)[lane] =
        AMDGPU.Dispatch.packedId d (d.workgroup.position (d.item i lane)) := by
      simp only [AMDGPU.Dispatch.regs, ite_true, Fin.getElem_fin, Vector.getElem_ofFn]
      exact ite_eq_left running
    rw [value]
    have pack (position : Dim3) :
        position.x + (if 0 < d.itemDims then position.y else 0) * 2 ^ 10 +
          (if 1 < d.itemDims then position.z else 0) * 2 ^ 20 =
        position.x + (if 0 < min d.itemDims 2 then 2 ^ 10 * position.y else 0) +
          if 1 < min d.itemDims 2 then 2 ^ 20 * position.z else 0 := by
      split_ifs <;> omega
    exact congrArg (BitVec.ofNat 32) (pack _)

end AMDGPU.Lowering.Contract
