import AMDGPU.Reconstruct.Certified
import AMDGPU.Reconstruct.Outcome
import AMDGPU.Reconstruct.Separation
import AMDGPU.Reconstruct.SummarySpec

/-! The summary of a program and its final memory. -/

namespace AMDGPU.Summary

open Symbolic Separation

variable {Group : Type} {waves : Nat} {start : Machine Group waves} {G : Graph} {events : List Event}

/-- Every lane of a piece that stores gives a stored value. -/
theorem piece_entry {env : Env} {op : SymOp} {piece : Piece} (own : piece ∈ pieces op) {lane : Fin 64} {address : Nat}
    (space : piece.address.space = .global) (active : (laneMask env G piece.maskLow piece.maskHigh)[lane] = true)
    (here : piece.address.byte? env G piece.delta lane = some address) :
    ⟨address, piece.size, G.value env piece.data lane⟩ ∈ entriesOf (op.denote env G) .global := by
  cases op with
  | store low high target data =>
    obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp own
    refine List.mem_map.mpr ⟨(address, G.value env entry.2 lane), ?_, rfl⟩
    simp only [SymOp.denote, Pending.stores]
    rw [ite_eq_left space]
    refine List.mem_flatMap.mpr ⟨lane, List.mem_finRange _, ?_⟩
    rw [ite_eq_left active]
    exact List.mem_filterMap.mpr ⟨entry, inside, by simp only at here; rw [here]; rfl⟩
  | nstore short low high target delta data =>
    obtain rfl := List.mem_singleton.mp own
    refine List.mem_map.mpr ⟨(address, G.value env data lane), ?_, rfl⟩
    simp only [SymOp.denote, Pending.stores]
    rw [ite_eq_left space]
    refine List.mem_filterMap.mpr ⟨lane, List.mem_finRange _, ?_⟩
    rw [ite_eq_left active]
    simp only at here
    rw [here]; rfl
  | _ => cases own

theorem writes_expected : WritesExpected := by
  intro Group waves start G events entry
  constructor
  · rintro ⟨g, i, runs, piece, listed, lane, active, address, size, value⟩
    refine ⟨(g, i), ?_⟩
    obtain ⟨listed, space⟩ := List.mem_filter.mp listed
    have space : piece.address.space = .global := by
      cases here : piece.address with
      | lds => rw [here] at space; cases space
      | _ => rfl
    obtain ⟨event, member, own⟩ := List.mem_flatMap.mp listed
    simp only [Footprint.allStores, ite_eq_left runs]
    refine List.mem_flatMap.mpr ?_
    have issued {interval op} (found : (match event with
        | .access interval op | .update interval op | .readback interval op _ =>
          some ((storeEnv start G events g i).start + interval, op.denote (storeEnv start G events g i) G)
        | _ => none) = some (interval, op.denote (storeEnv start G events g i) G)) (own : piece ∈ pieces op) :
        ∃ issued ∈ Footprint.issuedWith start G events g (Footprint.ldsAt start G events g) i,
          entry ∈ entriesOf issued.2 .global :=
      ⟨_, List.mem_filterMap.mpr ⟨event, member, found⟩, by
        have := piece_entry own space active address
        rwa [size, value] at this⟩
    cases event with
    | access interval op | update interval op | readback interval op => exact issued rfl own
    | _ => cases own
  · rintro ⟨⟨g, i⟩, member⟩
    obtain ⟨runs, n, lane, active, address, value⟩ := global_piece member
    refine ⟨g, i, runs, _, List.getElem_mem n.isLt, lane, active, address,
      (congrArg Stored.size value).symm, (congrArg Stored.value value).symm⟩

theorem at_iff (entry : Stored) (byte : Nat) :
    ¬At entry byte ↔ byte < entry.address ∨ entry.address + entry.size ≤ byte := by
  unfold At; omega

theorem final_memory_expected : FinalMemoryExpected := by
  intro Group waves start G events memory one
  have listed := writes_expected Group waves start G events
  have written (entry) (writes : Writes start G events entry) (k) (small : k < entry.size) :
      (Footprint.planOf start G events).globalEnd (entry.address + k) = wordByte entry.value k := by
    obtain ⟨w, member⟩ := (listed entry).mp writes
    have := landed_written one start.global member (byte := entry.address + k) ⟨Nat.le_add_right .., by omega⟩
    rwa [byteOf, Nat.add_sub_cancel_left] at this
  have unwritten (byte) (free : ∀ entry, Writes start G events entry →
      byte < entry.address ∨ entry.address + entry.size ≤ byte) :
      (Footprint.planOf start G events).globalEnd byte = start.global byte :=
    landed_frame _ fun w entry member => (at_iff ..).mpr (free entry ((listed entry).mpr ⟨w, member⟩))
  constructor
  · intro holds
    funext byte
    by_cases some : ∃ entry, Writes start G events entry ∧ At entry byte
    · obtain ⟨entry, writes, low, high⟩ := some
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le low
      rw [holds.written entry writes k (by omega), written entry writes k (by omega)]
    · have free (entry) (writes : Writes start G events entry) := (at_iff entry byte).mp fun covers =>
        some ⟨entry, writes, covers⟩
      rw [holds.unwritten byte free, unwritten byte free]
  · rintro rfl
    exact ⟨written, unwritten⟩

theorem summary_expected : SummaryExpected := by
  intro Group _ _ waves target program length access start code known facts pc steps decisions readbacks last events
    post G P table outside spaced ran finished launched holds checked one remaining follows
  obtain ⟨bound, correct⟩ := Footprint.check_expected Group waves program access start code known facts pc steps
    decisions readbacks last events [] table ran finished launched holds checked (by simp) one remaining
  exact Machine.meets_correct_expected Group waves target program length access start post outside spaced
    ⟨_, bound, correct, follows _ ((final_memory_expected _ _ start G events _ one).mpr rfl)⟩

theorem element_expected : ElementExpected := by
  intro Group waves start G events uniforms forms fuel tensors place atoms regions memory wf computed passed layout holds
    g i runs n piece lane address found active here
  have known : Wide.Known? (atoms g) (storeEnv start G events g i) G (forms i) :=
    computed i ▸ Wide.wides_known wf ((layout.each g).uniform i runs)
  have loud := not_silent (fuel := fuel) wf known active here
  have bound := (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨sites, -⟩ := (decision_expected waves G uniforms forms fuel tensors events place).mp passed
  obtain ⟨_, found', site⟩ := sites i n lane ⟨piece, found, by simpa using loud⟩
  cases found.symm.trans found'
  obtain ⟨tensor, foundTensor, -⟩ := pieceAt_fits site
  have lengths := congrArg List.length (layout.each g).size
  simp only [List.length_map] at lengths
  obtain ⟨region, foundRegion⟩ : ∃ region, regions[(place i n lane).1]? = some region :=
    ⟨_, List.getElem?_eq_getElem (lengths ▸ (List.getElem?_eq_some_iff.mp foundTensor).1)⟩
  have size : region.size = tensor.size := by
    have := congrArg (·[(place i n lane).1]?) (layout.each g).size
    simpa [foundRegion, foundTensor] using this
  have inside := (layout.each g).inside i runs n _ found lane tensor region foundTensor foundRegion active ⟨_, here⟩
  obtain ⟨-, address', size'⟩ := piece_address wf known ((layout.each g).uniform i runs).product site foundTensor size
    (fun pointer member => (layout.each g).base i runs _ tensor region foundTensor foundRegion pointer member lane)
    ((layout.each g).strides _ tensor region foundTensor foundRegion)
    (layout.placed.nested region (List.mem_of_getElem? foundRegion)).2 inside here
  refine ⟨tensor, region, foundTensor, foundRegion, inside, fun k small => ?_⟩
  rw [← address']
  exact holds.written ⟨address, piece.size, G.value (storeEnv start G events g i) piece.data lane⟩
    ⟨g, i, runs, piece, List.mem_of_getElem? found, lane, active, here, rfl, rfl⟩ k (size' ▸ small)

end AMDGPU.Summary
