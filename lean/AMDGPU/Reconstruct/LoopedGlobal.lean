import AMDGPU.Reconstruct.LoopedGlobalSpec
import AMDGPU.Reconstruct.LoopedLds
import AMDGPU.Reconstruct.Separation

/-! The global stores of a program with loops. -/

namespace AMDGPU.Timeline

open Symbolic Separation

variable {waves : Nat}

theorem passes_expected : PassesExpected := by
  intro waves program
  induction program with
  | nil => intro counts env entry; simp [issuedThrough]
  | cons stretch rest ih =>
    intro counts env entry
    cases counts with
    | nil => simp [issuedThrough]
    | cons count counts =>
      rw [issuedThrough, List.mem_append, ih, List.mem_flatMap]
      constructor
      · rintro (⟨pass, inside, member⟩ | ⟨index, pass, next, count', found, counted, less, member⟩)
        · exact ⟨0, pass, stretch, count, rfl, rfl, List.mem_range.mp inside, member⟩
        · exact ⟨index + 1, pass, next, count', found, counted, less, member⟩
      · rintro ⟨index, pass, next, count', found, counted, less, member⟩
        cases index with
        | zero =>
          cases found
          cases counted
          exact .inl ⟨pass, List.mem_range.mpr less, member⟩
        | succ index => exact .inr ⟨index, pass, next, count', found, counted, less, member⟩

theorem looped_global_expected : LoopedGlobalExpected := by
  intro Group waves program counts present env sites atoms outer regions checked nested apart distinct stored
  let Key := {key : Group × Nat × Nat // key.2.1 < (program key.1).length ∧
    ∃ i, present key.1 i ∧ Takes (counts key.1 i) key.2.1 key.2.2}
  let stretch (key : Key) : Stretch waves := (program key.1.1)[key.1.2.1]'key.2.1
  have found (key : Key) : (program key.1.1)[key.1.2.1]? = some (stretch key) := List.getElem?_eq_getElem key.2.1
  have all := runs_expected Key waves
    (fun key i => present key.1.1 i ∧ Takes (counts key.1.1 i) key.1.2.1 key.1.2.2)
    (fun key i => envAt (program key.1.1) (counts key.1.1 i) (env key.1.1 i) key.1.2.1 key.1.2.2)
    (fun key => (stretch key).last.regs.graph) (fun key => (stretch key).events)
    (fun key => sites key.1.1 key.1.2.1) (fun key => atoms key.1.1 key.1.2.1 key.1.2.2)
    (fun key => outer key.1.1 key.1.2.1 key.1.2.2) regions
    (fun key _ _ => (checked _ _ _ (found key)).1) (fun key => (checked _ _ _ (found key)).2.1)
    (fun key => (checked _ _ _ (found key)).2.2.1) (fun key => (checked _ _ _ (found key)).2.2.2 _ key.2.2)
    nested apart (fun k l number tensor tensor' usesK usesL atK atL => by
      obtain ⟨shape, same⟩ := distinct _ _ _ _ _ _ _ _ number tensor tensor' (found k) (found l) k.2.2 l.2.2 usesK
        usesL atK atL
      refine ⟨shape, fun coordinates outside => Subtype.ext ?_⟩
      obtain ⟨group, index, pass⟩ := same coordinates outside
      exact Prod.ext group (Prod.ext index pass))
  -- A store of the program is a store of one pass.
  have split (w : Group × Fin waves) (entry : Stored) (member : entry ∈ stored w) :
      ∃ key : Key, key.1.1 = w.1 ∧ entry ∈ runStores
        (present key.1.1 w.2 ∧ Takes (counts key.1.1 w.2) key.1.2.1 key.1.2.2)
        (envAt (program key.1.1) (counts key.1.1 w.2) (env key.1.1 w.2) key.1.2.1 key.1.2.2)
        (stretch key).last.regs.graph (stretch key).events := by
    simp only [stored, gridStores] at member
    split at member
    swap
    · cases member
    rename_i here
    obtain ⟨issued, inside, own⟩ := List.mem_flatMap.mp member
    obtain ⟨index, pass, next, count, at', counted, less, inside⟩ := (passes_expected _ _ _ _ _).mp inside
    have takes : Takes (counts w.1 w.2) index pass := ⟨count, counted, less⟩
    let key : Key := ⟨(w.1, index, pass), (List.getElem?_eq_some_iff.mp at').1, w.2, here, takes⟩
    have same : stretch key = next := (List.getElem?_eq_some_iff.mp at').2
    refine ⟨key, rfl, ?_⟩
    rw [runStores, ite_eq_left ⟨here, takes⟩, same]
    exact List.mem_flatMap.mpr ⟨issued, inside, own⟩
  constructor
  · intro v w a left b right byte inA inB
    obtain ⟨k, groupK, storeK⟩ := split v a left
    obtain ⟨l, groupL, storeL⟩ := split w b right
    obtain ⟨same, value⟩ := all.1 (k, v.2) (l, w.2) a storeK b storeL byte inA inB
    obtain ⟨rfl, wave⟩ := Prod.mk.inj same
    exact ⟨Prod.ext (groupK.symm.trans groupL) wave, value⟩
  · intro w entry member
    obtain ⟨k, -, storeK⟩ := split w entry member
    exact all.2 k w.2 entry storeK

end AMDGPU.Timeline
