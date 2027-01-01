import AMDGPU.Symbolic.Meaning.Steps
import AMDGPU.Symbolic.MetaTheory.Heads
import AMDGPU.Symbolic.RowAccess

/-! The addresses of masked accesses. -/

namespace AMDGPU.Symbolic

open Lanes Wide

attribute [local irreducible] ones full ofWords pack

variable {atoms : Nat → Word} {G : Graph} {env : Env} {forms : Log (Option Wide)} {masks : List RowMask}

/-- The registers of the mask hold the comparison. -/
def RowMask.Holds (mask : RowMask) (atoms : Nat → Word) : Prop :=
  ∃ row limit, Stands atoms mask.row row ∧ Stands atoms mask.limit limit ∧
    ∀ lane, (maskOf (atoms mask.low) (atoms mask.high))[lane] = (row lane).slt (limit lane)

theorem nonzero_none {condition : LaneWord} (none : (nonzero (ofWords condition)).beq 0 = true) (lane : Fin 64) :
    condition lane = 0 := by
  have same := Nat.eq_of_beq_eq_true none
  rw [nonzero_eq, zero_words] at same
  have here : flag (condition lane != 0) = 0 := congrFun (ofWords_inj same) lane
  by_contra other
  simp only [flag, bne_iff_ne, ne_eq, other, not_false_eq_true, ite_true] at here
  exact absurd here (by decide)

theorem Graph.peel_value (wf : G.Wf) (known : Known? atoms env G forms) :
    ∀ (fuel : Nat) (id : Id), G.value env (G.peel forms fuel id) = G.value env id
  | 0, _ => rfl
  | fuel + 1, id => by
    unfold Graph.peel
    split
    · rename_i condition a b found
      split
      · rename_i constant form
        have number := constant_of_stands (known _ _ form)
        have value : G.value env id = fun lane => if G.value env condition lane = 0 then G.value env b lane
            else G.value env a lane := by
          rw [Graph.value_of_get env wf found]; rfl
        subst number
        dsimp only
        cases all : (nonzero (ofWords (G.value env condition))).beq ones with
        | true =>
          rw [cond_true, Graph.peel_value wf known fuel a, value]
          exact funext fun lane => (ite_eq_right (Footprint.nonzero_ones all lane)).symm
        | false =>
          rw [cond_false]
          cases none : (nonzero (ofWords (G.value env condition))).beq 0 with
          | true =>
            rw [cond_true, Graph.peel_value wf known fuel b, value]
            exact funext fun lane => (ite_eq_left (nonzero_none none lane)).symm
          | false => rw [cond_false]
      · rfl
    · rfl

theorem Graph.rowTest_sound (wf : G.Wf) (known : Known? atoms env G forms) (held : ∀ mask ∈ masks, mask.Holds atoms) :
    ∀ (fuel : Nat) (id : Id) (test : Wide × Wide), G.rowTest masks forms fuel id = some test →
      ∃ row limit, Stands atoms test.1 row ∧ Stands atoms test.2 limit ∧
        ∀ lane, G.value env id lane ≠ 0 ↔ (row lane).slt (limit lane) = true
  | 0, _, _, h => by cases h
  | fuel + 1, id, test, h => by
    unfold Graph.rowTest at h
    split at h
    · rename_i a found
      obtain ⟨row, limit, first, second, value⟩ := Graph.rowTest_sound wf known held fuel a test h
      refine ⟨row, limit, first, second, fun lane => ?_⟩
      rw [← Graph.peel_value wf known fuel id, Graph.value_of_get env wf found, ← value lane]
      change flag (G.value env a lane != 0) ≠ 0 ↔ _
      by_cases zero : G.value env a lane = 0 <;> simp [zero, flag]
    · rename_i a b found
      obtain ⟨row, formA, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨limit, formB, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨_, _, known _ _ formA, known _ _ formB, fun lane => ?_⟩
      rw [← Graph.peel_value wf known fuel id, Graph.value_of_get env wf found]
      change flag ((G.value env a lane).slt (G.value env b lane)) ≠ 0 ↔ _
      cases (G.value env a lane).slt (G.value env b lane) <;> simp [flag]
    · rename_i low high found
      obtain ⟨mask, listed, rfl⟩ := Option.map_eq_some_iff.mp h
      have pointers := List.find?_some listed
      simp only [Bool.and_eq_true, beq_iff_eq] at pointers
      obtain ⟨row, limit, first, second, each⟩ := held mask (List.mem_of_find?_eq_some listed)
      have word {id : Id} {atom : Nat} (form : (forms.get id).join = some (Wide.same ⟨0, [(atom, 1)]⟩)) :
          G.value env id = fun _ => atoms atom := by
        rw [(known _ _ form).unique (same_stands _)]
        exact funext fun _ => by simp [Affine.value]
      refine ⟨row, limit, first, second, fun lane => ?_⟩
      rw [← Graph.peel_value wf known fuel id, Graph.value_of_get env wf found]
      change flag (maskOf (G.value env low lane) (G.value env high lane))[lane] ≠ 0 ↔ _
      rw [word pointers.1, word pointers.2, each lane]
      cases (row lane).slt (limit lane) <;> simp [flag]
    · cases h

theorem Graph.rowAccess_sound (wf : G.Wf) (known : Known? atoms env G forms)
    (held : ∀ mask ∈ masks, mask.Holds atoms) {fuel : Nat} {address : Address}
    {access : RowAccess} (h : G.rowAccess masks forms fuel address = some access) :
    ∃ row limit offset, Stands atoms access.row row ∧ Stands atoms access.limit limit ∧
      Stands atoms access.offset offset ∧ address.space = .global ∧
      ∀ lane delta, address.byte? env G delta lane =
        if (row lane).slt (limit lane) = true ∧ (offset lane).toNat + delta < access.records then
          some ((pair (G.value env access.low lane) (G.value env access.high lane)).toNat + (offset lane).toNat + delta)
        else none := by
  unfold Graph.rowAccess at h
  split at h
  swap
  · cases h
  rename_i low high offset records
  split at h
  swap
  · cases h
  rename_i condition a b found
  obtain ⟨test, tested, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨inside, formA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨outside, formB, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨number, constant, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  generalize Lanes.lane number.constant 0 = limitWord at h
  cases size : (outside == ⟨2 ^ 31 * Lanes.ones, []⟩ &&
      (number == ⟨limitWord * Lanes.ones, []⟩ && limitWord.ble (2 ^ 31))) with
  | false => rw [size] at h; cases h
  | true =>
  rw [size] at h
  cases h
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at size
  obtain ⟨rfl, rfl, small⟩ := size
  obtain ⟨row, limit, first, second, value⟩ := G.rowTest_sound wf known held _ _ _ tested
  refine ⟨row, limit, _, first, second, known _ _ formA, rfl, fun lane delta => ?_⟩
  have far : G.value env b = fun _ => 0x80000000 := by
    have := constant_of_stands (known _ _ formB)
    have number : 2 ^ 31 * ones = ofWords fun _ => 0x80000000 := by decide +kernel
    exact ofWords_inj (this.symm.trans number)
  have whole : (G.value env records lane).toNat = limitWord := by
    have words := constant_of_stands (known _ _ constant)
    have number : limitWord * ones = ofWords fun _ => BitVec.ofNat 32 limitWord := by
      rw [← each_words, Nat.mod_eq_of_lt (by omega)]
    rw [ofWords_inj (words.symm.trans number), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have chosen : G.value env offset lane = if (row lane).slt (limit lane) = true then G.value env a lane else 0x80000000 := by
    rw [← Graph.peel_value wf known fuel offset, Graph.value_of_get env wf found]
    change (if G.value env condition lane = 0 then G.value env b lane else G.value env a lane) = _
    by_cases inside : (row lane).slt (limit lane) = true
    · rw [ite_eq_right ((value lane).mpr inside), ite_eq_left inside]
    · rw [ite_eq_left (not_not.mp (mt (value lane).mp inside)), ite_eq_right inside, far]
  unfold Address.byte?
  dsimp only
  rw [chosen, whole]
  by_cases inside : (row lane).slt (limit lane) = true
  · simp only [inside, ite_true, true_and]
  · have : ¬(0x80000000 : Word).toNat + delta < limitWord := by
      rw [show (0x80000000 : Word).toNat = 2 ^ 31 from rfl]; omega
    rw [ite_eq_right inside, ite_eq_right this, ite_eq_right fun both => inside both.1]

end AMDGPU.Symbolic
