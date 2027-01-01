import AMDGPU.Symbolic.Meaning.GradientOutputs
import AMDGPU.Symbolic.MetaTheory.GradientPasses
import AMDGPU.Symbolic.MetaTheory.LaneRules

/-! What the checks of `Meaning.GradientOutputs` say about registers between runs and about stored gradients. -/

namespace AMDGPU.Symbolic

open Lanes

attribute [local irreducible] ones full ofWords pack

variable {last : SymPoint} {env : Env} {table : NodeTable} {supply : Supply}

/-! ### Registers -/

theorem SymPoint.after_vgpr {register : VReg} {id : Id} (found : last.regs.vgpr.get register = some id)
    (lane : Fin 64) :
    ((last.after env).regs.vgpr register)[lane] = last.regs.graph.value env id lane := by
  simp only [SymPoint.after, SymRegs.values, found, Fin.getElem_fin, Vector.getElem_ofFn]

theorem SymPoint.after_sgpr {register : SReg} {id : Id} (found : last.regs.sgpr.get register = some id) :
    (last.after env).regs.sgpr register = last.regs.graph.value env id 0 := by
  simp only [SymPoint.after, SymRegs.values, found]

theorem SymRegs.keeps_sound (wf : last.regs.graph.Wf) {registers : List VReg}
    (keeps : last.regs.keeps registers = true) :
    ∀ register ∈ registers, (last.after env).regs.vgpr register = env.regs.vgpr register := by
  intro register listed
  have here := List.all_eq_true.mp keeps register listed
  split at here
  · rename_i id found
    apply Vector.ext
    intro lane small
    have value := SymPoint.after_vgpr (env := env) found ⟨lane, small⟩
    rw [Graph.value_of_get env wf (of_decide_eq_true here)] at value
    exact value
  · rename_i none
    simp only [SymPoint.after, SymRegs.values, none]

theorem SymRegs.keepsScalar_sound (wf : last.regs.graph.Wf) {register : SReg}
    (keeps : last.regs.keepsScalar register = true) :
    (last.after env).regs.sgpr register = env.regs.sgpr register := by
  unfold SymRegs.keepsScalar at keeps
  split at keeps
  · rename_i id found
    rw [SymPoint.after_sgpr found, Graph.isSgpr_value env wf keeps]
  · rename_i none
    simp only [SymPoint.after, SymRegs.values, none]

theorem SymRegs.clears_sound (wf : last.regs.graph.Wf) (right : table.Right last.regs.graph env) {registers : List VReg}
    (clears : last.regs.clears table registers = true) :
    ∀ register ∈ registers, ∀ lane : Fin 64, ((last.after env).regs.vgpr register)[lane] = 0 := by
  intro register listed lane
  have here := List.all_eq_true.mp clears register listed
  split at here
  · rename_i id found
    obtain ⟨number, known, same⟩ := (Option.any_eq_true _ _).mp here
    rw [Nat.eq_of_beq_eq_true same] at known
    rw [SymPoint.after_vgpr found, ← Graph.enabled_sound wf right lane 2 id, Graph.value_of_get env wf
        (Graph.const?_get known)]
    rfl
  · cases here

theorem SymRegs.adds_sound (wf : last.regs.graph.Wf) {product : Product} {first : VReg}
    (adds : last.regs.adds product first = true) {r : Nat} (small : r < 16) (lane : Fin 64) :
    last.regs.graph.value env (product.bases.getD r 0) lane = (env.regs.vgpr (first + r))[lane] ∧
      ((last.after env).regs.vgpr (first + r))[lane] = last.regs.graph.value env (product.first + r) lane := by
  have here := List.all_eq_true.mp adds r (List.mem_range.mpr small)
  rw [Bool.and_eq_true] at here
  exact ⟨by rw [Graph.value_of_get env wf (of_decide_eq_true here.1)]; rfl, SymPoint.after_vgpr
      (of_decide_eq_true here.2) lane⟩

theorem Product.cleared_sound {G : Graph} (wf : G.Wf) {product : Product} (cleared : product.cleared G = true) :
    ∀ r < 16, ∀ lane, G.value env (product.bases.getD r 0) lane = 0 := by
  intro r small lane
  obtain ⟨number, known, same⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp cleared r (List.mem_range.mpr small))
  rw [Nat.eq_of_beq_eq_true same] at known
  rw [Graph.value_of_get env wf (Graph.const?_get known)]
  rfl

/-- The registers that the next run starts with hold elements. -/
theorem SymRegs.gives_sound (wf : last.regs.graph.Wf) (right : table.Right last.regs.graph env)
    (tidy : Tidy table supply)
    (transpose : BlockTranspose (device .gfx950)) {wave : Nat} {means : Meaning} {held : List (VReg × Nat × Nat)}
    (gives : last.regs.gives table supply wave held = true) {tag : Nat}
    (supplied : Supplied last.regs.graph env table supply wave means tag) (small : ∀ entry ∈ held, entry.2.2 < 32) :
    ∀ entry ∈ held, entry.2.1 = tag → ∀ lane : Fin 64, ∀ half < 2,
      means tag (rightRow wave lane) (16 * (entry.2.2 / 4) + 8 * (lane.val / 32) + 2 * (entry.2.2 % 4) + half)
        ((((last.after env).regs.vgpr entry.1)[lane]).extractLsb' (16 * half) 16) := by
  intro entry listed same lane half halfSmall
  subst same
  have here := List.all_eq_true.mp gives entry listed
  have position := small entry listed
  have row := rightRow_small wave lane
  have laneSmall := lane.isLt
  split at here
  · rename_i id found
    have here := List.all_eq_true.mp (List.all_eq_true.mp here half (List.mem_range.mpr halfSmall)) lane
      (List.mem_range.mpr laneSmall)
    rw [force_eq, Bool.and_eq_true] at here
    have place := Nat.eq_of_beq_eq_true here.2
    have inside := Nat.ne_of_lt (Nat.blt_eq.mp here.1)
    rw [place] at inside
    simp only [Leaf.place] at place inside
    have sound := Graph.leaf_sound wf right tidy transpose (means := means) halfSmall lane place inside
      (by rw [placeOf_tag (by omega)]; exact supplied)
    rw [SymPoint.after_vgpr found]
    exact (Meaning.at_place (by omega) (by omega)).mp sound
  · cases here

/-- The registers that the next run starts with hold the numbers of queries. -/
theorem SymRegs.givesQueries_sound (wf : last.regs.graph.Wf) (right : table.Right last.regs.graph env)
    {held : List (VReg × Nat × Nat)} (gives : last.regs.givesQueries table held = true) {tag : Nat} {number : Nat → ℚ}
    (loads : ∀ entry ∈ table.loads, entry.2.tensor = tag → ∀ lane : Fin 64,
      F32.number? (last.regs.graph.value env entry.1 lane) = some
          (number ((Lanes.lane entry.2.column lane + entry.2.delta) / 4))) :
    ∀ entry ∈ held, entry.2.1 = tag → ∀ lane : Fin 64,
      F32.number? ((last.after env).regs.vgpr entry.1)[lane] = some (number (rightRow entry.2.2 lane)) := by
  intro entry listed same lane
  have here := List.all_eq_true.mp gives entry listed
  split at here
  · rename_i id found
    split at here
    · rename_i load there
      rw [Bool.and_eq_true] at here
      have tensor := (Nat.eq_of_beq_eq_true here.1).trans same
      have row := Nat.eq_of_beq_eq_true (List.all_eq_true.mp here.2 lane (List.mem_range.mpr lane.isLt))
      have value := loads _ (entryOf_mem there) tensor lane
      rw [Graph.enabled_sound wf right] at value
      rw [SymPoint.after_vgpr found, value, ← row]
    · cases here
  · cases here

/-! ### Masks -/

theorem SymRegs.maskIn_sound (wf : last.regs.graph.Wf) (right : table.Right last.regs.graph env) {pair : SReg × SReg}
    {node : Node} (found : last.regs.maskIn table pair = some node) :
    ∃ condition, last.regs.graph.get condition = some node ∧ ∀ lane : Fin 64,
      (maskOf ((last.after env).regs.sgpr pair.1) ((last.after env).regs.sgpr pair.2))[lane] =
        (last.regs.graph.value env condition lane != 0) := by
  unfold SymRegs.maskIn at found
  split at found
  · rename_i low high lowAt highAt
    split at found
    · rename_i condition condition' lowNode highNode
      cases same : condition.beq condition' with
      | false => rw [same] at found; cases found
      | true =>
        rw [same, cond_true] at found
        obtain rfl := Nat.eq_of_beq_eq_true same
        refine ⟨_, found, fun lane => ?_⟩
        rw [SymPoint.after_sgpr lowAt, SymPoint.after_sgpr highAt, Graph.value_of_get env wf lowNode,
          Graph.value_of_get env wf highNode, Graph.enabled_sound wf right lane]
        simp only [Op.eval, List.map_cons, List.map_nil]
        exact Simplify.mask_halves _ lane
    · cases found
  · cases found

theorem SymRegs.masksInfinite_sound (wf : last.regs.graph.Wf) (right : table.Right last.regs.graph env) {sums : Nat}
    {pair : SReg × SReg} (masks : last.regs.masksInfinite table sums pair = true)
    (loads : ∀ entry ∈ table.loads, entry.2.tensor = sums → ∀ lane : Fin 64,
      ∃ number, F32.number? (last.regs.graph.value env entry.1 lane) = some number) (lane : Fin 64) :
    (maskOf ((last.after env).regs.sgpr pair.1) ((last.after env).regs.sgpr pair.2))[lane] = false := by
  unfold SymRegs.masksInfinite at masks
  split at masks
  · rename_i infinity sum found
    obtain ⟨condition, node, mask⟩ := SymRegs.maskIn_sound wf right found
    rw [Bool.and_eq_true] at masks
    obtain ⟨number, known, same⟩ := (Option.any_eq_true _ _).mp masks.1
    rw [Nat.eq_of_beq_eq_true same] at known
    obtain ⟨load, there, tensor⟩ := (Option.any_eq_true _ _).mp masks.2
    obtain ⟨value, finite⟩ := loads _ (entryOf_mem there) (Nat.eq_of_beq_eq_true tensor) lane
    rw [Graph.enabled_sound wf right lane] at finite
    rw [mask, Graph.value_of_get env wf node]
    show (flag (F32.equal (last.regs.graph.value env infinity lane) (last.regs.graph.value env sum lane)) != 0) = false
    rw [Graph.value_of_get env wf (Graph.const?_get known)]
    show (flag (F32.equal 0xff800000 _) != 0) = false
    rw [not_infinite finite]
    rfl
  · cases masks

theorem SymRegs.masksQueries_sound {atoms : Nat → Word} {forms : Log (Option Wide)} (wf : last.regs.graph.Wf)
    (right : table.Right last.regs.graph env) (known : Wide.Known? atoms env last.regs.graph forms)
        {block rows wave : Nat}
    {pair : SReg × SReg} (masks : last.regs.masksQueries table forms block rows wave pair = true)
    (few : 64 * (atoms block).toNat + 64 ≤ 2 ^ 31) (small : (atoms rows).toNat < 2 ^ 31) (lane : Fin 64) :
    (maskOf ((last.after env).regs.sgpr pair.1) ((last.after env).regs.sgpr pair.2))[lane] =
      decide (64 * (atoms block).toNat + rightRow wave lane < (atoms rows).toNat) := by
  unfold SymRegs.masksQueries at masks
  split at masks
  · rename_i row limit found
    obtain ⟨condition, node, mask⟩ := SymRegs.maskIn_sound wf right found
    rw [Bool.and_eq_true, beq_iff_eq] at masks
    have bound := masks.1
    have masks := masks.2
    split at masks
    · rename_i digit atom factor form
      simp only [Bool.and_eq_true] at masks
      obtain ⟨same, scaled, packed, near⟩ := masks
      obtain rfl := Nat.eq_of_beq_eq_true same
      rw [Nat.eq_of_beq_eq_true scaled] at form
      have near := Nat.eq_of_beq_eq_true (List.all_eq_true.mp near lane (List.mem_range.mpr lane.isLt))
      have less := below_rows known form bound packed few small lane (near ▸ rightRow_small wave lane)
      rw [mask, Graph.value_of_get env wf node]
      show (flag ((last.regs.graph.value env row lane).slt (last.regs.graph.value env limit lane)) != 0) = _
      rw [less, near]
      cases decide (64 * (atoms atom).toNat + rightRow wave lane < (atoms rows).toNat) <;> rfl
    · cases masks
  · cases masks

/-! ### Stores -/

variable {G : Graph}

theorem Graph.converted_sound (wf : G.Wf) (right : table.Right G env) : ∀ (fuel : Nat) (lane : Fin 64) (id half : Nat)
    (found : Nat × Id), half < 2 → G.converted table fuel lane id half = some found → ∃ source : Fin 64,
      found.1 = source.val ∧ G.halfOf env id lane half = F32.toBf16 .gfx950 (G.value env found.2 source)
  | 0, _, _, _, _, _, same => by cases same
  | fuel + 1, lane, id, half, found, small, same => by
    unfold Graph.converted at same
    split at same
    · rename_i condition a b node
      split at same
      · rename_i number known
        have value := select_value (env := env) wf node lane
        rw [right.lane known] at same
        by_cases zero : G.value env condition lane = 0
        · rw [zero] at same
          obtain ⟨source, at_, half_⟩ := converted_sound wf right fuel lane b half found small same
          exact ⟨source, at_, by rw [← half_, Graph.halfOf, value, ite_eq_left zero, Graph.halfOf]⟩
        · have other : (G.value env condition lane).toNat.beq 0 = false :=
            Bool.eq_false_iff.mpr fun same => zero (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true same))
          rw [other, cond_false] at same
          obtain ⟨source, at_, half_⟩ := converted_sound wf right fuel lane a half found small same
          exact ⟨source, at_, by rw [← half_, Graph.halfOf, value, ite_eq_right zero, Graph.halfOf]⟩
      · cases same
    · rename_i a node
      have swapped : (Fin.ofNat 64 (lane.val + 32)).val = (lane.val + 32) % 64 := rfl
      rw [← swapped] at same
      obtain ⟨source, at_, half_⟩ := converted_sound wf right fuel (Fin.ofNat 64 (lane.val + 32)) a half found small
          same
      refine ⟨source, at_, ?_⟩
      rw [← half_, Graph.halfOf, Graph.value_of_get env wf node]
      rfl
    · rename_i a b node
      cases same
      have both := cvtPk_halves .gfx950 (G.value env a lane) (G.value env b lane)
      refine ⟨lane, rfl, ?_⟩
      dsimp only
      rw [Graph.enabled_sound wf right, Graph.halfOf, Graph.value_of_get env wf node]
      have halves : half = 0 ∨ half = 1 := by omega
      rcases halves with rfl | rfl
      · exact both.1
      · exact both.2
    · cases same

/-- The number that a lane stores, by the value of its sum. -/
def scaledWord (env : Env) : Option SReg → Word → Word
  | none, word => word
  | some register, word => F32.mul .gfx950 (env.regs.sgpr register) word

theorem Graph.scaledBy_sound (wf : G.Wf) (right : table.Right G env) {scale : Option SReg} {source : Id → Bool}
    {id : Id}
    (scaled : G.scaledBy table scale source id = true) (lane : Fin 64) :
    ∃ sum, source sum = true ∧ G.value env id lane = scaledWord env scale (G.value env sum lane) := by
  cases scale with
  | none => exact ⟨id, scaled, rfl⟩
  | some register =>
    unfold Graph.scaledBy at scaled
    dsimp only at scaled
    split at scaled
    · rename_i factor value node
      rw [Bool.and_eq_true] at scaled
      refine ⟨_, scaled.2, ?_⟩
      rw [Graph.value_of_get env wf node, Graph.enabled_sound wf right]
      show F32.mul .gfx950 (G.value env factor lane) (G.value env value lane) = _
      rw [Graph.isSgpr_value env wf scaled.1]
      rfl
    · cases scaled

/-- The half word of a sum in a stored word. -/
structure StoresSum (G : Graph) (env : Env) (sites : List ElementSite) (tensor : RowTensor) (row column : Nat)
    (half : Half) :
    Prop where
  found : ∃ site ∈ sites, site.stores = true ∧ site.place.buffer = tensor ∧ ∃ lane : Fin 64,
    Lanes.lane site.place.digit lane = row ∧ ∃ word ∈ site.words,
      (Lanes.lane site.place.column lane + word.1) / 2 + column % 2 = column ∧
        G.halfOf env word.2 lane (column % 2) = half

theorem Graph.stores_sound (wf : G.Wf) (right : table.Right G env) {sites : List ElementSite} {tensor : RowTensor}
    {wave : Nat}
    {scale : Option SReg} {source : Nat → Id → Bool} (stores : G.stores table sites tensor wave scale source = true)
    {position : Nat} (small : position < 32) (lane : Fin 64) : ∃ sum, source position sum = true ∧
      StoresSum G env sites tensor (sumRow wave lane) (sumColumn wave position lane)
        (F32.toBf16 .gfx950 (scaledWord env scale (G.value env sum lane))) := by
  have here := List.all_eq_true.mp (List.all_eq_true.mp stores position (List.mem_range.mpr small)) lane
    (List.mem_range.mpr lane.isLt)
  unfold Graph.storesSum at here
  simp only [force_eq] at here
  obtain ⟨site, listed, here⟩ := List.any_eq_true.mp here
  obtain ⟨storing, inLanes, here⟩ := List.any_eq_true.mp here
  obtain ⟨inSites, kind⟩ := List.mem_filter.mp listed
  rw [Bool.and_eq_true] at here kind
  obtain ⟨word, inWords, here'⟩ := List.any_eq_true.mp here.2
  rw [Bool.and_eq_true] at here'
  obtain ⟨found, converted, last⟩ := (Option.any_eq_true _ _).mp here'.2
  rw [Bool.and_eq_true] at last
  have laneSmall := lane.isLt
  have storingSmall : storing < 64 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inLanes
    omega
  obtain ⟨source', at_, half⟩ := G.converted_sound wf right 6 ⟨storing, storingSmall⟩ _ _ _ (Nat.mod_lt _ (by decide))
      converted
  obtain rfl : source' = lane := Fin.ext (at_.symm.trans (Nat.eq_of_beq_eq_true last.1))
  obtain ⟨sum, accepted, value⟩ := G.scaledBy_sound wf right last.2 source'
  exact ⟨sum, accepted, ⟨site, inSites, kind.1, of_decide_eq_true kind.2, ⟨storing, storingSmall⟩,
    Nat.eq_of_beq_eq_true here.1, word, inWords, Nat.eq_of_beq_eq_true here'.1, half.trans (by rw [value])⟩⟩

end AMDGPU.Symbolic
