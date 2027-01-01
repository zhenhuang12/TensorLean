import AMDGPU.AITER.BwdPreprocessArithmetic
import AMDGPU.AITER.BwdPreprocessCoverSound
import AMDGPU.AITER.BwdPreprocessTree

/-!
What an accepted tree says: for an active row, a word stored to LDS has the value of the reduction of that
row, whose factors are the elements in memory. The bits of a NaN are left open, because the operands of a
sum or a product may be exchanged.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Symbolic Symbolic.Checked Symbolic.Wide
open _root_.AMDGPU.AITER.BwdPreprocess.Shared (Launch)
open _root_.AMDGPU.AITER.BwdPreprocess.Common (low_half high_half)

namespace Shape

variable {s : Shape} {l : Launch} {g : Ids} {G : Graph} {env : Env} {wave : Nat}

/-- Row `m` of the input behind argument `pointer` starts `offset` bytes after the pointer, at `base`. -/
structure InputRow (s : Shape) (l : Launch) (g : Ids) (pointer m offset base : Nat) : Prop where
  offsets : ∀ d < s.headDim, (2 * s.inputIndex l g (strides pointer) m d).toNat = offset + 2 * d
  inside : offset + 2 * s.headDim ≤ 2 ^ 31 - 1
  start : (pair (s.word l pointer) (s.word l (pointer + 1) &&& 0xffff)).toNat + offset = base

/-- Element `d` of the row in memory at `base`, or 0 behind its end. -/
def elementAt (s : Shape) (l : Launch) (base d : Nat) : Word :=
  if d < s.headDim then bf16 l.memory (base + 2 * d) else 0

/-- What a factor says about its lanes. -/
def FactorIs (s : Shape) (l : Launch) (g : Ids) (value : LaneWord) (factor : Factor) (extra : Nat)
    (word : Memory → Nat → Word) : Prop :=
  ∀ lane : Fin 64, (Lanes.lane factor.on lane = 0 → value lane = 0) ∧
    (Lanes.lane factor.on lane ≠ 0 → ∀ m offset base, m = Lanes.lane factor.m lane → m < s.preBlock →
      Active s l g m → InputRow s l g factor.pointer m offset base →
      Lanes.lane factor.d lane + factor.skip + extra < s.headDim →
        value lane = word l.memory (base + 2 * (Lanes.lane factor.d lane + factor.skip))) ∧
    (Lanes.lane factor.on lane ≠ 0 → Lanes.lane factor.m lane < s.preBlock →
      ¬Active s l g (Lanes.lane factor.m lane) → value lane = 0)

theorem wordPlaces_sound (wf : G.Wf) (small : s.preloaded ≤ 16) (entry : s.AtEntry l g env wave)
    (rows : Rows s l g) {log : Log (Option Wide)} (known : Known? (s.atoms l g) env G log) {id : Id}
    {factor : Factor} (h : s.wordPlaces G log id = some factor) :
    s.FactorIs l g (G.value env id) factor 0 fun memory address => memory.read address := by
  unfold wordPlaces at h
  split at h
  · rename_i delta low high offset records' found
    cases checks : G.const? records' == some records && (delta % 2).beq 0 with
    | false => rw [checks] at h; cases h
    | true =>
    rw [checks, Bool.cond_true] at h
    rw [Bool.and_eq_true] at checks
    obtain ⟨size, even⟩ := checks
    have even := Nat.eq_of_beq_eq_true even
    obtain ⟨pointer, isPointer, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨masked, form, h⟩ := Option.bind_eq_some_iff.mp h
    cases which : pointer.beq 0 || pointer.beq 2 with
    | false => rw [which] at h; cases h
    | true =>
    rw [which, Bool.cond_true] at h
    obtain ⟨⟨m, d⟩, placed, same⟩ := Option.map_eq_some_iff.mp h
    subst same
    obtain ⟨holds, inner, outside, stands⟩ := G.wideMasked_sound wf known form
    have stride : strides pointer + 2 < 100 := by unfold strides; split <;> omega
    have limit : ∀ lane, (G.value env records' lane).toNat = records := fun lane => by
      rw [records_value wf size, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold records; omega)
    have value : ∀ lane, G.value env id lane =
        if (G.value env offset lane).toNat + delta < records then
          l.memory.read ((pair (s.word l pointer) (s.word l (pointer + 1) &&& 0xffff)).toNat +
            (G.value env offset lane).toNat + delta) else 0 := fun lane => by
      rw [Graph.value_of_get env wf found]
      change (if _ < (G.value env records' lane).toNat then env.global.read _ else 0) = _
      rw [limit, (pointer_value wf entry small isPointer lane).1, (pointer_value wf entry small isPointer lane).2,
        entry.global]
    intro lane
    have place := inputPlace_sound rows stride stands placed lane
    unfold lanePlace at place
    dsimp only
    refine ⟨fun off => ?_, fun on row first base same inside active input fits => ?_, fun on inside none => ?_⟩
    · rw [ite_eq_left off] at place
      change records ≤ _ at place
      rw [value, ite_eq_right (by omega)]
    · rw [ite_eq_right on] at place
      subst same
      rw [value, (place inside).1 active, input.offsets _ (by omega)]
      have := input.inside
      have := input.start
      rw [ite_eq_left (by unfold records; omega)]
      exact congrArg l.memory.read (by omega)
    · rw [ite_eq_right on] at place
      have := (place inside).2 none
      rw [value, ite_eq_right (by omega)]
  · cases h

theorem halfOf_shift (wf : G.Wf) (id : Id) (lane : Fin 64) :
    G.value env (halfOf G id) lane <<< 16 = G.value env id lane <<< 16 := by
  unfold halfOf
  split
  · rename_i word old found
    rw [Graph.value_of_get env wf found]
    change _ = (NarrowLoad.value _ (G.value env word lane) (G.value env old lane)) <<< 16
    generalize G.value env word lane = x
    unfold NarrowLoad.value
    simp
    ext k inside
    have low : k - 16 < 16 := by omega
    simp [low, BitVec.getLsbD_eq_getElem (show k - 16 < 32 by omega)]
  · rfl

/-- A half of a word as an element. -/
theorem factor_sound (wf : G.Wf) (small : s.preloaded ≤ 16) (entry : s.AtEntry l g env wave)
    (rows : Rows s l g) {log : Log (Option Wide)} (known : Known? (s.atoms l g) env G log) {id : Id}
    {factor : Factor} (h : s.factor G log id = some factor) :
    s.FactorIs l g (G.value env id) factor 0 bf16 := by
  unfold Shape.factor at h
  split at h
  · rename_i word bits found
    cases mask : G.const? bits == some 0xffff0000 with
    | false => rw [mask] at h; cases h
    | true =>
    rw [mask, Bool.cond_true] at h
    obtain ⟨place, placed, rfl⟩ := Option.map_eq_some_iff.mp h
    have value : ∀ lane, G.value env id lane = 0xffff0000#32 &&& G.value env word lane := fun lane => by
      rw [Graph.value_of_get env wf found]
      change G.value env word lane &&& G.value env bits lane = _
      rw [const_value wf mask, BitVec.and_comm]
    intro lane
    have whole := wordPlaces_sound wf small entry rows known placed lane
    refine ⟨fun off => ?_, fun on m offset base same inside active input fits => ?_, fun on inside none => ?_⟩
    · rw [value, whole.1 off]; rfl
    · dsimp only at fits ⊢
      rw [value, whole.2.1 on m offset base same inside active input (by omega), high_half]
      congr 1
    · rw [value, whole.2.2 on inside none]; rfl
  · rename_i word bits found
    cases mask : G.const? bits == some 16 with
    | false => rw [mask] at h; cases h
    | true =>
    rw [mask, Bool.cond_true] at h
    have value : ∀ lane, G.value env id lane = G.value env (halfOf G word) lane <<< 16 := fun lane => by
      rw [halfOf_shift wf]
      rw [Graph.value_of_get env wf found]
      change BinOp.shl.eval (G.value env word lane) (G.value env bits lane) = _
      rw [const_value wf mask]
      rfl
    intro lane
    have whole := wordPlaces_sound wf small entry rows known h lane
    refine ⟨fun off => ?_, fun on m offset base same inside active input fits => ?_, fun on inside none => ?_⟩
    · rw [value, whole.1 off]; rfl
    · rw [value, whole.2.1 on m offset base same inside active input fits, low_half]
    · rw [value, whole.2.2 on inside none]; rfl
  · cases h

/-- An entry after the last one stays absent. -/
theorem push_above {α : Type} (index : Nat) (value : α) (log : Log α) {key : Nat} (after : index < key)
    (absent : log.get key = none) : (log.push index value).get key = none := by
  have other : key.beq index = false := by rw [Bool.eq_false_iff]; simp; omega
  have here : index.ble key = true := by simp; omega
  have single : (Log.tree 1 index (.leaf index value) log).get key = none := by
    simp [Log.get_tree, LogTree.get_leaf, here, other]
  unfold Log.push
  split
  · rename_i size low first size' low' second rest
    cases merge : size.beq size' && (low.ble index && low'.ble low)
    · exact single
    · simp only [Bool.and_eq_true, Nat.ble_eq] at merge
      have h1 : low.ble key = true := by simp; omega
      have h2 : low'.ble key = true := by simp; omega
      rw [Log.get_tree, h1, Bool.cond_true] at absent
      simp [force_eq, Log.get_tree, LogTree.get_node, h1, h2, other, absent]
  · exact single

theorem factors_get {log : Log (Option Wide)} {id : Id} {factor : Factor} (small : id < G.size)
    (h : (s.factors G log).get id = some factor) : s.factor G log id = some factor := by
  unfold factors at h
  let step := fun (factors : Log Factor) (id : Id) =>
    match s.factor G log id with
    | some factor => factors.push id factor
    | none => factors
  let made (count : Nat) : Log Factor := (List.range count).foldl step .empty
  suffices all : ∀ count, (∀ key, count ≤ key → (made count).get key = none) ∧
      ∀ key < count, ∀ factor, (made count).get key = some factor → s.factor G log key = some factor from
    (all G.size).2 id small factor h
  intro count
  induction count with
  | zero => exact ⟨fun _ _ => rfl, fun _ less => absurd less (Nat.not_lt_zero _)⟩
  | succ count previous =>
    obtain ⟨above, below⟩ := previous
    have next : made (count + 1) = step (made count) count := by
      simp only [made, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [next]
    dsimp only [step]
    split
    · rename_i last found
      refine ⟨fun key after => push_above _ _ _ after (above key (by omega)), fun key less factor h => ?_⟩
      rw [Log.get_push _ _ _ _ (by omega)] at h
      split at h
      · rename_i same; subst same; exact found.trans h
      · exact below key (by omega) factor h
    · refine ⟨fun key after => above key (by omega), fun key less factor h => ?_⟩
      by_cases same : key = count
      · rw [above key (by omega)] at h; cases h
      · exact below key (by omega) factor h

theorem isElement_sound (wf : G.Wf) (small : s.preloaded ≤ 16) (entry : s.AtEntry l g env wave)
    (rows : Rows s l g) {log : Log (Option Wide)} (known : Known? (s.atoms l g) env G log)
    {pointer m offset base : Nat} (inside : m < s.preBlock) (active : Active s l g m)
    (input : InputRow s l g pointer m offset base) {id d : Nat} {lane : Fin 64}
    (h : s.isElement G (s.factors G log) pointer id lane m d = true) :
    G.value env id lane = s.elementAt l base d := by
  unfold isElement at h
  rw [Bool.and_eq_true] at h
  obtain ⟨small', h⟩ := h
  split at h
  · cases h
  · rename_i factor found
    have made := factors_get (Nat.blt_eq.mp small') found
    have holds := factor_sound wf small entry rows known made lane
    rw [Bool.and_eq_true] at h
    obtain ⟨which, h⟩ := h
    have which := Nat.eq_of_beq_eq_true which
    subst which
    unfold elementAt
    cases off : (Lanes.lane factor.on lane).beq 0 with
    | true =>
      rw [off, Bool.cond_true] at h
      rw [holds.1 (Nat.eq_of_beq_eq_true off), ite_eq_right (Nat.not_lt.mpr (Nat.le_of_ble_eq_true h))]
    | false =>
      rw [off, Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨row, element, fits⟩ := h
      have row := Nat.eq_of_beq_eq_true row
      have element := Nat.eq_of_beq_eq_true element
      have fits : d < s.headDim := Nat.blt_eq.mp fits
      rw [ite_eq_left fits, holds.2.1 (fun zero => by rw [zero] at off; cases off) m offset base row.symm inside
        active input (by omega), element]

/-- The lanes of a row that is not active read zeros. -/
theorem isElement_zero (wf : G.Wf) (small : s.preloaded ≤ 16) (entry : s.AtEntry l g env wave)
    (rows : Rows s l g) {log : Log (Option Wide)} (known : Known? (s.atoms l g) env G log)
    {pointer m : Nat} (inside : m < s.preBlock) (none : ¬Active s l g m) {id d : Nat} {lane : Fin 64}
    (h : s.isElement G (s.factors G log) pointer id lane m d = true) : G.value env id lane = 0 := by
  unfold isElement at h
  rw [Bool.and_eq_true] at h
  obtain ⟨small', h⟩ := h
  split at h
  · cases h
  · rename_i factor found
    have holds := factor_sound wf small entry rows known (factors_get (Nat.blt_eq.mp small') found) lane
    rw [Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    cases off : (Lanes.lane factor.on lane).beq 0 with
    | true => exact holds.1 (Nat.eq_of_beq_eq_true off)
    | false =>
      rw [off, Bool.cond_false, Bool.and_eq_true] at h
      have row := Nat.eq_of_beq_eq_true h.1
      exact holds.2.2 (fun zero => by rw [zero] at off; cases off) (row ▸ inside) (row ▸ none)

theorem exactMul_comm (a b : Value) : F32.exactMul a b = F32.exactMul b a := by
  cases a <;> cases b <;> simp only [F32.exactMul, Bool.xor_comm, mul_comm]

/-- A node that moves values has the value of its source. -/
theorem source_sound (wf : G.Wf) {id a : Id} {lane : Fin 64} {lane' : Nat}
    (h : source G id lane = some (a, lane')) :
    ∃ small : lane' < 64, G.value env id lane = G.value env a ⟨lane', small⟩ := by
  have same : Fin.ofNat 64 lane.val = lane := Fin.ext (Nat.mod_eq_of_lt lane.isLt)
  unfold source at h
  split at h
  · rename_i select a found
    dsimp only at h
    rw [same, force_eq] at h
    cases inside : select.inRange lane with
    | false => rw [inside] at h; cases h
    | true =>
      rw [inside] at h
      cases h
      refine ⟨(select.source lane).isLt, ?_⟩
      rw [Graph.value_of_get env wf found]
      exact if_pos inside
  · rename_i from' a found
    cases h
    exact ⟨from'.isLt, by rw [Graph.value_of_get env wf found]; rfl⟩
  · rename_i condition a b found
    split at h
    · rename_i low high mask
      split at h
      · rename_i low' high' first second
        cases h
        refine ⟨lane.isLt, ?_⟩
        rw [Graph.value_of_get env wf found]
        change (if G.value env condition lane = 0 then G.value env b lane else G.value env a lane) = _
        have bit : G.value env condition lane =
            flag ((pair (BitVec.ofNat 32 low') (BitVec.ofNat 32 high')).getLsbD lane) := by
          rw [Graph.value_of_get env wf mask]
          change flag (maskOf (G.value env low lane) (G.value env high lane))[lane] = _
          rw [(wf.consistent env).const first, (wf.consistent env).const second]
          simp [maskOf]
        rw [bit]
        cases (pair (BitVec.ofNat 32 low') (BitVec.ofNat 32 high')).getLsbD lane <;> rfl
      · cases h
    · cases h
  · cases h

/-- A word with the value of the tree. -/
theorem agrees_sound (wf : G.Wf) {target : Target} {factors : Log Factor} {m : Nat}
    {x y : Nat → Word}
    (first : ∀ id d, ∀ lane : Fin 64, s.isElement G factors 0 id lane m d = true → G.value env id lane = x d)
    (second : ∀ id d, ∀ lane : Fin 64, s.isElement G factors 2 id lane m d = true → G.value env id lane = y d) :
    ∀ (fuel : Nat) (tree : DotTree) (id : Id) (lane : Fin 64),
      s.agrees G factors target m fuel tree id lane = true →
        F32.decode (G.value env id lane) = F32.decode (tree.eval target x y) := by
  have product : ∀ (a b d : Nat) (lane : Fin 64), s.isProduct G factors a b lane m d = true →
      F32.exactMul (F32.decode (G.value env a lane)) (F32.decode (G.value env b lane)) =
        F32.exactMul (F32.decode (x d)) (F32.decode (y d)) := by
    intro a b d lane h
    unfold isProduct at h
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨left, right⟩ | ⟨left, right⟩
    · rw [first _ _ _ left, second _ _ _ right]
    · rw [second _ _ _ left, first _ _ _ right, exactMul_comm]
  intro fuel
  induction fuel with
  | zero => intro tree id lane h; cases h
  | succ fuel step =>
    intro tree id lane h
    unfold agrees at h
    split at h
    · rename_i target' a b found
      rw [Graph.value_of_get env wf found]
      change F32.decode (F32.add target' (G.value env a lane) (G.value env b lane)) = _
      split at h
      · rename_i left right
        rw [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
        rw [F32.decode_add, DotTree.eval, F32.decode_add]
        rcases h with ⟨one, two⟩ | ⟨one, two⟩
        · rw [step _ _ _ one, step _ _ _ two]
        · rw [step _ _ _ one, step _ _ _ two, F32.addValue_comm]
      · cases h
    · rename_i target' a b found
      rw [Graph.value_of_get env wf found]
      change F32.decode (F32.mul target' (G.value env a lane) (G.value env b lane)) = _
      split at h
      · rw [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        rw [F32.decode_mul, DotTree.eval, F32.decode_mul, product _ _ _ _ h]
      · cases h
    · rename_i target' a b c found
      rw [Graph.value_of_get env wf found]
      change F32.decode (F32.fma target' (G.value env a lane) (G.value env b lane) (G.value env c lane)) = _
      split at h
      · rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
        obtain ⟨rfl, one, two⟩ := h
        rw [F32.decode_fma, DotTree.eval, F32.decode_fma, product _ _ _ _ one, step _ _ _ two]
      · cases h
    · split at h
      · rename_i a lane' moves
        obtain ⟨small, same⟩ := source_sound (env := env) wf moves
        rw [same]
        exact step tree a ⟨lane', small⟩ h
      · cases h

/-- **Stored rows.** Each word that a wave stores to LDS is the reduced sum of its row, if the row is active. -/
theorem treesOk_sound (wf : G.Wf) (small : s.preloaded ≤ 16) (entry : s.AtEntry l g env wave)
    (rows : Rows s l g) {log : Log (Option Wide)} (known : Known? (s.atoms l g) env G log)
    {target : Target} {tree : DotTree} {rowsOf : List Nat} {places : Places}
    {stores : List (Id × List (Nat × Id))}
    (h : s.treesOk G (s.factors G log) target tree rowsOf places stores wave = true)
    {store : Id × List (Nat × Id)} (member : store ∈ stores) {stored : Nat × Id} (listed : stored ∈ store.2)
    (lane : Fin 64) :
    ∃ start, places.at_ store.1 wave lane = some start ∧
      let m := rowsOf.getD ((start + stored.1) / 4) s.preBlock
      m < s.preBlock ∧ (Active s l g m → ∀ outOffset out dOutOffset dOut,
        InputRow s l g 0 m outOffset out → InputRow s l g 2 m dOutOffset dOut →
        F32.decode (G.value env stored.2 lane) =
          F32.decode (tree.eval target (s.elementAt l out) (s.elementAt l dOut))) := by
  unfold treesOk at h
  have here := List.all_eq_true.mp (List.all_eq_true.mp h store member) lane.val (List.mem_range.mpr lane.isLt)
  rw [force_eq] at here
  split at here
  · rename_i start found
    refine ⟨start, found, ?_⟩
    have here := List.all_eq_true.mp here stored listed
    rw [force_eq, Bool.and_eq_true] at here
    have inside := Nat.blt_eq.mp here.1
    exact ⟨inside, fun active _ _ _ _ first second => agrees_sound wf
      (fun _ _ _ element => isElement_sound wf small entry rows known inside active first element)
      (fun _ _ _ element => isElement_sound wf small entry rows known inside active second element)
      _ _ _ _ here.2⟩
  · cases here

end Shape

end AMDGPU.AITER.BwdPreprocess.Addresses
