import AMDGPU.Frontend.InstrCases
import AMDGPU.Frontend.ModeSpec
import AMDGPU.Frontend.ResultList
import Mathlib.Tactic.IntervalCases

/-! Every instruction of a program has the meaning of the mode in which execution reaches it. -/

namespace AMDGPU.Frontend

open Decode (Mode)

theorem flushed_successors {instr own : Instr} (made : Decode.flushed instr = .ok own) (next : Nat) :
    own.successors next = instr.successors next := by
  unfold Decode.flushed at made
  split at made
  all_goals first
    | (cases made; done)
    | (cases made; rfl)
    | (split at made <;> cases made <;> rfl)

theorem clamped_successors {instr own : Instr} (made : Decode.clamped instr = .ok own) (next : Nat) :
    own.successors next = instr.successors next := by
  unfold Decode.clamped at made
  split at made
  all_goals first
    | (cases made; done)
    | (cases made; rfl)
    | (obtain ⟨_, _, made⟩ := Result.bind_ok made; cases made; rfl)

theorem indexed_successors {vgprs : Nat} {instr own : Instr} (made : Decode.indexed vgprs instr = .ok own)
    (next : Nat) : own.successors next = instr.successors next := by
  unfold Decode.indexed at made
  split at made
  all_goals first
    | (cases made; done)
    | (cases made; rfl)
    | (obtain ⟨_, _, made⟩ := Result.bind_ok made; cases made; rfl)

theorem inMode_successors {vgprs : Nat} {mode : Mode} {instr own : Instr}
    (made : Decode.inMode vgprs mode instr = .ok own) (next : Nat) :
    own.successors next = instr.successors next := by
  unfold Decode.inMode at made
  split at made
  · exact indexed_successors made next
  obtain ⟨_, _, made⟩ := Result.bind_ok made
  obtain ⟨_, _, made⟩ := Result.bind_ok made
  obtain ⟨_, _, made⟩ := Result.bind_ok made
  have rest : ∀ middle : Instr, middle.successors next = instr.successors next →
      (match middle, Decode.field mode 4 2 with
        | .setMode offset width value _, _ => Except.ok (Instr.setMode offset width value true)
        | _, 3 => .ok middle
        | _, 0 => Decode.flushed middle
        | _, _ => .error "denormal mode of binary32") = .ok own →
      own.successors next = instr.successors next := by
    intro middle same made
    rw [← same]
    split at made
    · cases made; rfl
    · cases made; rfl
    · exact flushed_successors made next
    · cases made
  split at made
  · obtain ⟨middle, first, made⟩ := Result.bind_ok made
    exact rest middle (clamped_successors first next) made
  · obtain ⟨middle, first, made⟩ := Result.bind_ok made
    cases first
    exact rest instr rfl made

theorem modes_length (mode : Mode) (entries : Table) :
    (Decode.modes mode entries).length = entries.length := by
  induction entries generalizing mode with
  | nil => rfl
  | cons entry entries ih => unfold Decode.modes; split <;> simp_all

theorem modes_head (mode : Mode) (entry : Option (Instr × Nat)) (entries : Table) :
    (Decode.modes mode (entry :: entries))[0]? = some mode := by
  unfold Decode.modes; split <;> simp_all

/-- The mode behind an entry. -/
def modeBehind : Option (Instr × Nat) → Mode → Mode
  | some (instr, _), mode => modeAfter instr mode
  | none, mode => mode

theorem modes_step {entries : Table} {mode here : Mode} {pc : Nat} {entry : Option (Instr × Nat)}
    (found : (Decode.modes mode entries)[pc]? = some here) (own : entries[pc]? = some entry)
    (inside : pc + 1 < entries.length) :
    (Decode.modes mode entries)[pc + 1]? = some (modeBehind entry here) := by
  induction entries generalizing mode pc with
  | nil => cases own
  | cons first entries ih =>
    have shape : Decode.modes mode (first :: entries) =
        mode :: Decode.modes (modeBehind first mode) entries := by
      rcases first with _ | ⟨instr, size⟩
      · rfl
      · cases instr <;> rfl
    rw [shape] at found ⊢
    cases pc with
    | zero =>
      cases found
      cases own
      cases entries with
      | nil => simp at inside
      | cons second entries => exact modes_head _ second entries
    | succ pc => exact ih found own (by simpa using inside)

/-- Words inside an instruction do not change the mode. -/
theorem modes_gap {entries : Table} {mode here : Mode} {pc count : Nat}
    (found : (Decode.modes mode entries)[pc]? = some here)
    (gap : ∀ inside, pc ≤ inside → inside < pc + count → entries[inside]? = some none)
    (fits : pc + count < entries.length) :
    (Decode.modes mode entries)[pc + count]? = some here := by
  induction count with
  | zero => exact found
  | succ count ih =>
    have before := ih (fun inside after small => gap inside after (by omega)) (by omega)
    exact modes_step before (gap _ (by omega) (by omega)) fits

theorem moded_expected : ModedExpected := by
  intro target mode words table made
  unfold Decode.codeInMode at made
  obtain ⟨⟨raw⟩, decoded, made⟩ := Result.bind_ok made
  obtain ⟨_, entered, made⟩ := Result.bind_ok made
  dsimp only at entered made
  obtain ⟨length, _, entries⟩ := table_expected _ _ _ decoded
  have pairs := mapM_pairs made
  have size := pairs.length_eq
  rw [List.length_zipIdx, List.length_zip, modes_length, Nat.min_self] at size
  have entered : (Decode.modes mode raw)[64]?.all (· == mode) = true := by
    have := require_ok entered
    simpa using this
  refine ⟨raw, fun pc => (Decode.modes mode raw)[pc]?.getD mode, decoded, size.symm.trans length, ?_, ?_,
    fun pc => ?_⟩
  · cases raw with
    | nil => rfl
    | cons first rest => dsimp only; rw [modes_head]; rfl
  · dsimp only
    cases there : (Decode.modes mode raw)[64]? with
    | none => rfl
    | some => rw [there] at entered; simpa using entered
  by_cases inside : pc < raw.length
  swap
  · refine .inl ⟨?_, ?_⟩ <;> unfold Decode.program <;> rw [List.getElem?_eq_none (by omega)] <;> rfl
  obtain ⟨here, atHere⟩ : ∃ here, (Decode.modes mode raw)[pc]? = some here :=
    ⟨_, List.getElem?_eq_getElem (by rw [modes_length]; exact inside)⟩
  have step := (List.forall₂_iff_get.1 pairs).2 pc
    (by simpa [modes_length] using inside) (by omega)
  have atRaw : raw[pc]? = some raw[pc] := List.getElem?_eq_getElem inside
  have atTable : table[pc]? = some table[pc] := List.getElem?_eq_getElem (by omega)
  have modeHere : (Decode.modes mode raw)[pc]'(by rw [modes_length]; exact inside) = here := by
    have := List.getElem?_eq_some_iff.1 atHere
    exact this.2
  simp only [List.get_eq_getElem, List.getElem_zipIdx, List.getElem_zip, modeHere, Nat.zero_add] at step
  cases entry : raw[pc] with
  | none =>
    rw [entry] at step atRaw
    have none : none = table[pc] := Except.ok.inj step
    refine .inl ⟨by unfold Decode.program; rw [atRaw]; rfl, ?_⟩
    unfold Decode.program
    rw [atTable, ← none]
    rfl
  | some entry' =>
    obtain ⟨instr, size'⟩ := entry'
    rw [entry] at step atRaw
    dsimp only at step
    have fetchRaw : Decode.program raw pc = some (instr, size') := by
      unfold Decode.program; rw [atRaw]; rfl
    obtain ⟨sizes, _, _, gap, _⟩ := entries pc instr size' fetchRaw
    have behind : ∀ next, next = pc + size' → (Decode.program table next).isSome →
        (Decode.modes mode raw)[next]? = some (modeAfter instr here) := by
      rintro _ rfl reached
      have fits : pc + size' < raw.length := by
        obtain ⟨_, there⟩ := Option.isSome_iff_exists.1 reached
        have := (List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 there)).1
        omega
      obtain ⟨smaller, rfl⟩ : ∃ smaller, size' = smaller + 1 := ⟨size' - 1, by omega⟩
      have first := modes_step atHere atRaw (by omega)
      rw [show pc + (smaller + 1) = pc + 1 + smaller by omega]
      refine modes_gap first (fun word after small => ?_) (by omega)
      have none := gap word (by omega) (by omega)
      have short : word < raw.length := by omega
      unfold Decode.program at none
      rw [List.getElem?_eq_getElem short] at none ⊢
      exact congrArg some none
    obtain ⟨own, meaning, step, branches⟩ : ∃ own, Decode.inMode (Decode.namedVgprs raw) here instr = .ok own ∧
        some (own, size') = table[pc] ∧ ∀ distance, Decode.distance? instr = some distance →
          (Decode.modes mode raw)[((pc + size' : Nat) + distance : Int).toNat]?.all (· == here) := by
      split at step
      · rename_i distance far
        obtain ⟨_, branches, step⟩ := Result.bind_ok step
        split at step
        · cases step
        rename_i own meaning
        refine ⟨own, meaning, Except.ok.inj step, fun other same => ?_⟩
        cases far.symm.trans same
        have := require_ok branches
        simpa using this
      · rename_i near
        split at step
        · cases step
        rename_i own meaning
        exact ⟨own, meaning, Except.ok.inj step, fun other same => (near _ same).elim⟩
    have fetch : Decode.program table pc = some (own, size') := by
      unfold Decode.program
      rw [atTable, ← step]
      rfl
    refine .inr ⟨instr, own, size', fetchRaw, by dsimp only; rw [atHere]; exact meaning, fetch,
      fun next successor reached => ?_⟩
    dsimp only
    rw [atHere, Option.getD_some]
    rw [inMode_successors meaning] at successor
    suffices (Decode.modes mode raw)[next]? = some (modeAfter instr here) by rw [this]; rfl
    have jump : (Decode.modes mode raw)[next]?.all (· == here) = true →
        (Decode.modes mode raw)[next]? = some here := by
      intro same
      obtain ⟨_, there⟩ := Option.isSome_iff_exists.1 reached
      have short : next < raw.length := by
        have := (List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 there)).1
        omega
      rw [List.getElem?_eq_getElem (by rw [modes_length]; exact short)] at same ⊢
      simpa using same
    by_cases plain : isPlain instr = true
    · rw [successors_of_plain plain, List.mem_singleton] at successor
      exact behind next successor reached
    · cases instr <;> try exact absurd rfl plain
      case endpgm => simp [Instr.successors] at successor
      case branch =>
        simp only [Instr.successors, List.mem_singleton] at successor
        exact jump (successor ▸ branches _ rfl)
      case cbranch =>
        simp only [Instr.successors, List.mem_cons, List.not_mem_nil, or_false] at successor
        rcases successor with same | same
        · exact behind next same reached
        · exact jump (same ▸ branches _ rfl)

/-- No instruction of a program is empty. -/
theorem moded_size {target : Target} {mode : Mode} {words : List Nat} {table : Table}
    (made : Decode.codeInMode target mode words = .ok table) {pc size : Nat} {instr : Instr}
    (fetch : Decode.program table pc = some (instr, size)) : 0 < size := by
  obtain ⟨raw, _, decoded, _, _, _, each⟩ := moded_expected _ _ _ _ made
  rcases each pc with ⟨_, none⟩ | ⟨first, _, _, fetchRaw, _, same, _⟩
  · rw [none] at fetch; cases fetch
  · rw [same] at fetch
    cases fetch
    have := ((table_expected _ _ _ decoded).2.2 pc first _ fetchRaw).1
    omega

theorem abi_mode_expected : AbiModeExpected := by
  intro descriptor align lds abi read
  unfold Lowering.Abi.ofDescriptor at read
  split at read
  swap
  · cases read
  iterate 3 obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, denormals, read⟩ := Result.bind_ok read
  have denormals := require_ok denormals
  iterate 7 obtain ⟨_, _, read⟩ := Result.bind_ok read
  cases read
  refine ⟨_, rfl, rfl, ?_⟩
  simpa [Lowering.Abi.field, Nat.shiftRight_eq_div_pow] using denormals

theorem mode_changes_expected : ModeChangesExpected := by
  unfold ModeChangesExpected; decide +kernel

/-- A check before a result succeeds if the condition holds and the rest does. -/
theorem require_bind_iff {α : Type} {condition : Bool} {message : String} {rest : Result α} {value : α} :
    (Decode.require condition message >>= fun _ => rest) = .ok value ↔ condition = true ∧ rest = .ok value := by
  cases condition <;> simp [Decode.require, bind, Except.bind]

theorem setreg_expected : SetregExpected := by
  intro target word value rest entry scalar register offset width
  have read : Decode.instruction target word (value :: rest) =
      Decode.setreg word value >>= fun instr => .ok (instr, 2) := by
    have scalar : Decode.field word 23 9 = 0b101110100 := by
      rw [Decode.field, Nat.shiftRight_eq_div_pow]; exact scalar
    simp [Decode.instruction, scalar]
    rfl
  rw [read]
  have fields (low count : Nat) : Decode.field word low count = word / 2 ^ low % 2 ^ count := by
    rw [Decode.field, Nat.shiftRight_eq_div_pow]
  unfold Decode.setreg
  simp only [fields, bind_assoc, require_bind_iff]
  simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, pow_zero, Nat.div_one, register, offset, width, eq_comm (a := entry)]

theorem setreg_refusals_expected : SetregRefusalsExpected := by
  unfold SetregRefusalsExpected; decide +kernel

theorem mode_refusals_expected : ModeRefusalsExpected := by
  unfold ModeRefusalsExpected; decide +kernel

theorem dpp_mode_expected : DppModeExpected := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem indexing_expected : IndexingExpected := by
  unfold IndexingExpected; decide +kernel

theorem indexed_move_expected : IndexedMoveExpected := by
  intro r source limit dst src next
  obtain ⟨m0, same⟩ : ∃ m0 : Word, m0 = r.sgpr 124 &&& 0xffff0f00 ||| 0x1000 ||| r.ssrc source &&& 0xff := ⟨_, rfl⟩
  have low : m0 &&& 0xff = r.ssrc source &&& 0xff := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit inside
    rw [same]
    interval_cases bit <;> simp
  have mask : m0.extractLsb' 12 4 = 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit inside
    rw [same]
    interval_cases bit <;> simp
  have byte (a : Word) : (a &&& 0xff).toNat = a.toNat % 2 ^ 8 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have part (a : Word) (first width : Nat) : (a.extractLsb' first width).toNat = a.toNat / 2 ^ first % 2 ^ width := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have middle : m0.extractLsb' 8 4 = (r.sgpr 124).extractLsb' 8 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit inside
    rw [same]
    interval_cases bit <;> simp
  have top : m0.extractLsb' 16 16 = (r.sgpr 124).extractLsb' 16 16 := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit inside
    rw [same]
    interval_cases bit <;> simp
  have small (a : Word) : a.toNat / 2 ^ 16 % 2 ^ 16 = a.toNat / 2 ^ 16 := by have := a.isLt; omega
  refine ⟨m0, by rw [same]; rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← byte, low, byte]
  · rw [← part, mask]; rfl
  · rw [← part, middle, part]
  · rw [← small, ← part, top, part, small]
  · have read : (r.set (.s 124 m0)).sgpr m0Reg = m0 := by simp [Regs.set, m0Reg]
    have on : m0.extractLsb' 12 4 = 1 ∧ src + (r.ssrc source).toNat % 2 ^ 8 < limit ↔
        src + (r.ssrc source).toNat % 2 ^ 8 < limit := by rw [mask]; simp
    have whole (lanes : Lanes Word) : Vector.ofFn (fun lane : Fin 64 => lanes[lane]) = lanes :=
      Vector.ext fun lane inside => by simp
    unfold Instr.effect
    dsimp only
    rw [read, low, byte]
    simp only [on]
    split
    · rw [whole]; rfl
    · rfl

end AMDGPU.Frontend
