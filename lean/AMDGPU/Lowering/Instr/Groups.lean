import AMDGPU.Lowering.Instr.ReduceFloatRows
import AMDGPU.Lowering.Instr.Collective
import AMDGPU.Lowering.Instr.ControlRows
import AMDGPU.Lowering.Instr.GroupsSpec
import AMDGPU.Lowering.Instr.Walk

/-! Proofs for collectives with several member masks. -/

namespace AMDGPU.Lowering.Rows

open Instr (wellSpaced maxStates)

theorem copy_pair (r : Regs) (dst src : Nat) :
    ∃ r', Run [.smov64 dst (.reg src)] r r' ∧ (∀ lane, r'.mask dst lane = r.mask src lane) ∧
      Keeps r r' [] [dst, dst + 1] := by
  refine ⟨_, run_single fun _ => rfl, fun lane => ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · rw [mask_writeS64]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2

theorem find_first (lanes : List (Fin 64)) (holds : Fin 64 → Bool) (some_ : ∃ lane ∈ lanes, holds lane = true) :
    holds ((lanes.find? holds).getD 0) = true := by
  obtain ⟨first, found⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr some_)
  rw [found]
  exact List.find?_some found

theorem first_lane (r : Regs) (dst src : Nat) (some_ : ∃ lane : Fin 64, r.exec[lane] = true) :
    ∃ r' first, Run [.readfirstlane dst src] r r' ∧ r.exec[(first : Fin 64)] = true ∧
      r'.sgpr dst = (r.vgpr src)[first] ∧ Keeps r r' [] [dst] := by
  obtain ⟨lane, on⟩ := some_
  have first := find_first (List.finRange 64) (fun lane => r.exec[lane]) ⟨lane, List.mem_finRange lane, on⟩
  refine ⟨_, _, run_single fun _ => rfl, first, ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · rw [setAll_cons, setAll_nil, sgpr_set_s, ite_eq_left rfl]
  · simp only [List.mem_singleton] at outside
    rw [setAll_cons, setAll_nil, sgpr_set_s, ite_eq_right outside]

/-- `s_andn2_b64` and its condition code. -/
theorem without_lanes (r : Regs) (dst a b : Nat) :
    ∃ r', Run [.sop64 .andn2 dst (.reg a) (.reg b)] r r' ∧
      (∀ lane, r'.mask dst lane = (r.mask a lane && !r.mask b lane)) ∧
      (r'.scc = true ↔ ∃ lane : Fin 64, (r.mask a lane && !r.mask b lane) = true) ∧
      Keeps r r' [] [dst, dst + 1] := by
  obtain ⟨r', run, lanes, keeps⟩ := without_pair r dst a b
  refine ⟨r', run, lanes, ?_, keeps⟩
  have flag : r'.scc = (r.pair a &&& ~~~r.pair b != 0) := by
    cases run with
    | cons effect rest =>
      cases rest
      have same := effect 0
      simp only [Instr.effect, Effect.regs.injEq, and_true] at same
      rw [← same, setAll_append]
      rfl
  rw [flag, bne_iff_ne]
  refine (and_ne_zero_iff _ _).trans (exists_congr fun lane => ?_)
  rw [Bool.and_eq_true, BitVec.getLsbD_not, decide_eq_true lane.isLt, Bool.true_and]
  exact and_comm

theorem mem_groupRegs (s index : Nat) : index ∈ groupRegs s ↔ s ≤ index ∧ index < s + 8 := by
  simp only [groupRegs, List.mem_map, List.mem_range]
  exact ⟨by rintro ⟨offset, small, rfl⟩; omega, fun bounds => ⟨index - s, by omega, by omega⟩⟩

def controlRegs (s : Nat) : List Nat := groupRegs s ++ [execReg, execReg + 1]

theorem mem_controlRegs (s index : Nat) :
    index ∈ controlRegs s ↔ (s ≤ index ∧ index < s + 8) ∨ index = execReg ∨ index = execReg + 1 := by
  simp only [controlRegs, List.mem_append, mem_groupRegs, List.mem_cons, List.not_mem_nil, or_false]

section Loop

variable {Out : Type} {s key : Nat} {body : List Instr} {vregs sregs : List Nat} {operands : Regs → Prop}
  {out : Regs → Fin 64 → Out} {result : RowResult Out}

/-- The masks that lanes to serve name. -/
def masksLeft (r₀ r : Regs) (key : Nat) : Finset Word :=
  (Finset.univ.filter fun lane : Fin 64 => r.exec[lane] = true).image fun lane => (r₀.vgpr key)[lane]

/-- `n` masks are left. The lanes that named another one have their results. -/
structure Serving (s key : Nat) (vregs sregs : List Nat) (operands : Regs → Prop) (out : Regs → Fin 64 → Out)
    (result : RowResult Out) (r₀ : Regs) (n : Nat) (r : Regs) : Prop where
  entered : ∀ lane : Fin 64, r.exec[lane] = true → r₀.exec[lane] = true
  closed : ∀ a b : Fin 64, r₀.exec[b] = true → (r₀.vgpr key)[a] = (r₀.vgpr key)[b] → r.exec[a] = true →
    r.exec[b] = true
  count : (masksLeft r₀ r key).card = n
  rest : ∀ lane : Fin 64, r.mask (s + 4) lane = r.exec[lane]
  saved : ∀ lane : Fin 64, r.mask (s + 6) lane = r₀.exec[lane]
  operands : operands r
  done : ∀ lane : Fin 64, r₀.exec[lane] = true → r.exec[lane] = false → result.holds (group r₀ key lane) (out r)
  idle : ∀ lane : Fin 64, r₀.exec[lane] = false → out r lane = out r₀ lane
  frame : Keeps r₀ r vregs (sregs ++ controlRegs s)

/-- What one turn does. `named` are the lanes that name the mask of the first lane to serve. -/
structure Turned (s key : Nat) (vregs sregs : List Nat) (operands : Regs → Prop) (out : Regs → Fin 64 → Out)
    (result : RowResult Out) (r : Regs) (first : Fin 64) (named : Fin 64 → Bool) (r' : Regs) : Prop where
  firstOn : r.exec[first] = true
  names : ∀ lane : Fin 64, named lane = (r.exec[lane] && decide ((r.vgpr key)[lane] = (r.vgpr key)[first]))
  exec : ∀ lane : Fin 64, r'.exec[lane] = (r.exec[lane] && !named lane)
  rest : ∀ lane : Fin 64, r'.mask (s + 4) lane = r'.exec[lane]
  saved : ∀ lane : Fin 64, r'.mask (s + 6) lane = r.mask (s + 6) lane
  scc : r'.scc = true ↔ ∃ lane : Fin 64, r'.exec[lane] = true
  operands : operands r'
  holds : result.holds named (out r')
  others : ∀ lane : Fin 64, named lane = false → out r' lane = out r lane
  keeps : Keeps r r' vregs (sregs ++ controlRegs s)

theorem equal_words (x y : Word) : (VCmp.u32 .eq).eval x y = decide (x = y) := by
  rw [equal_limit]
  exact decide_eq_decide.mpr BitVec.toNat_inj

/-- The turn up to the body. -/
theorem turn_start (free : s + 8 ≤ execReg) (r : Regs) (some_ : ∃ lane : Fin 64, r.exec[lane] = true) :
    ∃ (r' : Regs) (first : Fin 64), Run [.readfirstlane s key, .vcmp (.u32 .eq) (s + 2) (.vgpr key) (.scalar (.reg s)),
      .smov64 execReg (.reg (s + 2))] r r' ∧ r.exec[first] = true ∧
      (∀ lane : Fin 64, r'.exec[lane] = (r.exec[lane] && decide ((r.vgpr key)[lane] = (r.vgpr key)[first]))) ∧
      (∀ lane : Fin 64, r'.mask (s + 2) lane = r'.exec[lane]) ∧
      Keeps r r' [] [s, s + 2, s + 3, execReg, execReg + 1] := by
  obtain ⟨r₁, first, run₁, firstOn, chosen, keeps₁⟩ := first_lane r s key some_
  obtain ⟨r₂, run₂, match₂, keeps₂⟩ := compare_lanes (.u32 .eq) r₁ (s + 2) (.vgpr key) (.scalar (.reg s))
  obtain ⟨r₃, run₃, exec₃, keeps₃⟩ := copy_pair r₂ execReg (s + 2)
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp only [List.mem_singleton]; omega)
  have active : ∀ lane : Fin 64, r₃.exec[lane] = r₂.mask (s + 2) lane := fun lane => by rw [exec_mask, exec₃]
  refine ⟨r₃, first, (run₁.append run₂).append run₃, firstOn, fun lane => ?_, fun lane => ?_,
    ((keeps₁.append keeps₂).append keeps₃).mono (by simp) (by simp)⟩
  · have scalar : r₁.vsrc lane (.scalar (.reg s)) = r₁.sgpr s := rfl
    rw [active, match₂, e₁, equal_words, vsrc_vgpr, keeps₁.1 key (by simp), scalar, chosen]
  · rw [active]
    exact keeps₃.sameMask (s + 2) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) lane

/-- The turn after the body. -/
theorem turn_end (free : s + 8 ≤ execReg) (r : Regs) :
    ∃ r' : Regs, Run [.smov64 execReg (.reg (s + 4)), .sop64 .andn2 (s + 4) (.reg execReg) (.reg (s + 2)),
      .smov64 execReg (.reg (s + 4))] r r' ∧
      (∀ lane : Fin 64, r'.exec[lane] = (r.mask (s + 4) lane && !r.mask (s + 2) lane)) ∧
      (∀ lane : Fin 64, r'.mask (s + 4) lane = r'.exec[lane]) ∧
      (r'.scc = true ↔ ∃ lane : Fin 64, r'.exec[lane] = true) ∧
      Keeps r r' [] [s + 4, s + 5, execReg, execReg + 1] := by
  obtain ⟨r₅, run₅, exec₅, keeps₅⟩ := copy_pair r execReg (s + 4)
  obtain ⟨r₆, run₆, rest₆, scc₆, keeps₆⟩ := without_lanes r₅ (s + 4) execReg (s + 2)
  obtain ⟨r₇, run₇, exec₇, keeps₇⟩ := copy_pair r₆ execReg (s + 4)
  have scc₇ : r₇.scc = r₆.scc := by
    cases run₇ with
    | cons effect rest =>
      cases rest
      have same := effect 0
      simp only [Instr.effect, Effect.regs.injEq, and_true] at same
      rw [← same]
      rfl
  have match₅ : ∀ lane, r₅.mask (s + 2) lane = r.mask (s + 2) lane :=
    keeps₅.sameMask (s + 2) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have active : ∀ lane : Fin 64, r₇.exec[lane] = r₆.mask (s + 4) lane := fun lane => by rw [exec_mask, exec₇]
  refine ⟨r₇, (run₅.append run₆).append run₇, fun lane => ?_, fun lane => ?_, ?_,
    ((keeps₅.append keeps₆).append keeps₇).mono (by simp) ?_⟩
  · rw [active, rest₆, exec₅, match₅]
  · rw [active]
    exact keeps₇.sameMask (s + 4) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) lane
  · rw [scc₇, scc₆]
    exact exists_congr fun lane => by rw [active, rest₆]
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    omega

theorem control_sub (list : List Nat) (inside : ∀ index ∈ list,
    (s ≤ index ∧ index < s + 8) ∨ index = execReg ∨ index = execReg + 1) : list ⊆ controlRegs s :=
  fun index member => (mem_controlRegs s index).mpr (inside index member)

theorem group_turned (free : s + 8 ≤ execReg) (row : RowBody s key body vregs sregs operands out result)
    (r : Regs) (some_ : ∃ lane : Fin 64, r.exec[lane] = true) (ready : operands r)
    (left : ∀ lane : Fin 64, r.mask (s + 4) lane = r.exec[lane]) :
    ∃ r' first named, Run (groupTurn s key body) r r' ∧
      Turned s key vregs sregs operands out result r first named r' := by
  obtain ⟨r₃, first, run₃, firstOn, exec₃, match₃, keeps₃⟩ := turn_start (key := key) free r some_
  have early : Keeps r r₃ [] (controlRegs s) := keeps₃.mono (by simp) (control_sub _ (by
    intro index member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    omega))
  have on₃ : ∃ lane : Fin 64, r₃.exec[lane] = true := ⟨first, by rw [exec₃, firstOn, decide_eq_true rfl]; rfl⟩
  obtain ⟨r₄, run₄, operands₄, results₄, others₄, keeps₄⟩ := row.run r₃ (row.operands _ _ early ready) on₃
  obtain ⟨r₇, run₇, exec₇, rest₇, scc₇, keeps₇⟩ := turn_end (s := s) free r₄
  have late : Keeps r₄ r₇ [] (controlRegs s) := keeps₇.mono (by simp) (control_sub _ (by
    intro index member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    omega))
  have body : ∀ low, s ≤ low → low + 1 < s + 8 → ∀ lane, r₄.mask low lane = r₃.mask low lane := by
    intro low above below
    exact keeps₄.sameMask low (row.control low ((mem_controlRegs s low).mpr (by omega)))
      (row.control (low + 1) ((mem_controlRegs s (low + 1)).mpr (by omega)))
  have outs : out r₇ = out r₄ := row.out _ _ late
  have outs₃ : out r₃ = out r := row.out _ _ early
  obtain ⟨named, isNamed⟩ : ∃ named : Fin 64 → Bool, (fun lane : Fin 64 => r₃.exec[lane]) = named := ⟨_, rfl⟩
  have each : ∀ lane : Fin 64, r₃.exec[lane] = named lane := fun lane => congrFun isNamed lane
  rw [isNamed, ← outs] at results₄
  have run := (run₃.append run₄).append run₇
  have execs : ∀ lane : Fin 64, r₇.exec[lane] = (r.exec[lane] && !named lane) := by
    intro lane
    have kept := keeps₃.sameMask (s + 4) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) lane
    rw [exec₇, body (s + 4) (by omega) (by omega), body (s + 2) (by omega) (by omega), match₃, each, kept, left]
  have saves : ∀ lane : Fin 64, r₇.mask (s + 6) lane = r.mask (s + 6) lane := by
    intro lane
    rw [keeps₇.sameMask (s + 6) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), body (s + 6) (by omega) (by omega)]
    exact keeps₃.sameMask (s + 6) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) lane
  have others : ∀ lane : Fin 64, named lane = false → out r₇ lane = out r lane := fun lane off => by
    rw [outs, others₄ lane ((each lane).trans off), outs₃]
  have names : ∀ lane : Fin 64, named lane = (r.exec[lane] && decide ((r.vgpr key)[lane] = (r.vgpr key)[first])) :=
    fun lane => (each lane).symm.trans (exec₃ lane)
  have keeps : Keeps r r₇ vregs (sregs ++ controlRegs s) := by
    refine ((early.append keeps₄).append late).mono (by simp) ?_
    intro index member
    rw [List.mem_append]
    exact (List.mem_append.mp member).elim (fun before => (List.mem_append.mp before).symm) .inr
  exact ⟨r₇, first, named, run, ⟨firstOn, names, execs, rest₇, saves, scc₇, row.operands _ _ late operands₄, results₄,
    others, keeps⟩⟩

/-- One mask fewer is left. -/
theorem turn_count (r₀ r r' : Regs) (first : Fin 64) (named : Fin 64 → Bool) (firstOn : r.exec[first] = true)
    (names : ∀ lane : Fin 64, named lane = (r.exec[lane] && decide ((r₀.vgpr key)[lane] = (r₀.vgpr key)[first])))
    (exec : ∀ lane : Fin 64, r'.exec[lane] = (r.exec[lane] && !named lane)) :
    (masksLeft r₀ r' key).card = (masksLeft r₀ r key).card - 1 := by
  have member : (r₀.vgpr key)[first] ∈ masksLeft r₀ r key :=
    Finset.mem_image.mpr ⟨first, Finset.mem_filter.mpr ⟨Finset.mem_univ _, firstOn⟩, rfl⟩
  rw [← Finset.card_erase_of_mem member]
  refine congrArg Finset.card (Finset.ext fun word => ?_)
  simp only [masksLeft, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    exec, names]
  constructor
  · rintro ⟨lane, on, rfl⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at on
    obtain ⟨on, off | apart⟩ := on
    · exact absurd (off.symm.trans on) (by decide)
    · exact ⟨apart, lane, on, rfl⟩
  · rintro ⟨apart, lane, on, rfl⟩
    exact ⟨lane, by rw [on, decide_eq_false apart]; rfl, rfl⟩

theorem serving_step {r₀ r r' : Regs} {n : Nat} {first : Fin 64} {named : Fin 64 → Bool}
    (fixed : key ∉ vregs) (serving : Serving s key vregs sregs operands out result r₀ (n + 1) r)
    (turned : Turned s key vregs sregs operands out result r first named r') :
    Serving s key vregs sregs operands out result r₀ n r' := by
  have keys : r.vgpr key = r₀.vgpr key := serving.frame.1 key fixed
  have names : ∀ lane : Fin 64, named lane =
      (r.exec[lane] && decide ((r₀.vgpr key)[lane] = (r₀.vgpr key)[first])) := fun lane => by
    rw [turned.names, keys]
  have off : ∀ lane : Fin 64, r.exec[lane] = false → named lane = false := fun lane gone => by
    rw [names, gone, Bool.false_and]
  refine ⟨fun lane on => ?_, fun a b on same onA => ?_, ?_, turned.rest, fun lane => ?_, turned.operands,
    fun lane on gone => ?_, fun lane never => ?_, ?_⟩
  · rw [turned.exec, Bool.and_eq_true] at on
    exact serving.entered lane on.1
  · rw [turned.exec, names, Bool.and_eq_true] at onA ⊢
    have still := serving.closed a b on same onA.1
    refine ⟨still, ?_⟩
    rw [still, ← same]
    rw [onA.1] at onA
    exact onA.2
  · rw [turn_count r₀ r r' first named turned.firstOn names turned.exec, serving.count]
    rfl
  · rw [turned.saved, serving.saved]
  · cases before : r.exec[lane] with
    | false =>
      refine result.only _ (out r) _ (fun other inside => ?_) (serving.done lane on before)
      simp only [group, Bool.and_eq_true, decide_eq_true_eq] at inside
      have away : r.exec[other] = false := by
        by_contra still
        rw [Bool.not_eq_false] at still
        exact absurd (before.symm.trans (serving.closed other lane on inside.2 still)) (by decide)
      exact (turned.others other (off other away)).symm
    | true =>
      have here : (r₀.vgpr key)[lane] = (r₀.vgpr key)[first] := by
        rw [turned.exec, before, Bool.true_and, Bool.not_eq_false', names, Bool.and_eq_true, decide_eq_true_eq] at gone
        exact gone.2
      have same : named = group r₀ key lane := by
        funext other
        rw [names]
        apply Bool.eq_iff_iff.mpr
        simp only [group, Bool.and_eq_true, decide_eq_true_eq, here]
        exact ⟨fun both => ⟨serving.entered other both.1, both.2⟩, fun both =>
          ⟨serving.closed lane other both.1 (here.trans both.2.symm) before, both.2⟩⟩
      rw [← same]
      exact turned.holds
  · have gone : r.exec[lane] = false := by
      by_contra still
      rw [Bool.not_eq_false] at still
      exact absurd (never.symm.trans (serving.entered lane still)) (by decide)
    rw [turned.others lane (off lane gone)]
    exact serving.idle lane never
  · exact (serving.frame.append turned.keeps).mono (by simp) (by simp)

theorem group_turn (free : s + 8 ≤ execReg) (row : RowBody s key body vregs sregs operands out result)
    (r₀ : Regs) (n : Nat) (r : Regs) (serving : Serving s key vregs sregs operands out result r₀ (n + 1) r) :
    ∃ r', Run (groupTurn s key body) r r' ∧ Serving s key vregs sregs operands out result r₀ n r' ∧
      (r'.scc = true ↔ n ≠ 0) := by
  have some_ : ∃ lane : Fin 64, r.exec[lane] = true := by
    obtain ⟨word, member⟩ := Finset.card_pos.mp (by rw [serving.count]; omega : 0 < (masksLeft r₀ r key).card)
    obtain ⟨lane, inside, -⟩ := Finset.mem_image.mp member
    exact ⟨lane, (Finset.mem_filter.mp inside).2⟩
  obtain ⟨r', first, named, run, turned⟩ := group_turned free row r some_ serving.operands serving.rest
  have after := serving_step row.key serving turned
  refine ⟨r', run, after, ?_⟩
  rw [turned.scc, ← after.count, Finset.card_ne_zero, masksLeft, Finset.image_nonempty, Finset.filter_nonempty_iff]
  exact exists_congr fun lane => ⟨fun on => ⟨Finset.mem_univ _, on⟩, And.right⟩

theorem serving_start (free : s + 8 ≤ execReg) (row : RowBody s key body vregs sregs operands out result)
    (r₀ : Regs) (ready : operands r₀) : ∃ r, Run (groupStart s) r₀ r ∧
      Serving s key vregs sregs operands out result r₀ (masksLeft r₀ r₀ key).card r := by
  obtain ⟨r₁, run₁, saved, keeps₁⟩ := copy_pair r₀ (s + 6) execReg
  obtain ⟨r₂, run₂, rest, keeps₂⟩ := copy_pair r₁ (s + 4) execReg
  have both := keeps₁.append keeps₂
  have small : Keeps r₀ r₂ [] (groupRegs s ++ [execReg, execReg + 1]) := by
    refine both.mono (by simp) ?_
    intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    change index ∈ controlRegs s
    rw [mem_controlRegs]
    omega
  have e₁ : r₁.exec = r₀.exec := keeps₁.sameExec
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have same : r₂.exec = r₀.exec := (keeps₂.sameExec
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans e₁
  have execs : ∀ lane : Fin 64, r₂.exec[lane] = r₀.exec[lane] := fun lane => by rw [same]
  have outs : out r₂ = out r₀ := row.out _ _ small
  have restored : ∀ lane : Fin 64, r₂.mask (s + 4) lane = r₂.exec[lane] := fun lane => by
    rw [rest, ← exec_mask, e₁, same]
  have saves : ∀ lane : Fin 64, r₂.mask (s + 6) lane = r₀.exec[lane] := fun lane => by
    rw [keeps₂.sameMask (s + 6) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), saved, exec_mask]
  have count : (masksLeft r₀ r₂ key).card = (masksLeft r₀ r₀ key).card := by simp only [masksLeft, execs]
  have frame : Keeps r₀ r₂ vregs (sregs ++ controlRegs s) :=
    small.mono (by simp) (fun index member => List.mem_append_right _ member)
  refine ⟨r₂, run₁.append run₂, ?_⟩
  constructor
  case entered => exact fun lane on => (execs lane).symm.trans on
  case closed => exact fun _ b on _ _ => (execs b).trans on
  case count => exact count
  case rest => exact restored
  case saved => exact saves
  case operands => exact row.operands _ _ small ready
  case done => exact fun lane on off => absurd ((execs lane).symm.trans off |>.symm.trans on) (by decide)
  case idle => exact fun lane _ => congrFun outs lane
  case frame => exact frame

end Loop

theorem group_loop_expected : GroupLoopExpected := by
  intro program target s key start top bottom stop body vregs sregs operands out result free row enter loop
    leave w running here ready some_
  obtain ⟨r₁, run₁, serving⟩ := serving_start free row w.regs ready
  obtain ⟨n, count⟩ : ∃ n, (masksLeft w.regs w.regs key).card = n + 1 := by
    obtain ⟨lane, on⟩ := some_
    refine Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨(w.regs.vgpr key)[lane], ?_⟩)
    exact Finset.mem_image.mpr ⟨lane, Finset.mem_filter.mpr ⟨Finset.mem_univ _, on⟩, rfl⟩
  rw [count] at serving
  obtain ⟨paddedRun, spaced₁, -⟩ := padded_expected target _ _ _ run₁
  have walk₁ := (paddedRun.append (run_idle maxStates r₁)).walk enter w running here rfl
  obtain ⟨list, r₂, walk₂, ended, spaced₂⟩ := loop_expected program target top bottom _ loop _
    (group_turn free row w.regs) n { w with regs := r₁, pc := top } running rfl serving
  obtain ⟨r₃, run₃, exec₃, keeps₃⟩ := copy_pair r₂ execReg (s + 6)
  have walk₃ := ((run_idle maxStates r₂).append run₃).walk leave
    { w with regs := r₂, pc := bottom } running rfl rfl
  have none : ∀ lane : Fin 64, r₂.exec[lane] = false := by
    intro lane
    by_contra on
    rw [Bool.not_eq_false] at on
    have := Finset.card_eq_zero.mp ended.count
    have member : (w.regs.vgpr key)[lane] ∈ masksLeft w.regs r₂ key :=
      Finset.mem_image.mpr ⟨lane, Finset.mem_filter.mpr ⟨Finset.mem_univ _, on⟩, rfl⟩
    rw [this] at member
    cases member
  have last : Keeps r₂ r₃ [] (groupRegs s ++ [execReg, execReg + 1]) :=
    keeps₃.mono (by simp) (fun index member => List.mem_append_right _ member)
  have execs : ∀ lane : Fin 64, r₃.exec[lane] = w.regs.exec[lane] := fun lane => by
    rw [exec_mask, exec₃, ended.saved]
  have pairs : r₃.pair execReg = w.regs.pair execReg := by
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    have := execs ⟨i, bound⟩
    rwa [exec_get, exec_get] at this
  refine ⟨_, r₃, (walk₁.append walk₂).append walk₃, ?_, row.operands _ _ last ended.operands, ?_,
    fun lane on => ?_, fun lane off => ?_, fun index outside => ?_, fun index outside => ?_⟩
  · rw [← List.append_assoc]
    exact joined_expected target _ _ (joined_expected target _ _ spaced₁ spaced₂) rfl
  · simp only [Regs.exec, pairs]
  · rw [row.out _ _ last]
    exact ended.done lane on (none lane)
  · rw [row.out _ _ last]
    exact ended.idle lane off
  · exact (last.1 index (by simp)).trans (ended.frame.1 index outside)
  · by_cases special : index = execReg ∨ index = execReg + 1
    · have both := (pair_eq_iff_of r₃ w.regs execReg).mp pairs
      rcases special with rfl | rfl
      · exact both.1
      · exact both.2
    · rw [List.mem_append, not_or] at outside
      have away : index ∉ controlRegs s := by
        simp only [controlRegs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        exact fun member => member.elim outside.2 special
      exact (last.2 index away).trans (ended.frame.2 index (by
        rw [List.mem_append]
        exact fun member => member.elim outside.1 away))
where
  pair_eq_iff_of (r r' : Regs) (low : Nat) :
      r.pair low = r'.pair low ↔ r.sgpr low = r'.sgpr low ∧ r.sgpr (low + 1) = r'.sgpr (low + 1) := by
    constructor
    · intro same
      have lower := congrArg (BitVec.extractLsb' 0 32) same
      have upper := congrArg (BitVec.extractLsb' 32 32) same
      simp only [Regs.pair, append_low, append_high] at lower upper
      exact ⟨lower, upper⟩
    · rintro ⟨lower, upper⟩
      simp only [Regs.pair, lower, upper]

theorem group_members_expected : GroupMembersExpected := by
  intro r key live mask own agree lane other on near
  apply Bool.eq_iff_iff.mpr
  simp only [group, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨active, same⟩
    obtain ⟨alive, bit⟩ := own other active
    exact ⟨alive, by change (r.vgpr key)[lane].getLsbD _ = true; rw [← same]; exact bit⟩
  · rintro ⟨alive, bit⟩
    exact agree lane other on alive near bit

/-! ### The rows as bodies -/

theorem members_of (r : Regs) (lane : Fin 64) : membersOf (fun lane => r.exec[lane]) lane = members r lane := rfl

/-- Registers outside the control registers of the loop. -/
theorem control_vsrc (s : Nat) (source : VSrc) (apart : sourceApart s source) (r r' : Regs)
    (keeps : Keeps r r' [] (groupRegs s ++ [execReg, execReg + 1])) (lane : Fin 64) :
    r'.vsrc lane source = r.vsrc lane source := by
  refine keeps.sameSource source (by simp) (fun index same member => ?_) lane
  have := (mem_controlRegs s index).mp member
  have := apart index same
  omega

theorem control_mask (s low : Nat) (apart : pairApart s low) (below : low + 1 < execReg) (r r' : Regs)
    (keeps : Keeps r r' [] (groupRegs s ++ [execReg, execReg + 1])) (lane : Fin 64) :
    r'.mask low lane = r.mask low lane := by
  unfold pairApart at apart
  refine keeps.sameMask low (fun member => ?_) (fun member => ?_) lane <;>
    have := (mem_controlRegs s _).mp member <;> omega

theorem control_free (s key : Nat) (t : Scratch) (apart : LoopApart s key t) (index : Nat)
    (member : index ∈ groupRegs s ++ [execReg, execReg + 1]) : index ∉ t.sregs := by
  have := (mem_controlRegs s index).mp member
  obtain ⟨apart, low, free, -⟩ := apart
  rw [mem_sregs]
  omega

theorem key_free (s key : Nat) (t : Scratch) (apart : LoopApart s key t) : key ∉ t.vregs := by
  rw [mem_vregs]
  have := apart.2.2.2
  omega

theorem vote_groups_expected : VoteGroupsExpected := by
  intro vote t s key dst p holds apart dstApart dstLow pApart pLow pairs dstLoop pLoop
  unfold Scratch.Apart at dstApart pApart
  refine ⟨fun r ready _ => ?_, key_free s key t apart, fun index member => ?_, fun r r' keeps ready lane => ?_,
    fun r r' keeps => funext fun lane => ?_⟩
  · obtain ⟨r', run, result, keeps⟩ := vote_row_expected vote t dst p r dstApart dstLow apart.2.2.1
    refine ⟨r', run, fun lane => ?_, fun lane on => ?_, fun lane off => ?_, keeps⟩
    · rw [← ready lane]
      refine keeps.sameMask p ?_ ?_ lane <;> simp only [List.mem_cons, mem_sregs] <;> omega
    · dsimp only at on ⊢
      rw [result lane, on, ite_eq_left rfl, members_of]
      simp only [ready]
    · rw [result lane, off]
      rfl
  · have := control_free s key t apart index member
    have := (mem_controlRegs s index).mp member
    unfold pairApart at dstLoop
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by assumption⟩
  · rw [control_mask s p pLoop pLow r r' keeps, ready]
  · exact control_mask s dst dstLoop dstLow r r' keeps lane

theorem ballot_groups_expected : BallotGroupsExpected := by
  intro t s key dst p holds apart avoids keyDst pApart pLow pLoop
  unfold Scratch.Apart at pApart
  refine ⟨fun r ready _ => ?_, ?_, control_free s key t apart, fun r r' keeps ready lane => ?_,
    fun r r' keeps => funext fun lane => by rw [keeps.1 dst (by simp)]⟩
  · obtain ⟨r', value, run, writes, result, keeps⟩ := ballot_row_expected t dst p r avoids apart.2.2.1
    refine ⟨r', run, fun lane => ?_, fun lane on => ?_, fun lane off => ?_, keeps⟩
    · rw [← ready lane]
      refine keeps.sameMask p ?_ ?_ lane <;> simp only [mem_sregs] <;> omega
    · dsimp only at on ⊢
      rw [writes.active lane on, result lane, members_of]
      simp only [ready]
    · rw [writes lane, off]
      rfl
  · simp only [List.mem_cons, not_or]
    exact ⟨keyDst, key_free s key t apart⟩
  · rw [control_mask s p pLoop pLow r r' keeps, ready]

theorem elect_groups_expected : ElectGroupsExpected := by
  intro t s key dst p apart avoids keyDst pApart pLow pLoop
  refine ⟨fun r _ _ => ?_, ?_, fun index member => ?_, fun _ _ _ _ => trivial, fun r r' keeps => funext fun lane => ?_⟩
  · obtain ⟨r', leader, run, chosen, value, idle, flag, keeps⟩ :=
      elect_row_expected t dst p r avoids pApart pLow apart.2.2.1
    refine ⟨r', run, trivial, fun lane on => ?_, fun lane off => ?_, keeps⟩
    · dsimp only at on ⊢
      obtain ⟨member, same⟩ := chosen lane on
      simp only [members_of, value lane on]
      refine ⟨member, fun other inside => ?_, by rw [flag lane, on]; rfl⟩
      have active := ((mem_members r lane other).mp inside).1
      apply BitVec.eq_of_toNat_eq
      rw [value other active, value lane on, same other inside]
    · simp only [idle lane off, flag lane, off, Bool.false_eq_true, ite_false]
  · simp only [List.mem_cons, not_or]
    exact ⟨keyDst, key_free s key t apart⟩
  · have := control_free s key t apart index member
    have := (mem_controlRegs s index).mp member
    unfold pairApart at pLoop
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by assumption⟩
  · simp only [keeps.1 dst (by simp), control_mask s p pLoop pLow r r' keeps lane]

theorem reduce_groups_expected : ReduceGroupsExpected := by
  intro op signed t s key dst a value apart avoids keyDst aAvoids aDst aLoop
  refine ⟨fun r ready _ => ?_, ?_, control_free s key t apart, fun r r' keeps ready lane => ?_,
    fun r r' keeps => funext fun lane => by rw [keeps.1 dst (by simp)]⟩
  · obtain ⟨r', run, result, idle, keeps⟩ := reduce_rows_expected op signed t dst a r avoids aAvoids apart.2.2.1
    refine ⟨r', run, fun lane => ?_, fun lane on => ?_, idle, keeps⟩
    · rw [← ready lane]
      refine keeps.sameSource a (fun index same member => ?_) (fun index same member => ?_) lane
      · rcases List.mem_cons.mp member with rfl | inside
        · exact aDst same
        · have := aAvoids.1 index same
          rw [mem_vregs] at inside
          omega
      · have := aAvoids.2 index same
        rw [mem_sregs] at member
        omega
    · dsimp only at on ⊢
      rw [members_of, ← result lane on]
      simp only [ready]
  · simp only [List.mem_cons, not_or]
    exact ⟨keyDst, key_free s key t apart⟩
  · rw [control_vsrc s a aLoop r r' keeps, ready]

theorem reduce_float_groups_expected : ReduceFloatGroupsExpected := by
  intro target least abs t s key dst temp a value apart avoids tempAvoids tempDst keyDst keyTemp aAvoids aDst aTemp aLoop
  refine ⟨fun r ready _ => ?_, ?_, control_free s key t apart, fun r r' keeps ready lane => ?_,
    fun r r' keeps => funext fun lane => by rw [keeps.1 dst (by simp)]⟩
  · obtain ⟨r', run, result, idle, keeps⟩ := reduce_float_rows_expected target least abs t dst temp a r avoids tempAvoids
      tempDst apart.2.2.1
    refine ⟨r', run, fun lane => ?_, fun lane on values each => ?_, idle, keeps⟩
    · rw [← ready lane]
      refine keeps.sameSource a (fun index same member => ?_) (fun index same member => ?_) lane
      · rcases List.mem_cons.mp member with rfl | inside
        · exact aDst same
        rcases List.mem_cons.mp inside with rfl | inside
        · exact aTemp same
        · have := aAvoids.1 index same
          rw [mem_vregs] at inside
          omega
      · have := aAvoids.2 index same
        rw [mem_sregs] at member
        omega
    · dsimp only at on ⊢
      rw [members_of] at each ⊢
      exact result lane on values fun other inside => by rw [ready]; exact each other inside
  · simp only [List.mem_cons, not_or]
    exact ⟨keyDst, keyTemp, key_free s key t apart⟩
  · rw [control_vsrc s a aLoop r r' keeps, ready]

theorem shuffle_groups_expected : ShuffleGroupsExpected := by
  intro mode t s key dst p a b c value distance bound apart avoids keyDst pApart pLow pLoop sources
  have kept : ∀ source ∈ [a, b, c], ∀ r r' : Regs, Keeps r r' (dst :: t.vregs) (p :: (p + 1) :: t.sregs) →
      ∀ lane, r'.vsrc lane source = r.vsrc lane source := by
    intro source member r r' keeps lane
    obtain ⟨away, notDst, -, notP, notP'⟩ := sources source member
    refine keeps.sameSource source (fun index same inside => ?_) (fun index same inside => ?_) lane
    · rcases List.mem_cons.mp inside with rfl | inside
      · exact notDst same
      · have := away.1 index same
        rw [mem_vregs] at inside
        omega
    · rcases List.mem_cons.mp inside with rfl | inside
      · exact notP same
      rcases List.mem_cons.mp inside with rfl | inside
      · exact notP' same
      have := away.2 index same
      rw [mem_sregs] at inside
      omega
  refine ⟨fun r ready _ => ?_, ?_, fun index member => ?_, fun r r' keeps ready lane => ?_,
    fun r r' keeps => funext fun lane => ?_⟩
  · obtain ⟨r', run, result, keeps⟩ := shuffle_row_expected mode t dst p a b c r avoids (sources a (by simp)).1
      (sources b (by simp)).1 (sources c (by simp)).1 pApart pLow (sources a (by simp)).2.2.2.1
      (sources a (by simp)).2.2.2.2 apart.2.2.1
    refine ⟨r', run, fun lane => ?_, fun lane on => ?_, fun lane off => ?_, keeps⟩
    · rw [kept a (by simp) r r' keeps, kept b (by simp) r r' keeps, kept c (by simp) r r' keeps]
      exact ready lane
    · dsimp only at on ⊢
      obtain ⟨flag, moved, -⟩ := result lane
      rw [(ready lane).2.1, (ready lane).2.2] at flag moved
      refine ⟨by rw [flag, on]; rfl, fun other member position => ?_⟩
      rw [moved on other member position]
      exact (ready other).1
    · obtain ⟨flag, -, idle⟩ := result lane
      rw [idle off, flag, off]
      rfl
  · simp only [List.mem_cons, not_or]
    exact ⟨keyDst, key_free s key t apart⟩
  · have := control_free s key t apart index member
    have := (mem_controlRegs s index).mp member
    unfold pairApart at pLoop
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, by omega, by assumption⟩
  · rw [control_vsrc s a (sources a (by simp)).2.2.1 r r' keeps, control_vsrc s b (sources b (by simp)).2.2.1 r r' keeps,
      control_vsrc s c (sources c (by simp)).2.2.1 r r' keeps]
    exact ready lane
  · simp only [keeps.1 dst (by simp), control_mask s p pLoop pLow r r' keeps lane]

end AMDGPU.Lowering.Rows
