import AMDGPU.Lowering.Instr.Groups
import AMDGPU.Lowering.Instr.SitesSpec

/-! Proof for `.sync` collectives whose lanes wait at different instructions. -/

namespace AMDGPU.Lowering.Rows

open Instr (maxStates wellSpaced)

/-! ### Moves -/

theorem mask_pair (r : Regs) (op : SOp64) (dst a b : Nat) :
    ∃ r', Run [.sop64 op dst (.reg a) (.reg b)] r r' ∧
      (∀ lane, r'.mask dst lane = (op.eval (r.pair a) (r.pair b)).getLsbD lane) ∧ Keeps r r' [] [dst, dst + 1] := by
  refine ⟨_, run_single fun _ => rfl, fun lane => ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · rw [setAll_append]
    exact mask_writeS64 ..
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    rw [setAll_append]
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2

/-- Two even registers are one pair or start separate pairs. -/
theorem Keeps.evenMask {r r' : Regs} {vregs : List Nat} {pairs : List Nat} (keeps : Keeps r r' vregs (pairRegs pairs))
    {low : Nat} (even : low % 2 = 0) (all : ∀ pair ∈ pairs, pair % 2 = 0) (fresh : low ∉ pairs) (lane : Fin 64) :
    r'.mask low lane = r.mask low lane := by
  have away : ∀ index, index = low ∨ index = low + 1 → index ∉ pairRegs pairs := fun index here member => by
    simp only [pairRegs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨pair, inside, same⟩ := member
    have := all pair inside
    have : low = pair := by omega
    exact fresh (this ▸ inside)
  exact mask_eq _ _ _ _ (keeps.2 low (away low (.inl rfl))) (keeps.2 (low + 1) (away (low + 1) (.inr rfl)))

theorem even_exec : execReg % 2 = 0 := by decide

theorem bit_move (r : Regs) (scratch dst src : Nat) (evens : scratch % 2 = 0 ∧ dst % 2 = 0 ∧ src % 2 = 0)
    (low : scratch < execReg ∧ dst < execReg) (apart : dst ≠ scratch) :
    ∃ r', Run (Placement.writeMask scratch dst src) r r' ∧
      (∀ lane : Fin 64, r'.mask dst lane = if r.exec[lane] then r.mask src lane else r.mask dst lane) ∧
      Keeps r r' [] (pairRegs [scratch, dst]) := by
  obtain ⟨r₁, run₁, taken, keeps₁⟩ := and_pair r scratch src execReg
  obtain ⟨r₂, run₂, kept, keeps₂⟩ := mask_pair r₁ .andn2 dst dst execReg
  obtain ⟨r₃, run₃, joined, keeps₃⟩ := mask_pair r₂ .or dst dst scratch
  have same₁ : ∀ low : Nat, low % 2 = 0 → low ≠ scratch → ∀ lane, r₁.mask low lane = r.mask low lane := fun low even other =>
    Keeps.evenMask (pairs := [scratch]) keeps₁ even (by simpa using evens.1) (by simpa using other)
  have same₂ : r₂.mask scratch = r₁.mask scratch := funext fun lane =>
    Keeps.evenMask (pairs := [dst]) keeps₂ evens.1 (by simpa using evens.2.1) (by simpa using apart.symm) lane
  refine ⟨r₃, (run₁.append run₂).append run₃, fun lane => ?_,
    ((keeps₁.append keeps₂).append keeps₃).mono (by simp) (by simp [pairRegs])⟩
  have value : r₃.mask dst lane = (r₂.mask dst lane || r₂.mask scratch lane) := by
    rw [joined]
    exact BitVec.getLsbD_or
  have before : r₂.mask dst lane = (r₁.mask dst lane && !r₁.mask execReg lane) := by
    rw [kept]
    change (r₁.pair dst &&& ~~~r₁.pair execReg).getLsbD lane = _
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true lane.isLt, Bool.true_and]
    rfl
  rw [value, before, same₂, taken, same₁ dst evens.2.1 apart, same₁ execReg even_exec (by omega), exec_mask]
  cases r.mask execReg lane <;> cases r.mask dst lane <;> cases r.mask src lane <;> rfl

theorem words_run (words : List (Nat × VSrc))
    (order : words.Pairwise fun first later => first.1 ≠ later.1 ∧ later.2 ≠ .vgpr first.1) :
    ∀ r : Regs, ∃ r', Run (words.map fun move => .vop1 .mov move.1 move.2) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ∀ move ∈ words, (r'.vgpr move.1)[lane] = r.vsrc lane move.2) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → ∀ index : Nat, (r'.vgpr index)[lane] = (r.vgpr index)[lane]) ∧
      Keeps r r' (words.map Prod.fst) [] := by
  induction words with
  | nil => exact fun r => ⟨r, .nil r, fun _ _ _ member => absurd member List.not_mem_nil, fun _ _ _ => rfl, Keeps.refl r⟩
  | cons first rest ih =>
    intro r
    rw [List.pairwise_cons] at order
    obtain ⟨r₁, run₁, writes, keeps₁⟩ := vector_step (r := r) (instr := .vop1 .mov first.1 first.2)
      (value := fun lane => r.vsrc lane first.2) fun _ => rfl
    obtain ⟨r₂, run₂, moved, idle, keeps₂⟩ := ih order.2 r₁
    have exec : r₁.exec = r.exec := keeps₁.sameExec (by simp)
    refine ⟨r₂, run₁.append run₂, fun lane on move member => ?_, fun lane off index => ?_, keeps₁.append keeps₂⟩
    · rcases List.mem_cons.mp member with rfl | later
      · rw [keeps₂.1 move.1 fun other => by
          obtain ⟨next, inside, same⟩ := List.mem_map.mp other
          exact (order.1 next inside).1 same.symm]
        exact writes.active lane on
      · rw [moved lane (by rw [exec]; exact on) move later]
        exact keeps₁.sameSource move.2 (fun index same inside =>
          (order.1 move later).2 (by rw [same, List.mem_singleton.mp inside])) (by simp) lane
    · rw [idle lane (by rw [exec]; exact off), writes.inactive keeps₁ lane off]

theorem bits_run (scratch : Nat) (free : scratch % 2 = 0 ∧ scratch < execReg) (bits : List (Nat × Nat))
    (order : bits.Pairwise fun first later => first.1 ≠ later.1 ∧ later.2 ≠ first.1)
    (even : ∀ move ∈ bits, move.1 % 2 = 0 ∧ move.2 % 2 = 0 ∧ move.1 < execReg ∧ move.2 < execReg)
    (away : ∀ move ∈ bits, move.1 ≠ scratch ∧ move.2 ≠ scratch) :
    ∀ r : Regs, ∃ r', Run (bits.flatMap fun move => Placement.writeMask scratch move.1 move.2) r r' ∧
      (∀ move ∈ bits, ∀ lane : Fin 64, r'.mask move.1 lane =
        if r.exec[lane] then r.mask move.2 lane else r.mask move.1 lane) ∧
      Keeps r r' [] (pairRegs (scratch :: bits.map Prod.fst)) := by
  induction bits with
  | nil =>
    exact fun r => ⟨r, .nil r, fun _ member => absurd member List.not_mem_nil, (Keeps.refl r).mono (by simp) (by simp)⟩
  | cons first rest ih =>
    intro r
    rw [List.pairwise_cons] at order
    have here := even first List.mem_cons_self
    have there := away first List.mem_cons_self
    obtain ⟨r₁, run₁, moved, keeps₁⟩ := bit_move r scratch first.1 first.2 ⟨free.1, here.1, here.2.1⟩ ⟨free.2, here.2.2.1⟩
      there.1
    obtain ⟨r₂, run₂, later, keeps₂⟩ := ih order.2 (fun move member => even move (List.mem_cons_of_mem _ member))
      (fun move member => away move (List.mem_cons_of_mem _ member)) r₁
    have pairs₁ : ∀ pair ∈ [scratch, first.1], pair % 2 = 0 := by simp [free.1, here.1]
    have pairs₂ : ∀ pair ∈ scratch :: rest.map Prod.fst, pair % 2 = 0 := fun pair member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact free.1
      · obtain ⟨move, inside, rfl⟩ := List.mem_map.mp member
        exact (even move (List.mem_cons_of_mem _ inside)).1
    have exec : r₁.exec = r.exec := by
      have same := keeps₁.evenMask even_exec pairs₁ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      refine Vector.ext fun lane bound => ?_
      change r₁.exec[(⟨lane, bound⟩ : Fin 64)] = r.exec[(⟨lane, bound⟩ : Fin 64)]
      rw [exec_mask, exec_mask, same]
    refine ⟨r₂, run₁.append run₂, fun move member lane => ?_, (keeps₁.append keeps₂).mono (by simp) ?_⟩
    · rcases List.mem_cons.mp member with rfl | inside
      · rw [keeps₂.evenMask here.1 pairs₂ (fun other => ?_), moved]
        rcases List.mem_cons.mp other with same | other
        · exact there.1 same
        · obtain ⟨next, inside, same⟩ := List.mem_map.mp other
          exact (order.1 next inside).1 same.symm
      · have one := even move (List.mem_cons_of_mem _ inside)
        have two := away move (List.mem_cons_of_mem _ inside)
        rw [later move inside lane, exec, keeps₁.evenMask one.2.1 pairs₁ (by simp [two.2, (order.1 move inside).2]),
          keeps₁.evenMask one.1 pairs₁ (by simp [two.1, (order.1 move inside).1.symm])]
    · intro index member
      simp only [pairRegs, List.map_cons, List.flatMap_cons, List.flatMap_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at member ⊢
      tauto

/-- What the moves of the lanes in `arrived` change. -/
structure Moved (moves : Moves) (arrived scratch : Nat) (r r' : Regs) : Prop where
  delivered : ∀ lane, r.mask arrived lane = true → moves.Delivered r r' lane
  words : ∀ (lane : Fin 64) (index : Nat), (r.mask arrived lane = true → index ∉ moves.vregs) →
    (r'.vgpr index)[lane] = (r.vgpr index)[lane]
  bits : ∀ (low : Nat), low % 2 = 0 → low < execReg → low ≠ scratch → ∀ lane,
    (r.mask arrived lane = true → low ∉ moves.pairs) → r'.mask low lane = r.mask low lane
  sgprs : ∀ index : Nat, index ∉ movedRegs [moves] scratch → r'.sgpr index = r.sgpr index

theorem moves_run {moves : Moves} {kept : List Nat} {arrived scratch : Nat} (fits : moves.Fits kept scratch)
    (member : arrived ∈ kept) (free : scratch % 2 = 0 ∧ scratch < execReg)
    (scalar : ∀ move ∈ moves.words, ∀ index : Nat, move.2 = .scalar (.reg index) → index ∉ [execReg, execReg + 1])
    (r : Regs) : ∃ r', Run (moves.code arrived scratch) r r' ∧ Moved moves arrived scratch r r' := by
  obtain ⟨r₁, run₁, exec₁, keeps₁⟩ := copy_pair r execReg arrived
  obtain ⟨r₂, run₂, moved, idle, keeps₂⟩ := words_run moves.words fits.words r₁
  obtain ⟨r₃, run₃, bits, keeps₃⟩ := bits_run scratch free moves.bits fits.bits fits.even fits.noScratch r₂
  have here := fits.kept arrived member
  have active : ∀ lane : Fin 64, r₁.exec[lane] = r.mask arrived lane := fun lane => by rw [exec_mask, exec₁]
  have active₂ : r₂.exec = r₁.exec := keeps₂.sameExec (by simp)
  have pairs : ∀ pair ∈ scratch :: moves.bits.map Prod.fst, pair % 2 = 0 := fun pair inside => by
    rcases List.mem_cons.mp inside with rfl | inside
    · exact free.1
    · obtain ⟨move, member, rfl⟩ := List.mem_map.mp inside
      exact (fits.even move member).1
  have mask₂ : ∀ low : Nat, low % 2 = 0 → low < execReg → ∀ lane, r₂.mask low lane = r.mask low lane := fun low even small lane =>
    Keeps.evenMask (pairs := [execReg]) (vregs := [] ++ moves.words.map Prod.fst) ((keeps₁.append keeps₂).mono (by simp) (by simp [pairRegs]))
      even (by simpa using even_exec) (by simp only [List.mem_singleton]; omega) lane
  have words₃ : ∀ index : Nat, r₃.vgpr index = r₂.vgpr index := fun index => keeps₃.1 index List.not_mem_nil
  refine ⟨r₃, run₁.append (run₂.append run₃), fun lane on => ⟨fun move inside => ?_, fun move inside => ?_⟩,
    fun lane index outside => ?_, fun low even small other lane outside => ?_, fun index outside => ?_⟩
  · rw [words₃, moved lane (by rw [active]; exact on) move inside]
    exact keeps₁.sameSource move.2 (by simp) (fun index same => scalar move inside index same) lane
  · have even := fits.even move inside
    rw [bits move inside lane, active₂, active, on, ite_eq_left rfl, mask₂ move.2 even.2.1 even.2.2.2]
  · rw [words₃]
    by_cases on : r.mask arrived lane = true
    · rw [keeps₂.1 index (outside on), keeps₁.1 index List.not_mem_nil]
    · rw [idle lane (by rw [active]; exact Bool.eq_false_iff.mpr on), keeps₁.1 index List.not_mem_nil]
  · by_cases written : low ∈ moves.pairs
    · obtain ⟨move, inside, rfl⟩ := List.mem_map.mp written
      have off : r.mask arrived lane = false := Bool.eq_false_iff.mpr fun on => outside on written
      rw [bits move inside lane, active₂, active, off, ite_eq_right Bool.false_ne_true, mask₂ move.1 even small]
    · rw [keeps₃.evenMask even pairs (fun inside => (List.mem_cons.mp inside).elim other written), mask₂ low even small]
  · simp only [movedRegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at outside
    rw [keeps₃.2 index (by
      simp only [pairRegs, List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨outside.2.1, outside.2.2.1⟩, outside.1⟩), keeps₂.2 index List.not_mem_nil,
      keeps₁.2 index (by simp [outside.2.2.2.1, outside.2.2.2.2])]

/-! ### All sites -/

/-- What the moves of several groups of lanes change. A block is the pair with the lanes, and their moves. -/
structure AllMoved (blocks : List (Nat × Moves)) (scratch : Nat) (r r' : Regs) : Prop where
  delivered : ∀ block ∈ blocks, ∀ lane, r.mask block.1 lane = true → block.2.Delivered r r' lane
  words : ∀ (lane : Fin 64) (index : Nat), (∀ block ∈ blocks, r.mask block.1 lane = true → index ∉ block.2.vregs) →
    (r'.vgpr index)[lane] = (r.vgpr index)[lane]
  bits : ∀ (low : Nat), low % 2 = 0 → low < execReg → low ≠ scratch → ∀ lane,
    (∀ block ∈ blocks, r.mask block.1 lane = true → low ∉ block.2.pairs) → r'.mask low lane = r.mask low lane
  sgprs : ∀ index : Nat, index ∉ movedRegs (blocks.map Prod.snd) scratch → r'.sgpr index = r.sgpr index

theorem movedRegs_mem {all : List Moves} {scratch index : Nat} : index ∈ movedRegs all scratch ↔
    (∃ moves ∈ all, index ∈ pairRegs moves.pairs) ∨ index ∈ [scratch, scratch + 1, execReg, execReg + 1] := by
  simp only [movedRegs, pairRegs, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨low, ⟨moves, inside, pair⟩, here⟩ | rest)
    · exact .inl ⟨moves, inside, low, pair, here⟩
    · exact .inr rest
  · rintro (⟨moves, inside, low, pair, here⟩ | rest)
    · exact .inl ⟨low, ⟨moves, inside, pair⟩, here⟩
    · exact .inr rest

theorem blocks_run {kept : List Nat} {scratch : Nat} (free : scratch % 2 = 0 ∧ scratch < execReg) (all : List Moves)
    (blocks : List (Nat × Moves)) (fits : ∀ block ∈ blocks, block.2.Fits kept scratch) (member : ∀ block ∈ blocks, block.1 ∈ kept)
    (known : ∀ block ∈ blocks, block.2 ∈ all)
    (scalar : ∀ block ∈ blocks, ∀ move ∈ block.2.words, ∀ index : Nat, move.2 = .scalar (.reg index) → index ∉ movedRegs all scratch) :
    ∀ r : Regs, (blocks.Pairwise fun a b => ∀ lane, r.mask a.1 lane = true → r.mask b.1 lane = false) →
      ∃ r', Run (blocks.flatMap fun block => block.2.code block.1 scratch) r r' ∧ AllMoved blocks scratch r r' := by
  induction blocks with
  | nil =>
    exact fun r _ => ⟨r, .nil r, fun _ member => absurd member List.not_mem_nil, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
      fun _ _ => rfl⟩
  | cons first rest ih =>
    intro r apart
    rw [List.pairwise_cons] at apart
    have inFirst := List.mem_cons_self (a := first) (l := rest)
    have fitsFirst := fits first inFirst
    obtain ⟨r₁, run₁, moved⟩ := moves_run fitsFirst (member first inFirst) free
      (fun move inside index same here => scalar first inFirst move inside index same (movedRegs_mem.mpr (.inr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at here ⊢
        omega)))) r
    have arrived₁ : ∀ block ∈ first :: rest, r₁.mask block.1 = r.mask block.1 := fun block inside => funext fun lane => by
      have here := fitsFirst.kept block.1 (member block inside)
      exact moved.bits block.1 here.1 here.2.1 here.2.2.1 lane fun _ => here.2.2.2
    obtain ⟨r₂, run₂, later⟩ := ih (fun block inside => fits block (List.mem_cons_of_mem _ inside))
      (fun block inside => member block (List.mem_cons_of_mem _ inside))
      (fun block inside => known block (List.mem_cons_of_mem _ inside))
      (fun block inside => scalar block (List.mem_cons_of_mem _ inside)) r₁
      (apart.2.imp_of_mem fun {a b} inA inB split lane on => by
        rw [arrived₁ a (List.mem_cons_of_mem _ inA)] at on
        rw [arrived₁ b (List.mem_cons_of_mem _ inB)]
        exact split lane on)
    -- No later block moves for a lane of the first.
    have alone : ∀ lane, r.mask first.1 lane = true → ∀ block ∈ rest, r₁.mask block.1 lane = true → False :=
      fun lane on block inside other => by
        rw [arrived₁ block (List.mem_cons_of_mem _ inside), apart.1 block inside lane on] at other
        cases other
    refine ⟨r₂, run₁.append run₂, fun block inside lane on => ?_, fun lane index outside => ?_,
      fun low even small other lane outside => ?_, fun index outside => ?_⟩
    · rcases List.mem_cons.mp inside with rfl | inside
      · obtain ⟨words, bits⟩ := moved.delivered lane on
        refine ⟨fun move here => ?_, fun move here => ?_⟩
        · rw [later.words lane move.1 fun other inside on' => (alone lane on other inside on').elim, words move here]
        · have even := fitsFirst.even move here
          rw [later.bits move.1 even.1 even.2.2.1 (fitsFirst.noScratch move here).1 lane fun other inside on' =>
            (alone lane on other inside on').elim, bits move here]
      · have off : r.mask first.1 lane = false := Bool.eq_false_iff.mpr fun on' => by
          rw [apart.1 block inside lane on'] at on
          cases on
        have inAll := List.mem_cons_of_mem first inside
        obtain ⟨words, bits⟩ := later.delivered block inside lane (by rw [arrived₁ block inAll]; exact on)
        refine ⟨fun move here => ?_, fun move here => ?_⟩
        · rw [words move here]
          cases source : move.2 with
          | vgpr index => exact moved.words lane index fun on' => by rw [off] at on'; cases on'
          | scalar source' =>
            cases source' with
            | reg index =>
              refine moved.sgprs index fun here' => scalar block inAll move here index source ?_
              rcases movedRegs_mem.mp here' with ⟨moves, inside', pair⟩ | rest'
              · rw [List.mem_singleton.mp inside'] at pair
                exact movedRegs_mem.mpr (.inl ⟨first.2, known first inFirst, pair⟩)
              · exact movedRegs_mem.mpr (.inr rest')
            | lit value => rfl
        · have even := (fits block inAll).even move here
          rw [bits move here, moved.bits move.2 even.2.1 even.2.2.2 ((fits block inAll).noScratch move here).2 lane fun on' => by
            rw [off] at on'; cases on']
    · rw [later.words lane index fun block inside on => outside block (List.mem_cons_of_mem _ inside) (by
          rwa [arrived₁ block (List.mem_cons_of_mem _ inside)] at on),
        moved.words lane index fun on => outside first inFirst on]
    · rw [later.bits low even small other lane fun block inside on => outside block (List.mem_cons_of_mem _ inside) (by
          rwa [arrived₁ block (List.mem_cons_of_mem _ inside)] at on),
        moved.bits low even small other lane fun on => outside first inFirst on]
    · have split : index ∉ movedRegs [first.2] scratch ∧ index ∉ movedRegs (rest.map Prod.snd) scratch := by
        simp only [movedRegs_mem, List.map_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_exists, not_and,
          forall_eq_or_imp, forall_eq] at outside ⊢
        exact ⟨⟨outside.1.1, outside.2⟩, outside.1.2, outside.2⟩
      rw [later.sgprs index split.2, moved.sgprs index split.1]

theorem exec_of_mask {r r' : Regs} (same : ∀ lane, r'.mask execReg lane = r.mask execReg lane) : r'.exec = r.exec := by
  refine Vector.ext fun lane bound => ?_
  change r'.exec[(⟨lane, bound⟩ : Fin 64)] = r.exec[(⟨lane, bound⟩ : Fin 64)]
  rw [exec_mask, exec_mask, same]

theorem sites_expected : SitesExpected := by
  intro Value Out program target sites s key entered scratch start loop top bottom leave stop body vregs sregs operands out
    result low fits row meeting w running here arrived some_
  obtain ⟨evenEntered, lowEntered, enteredScratch, enteredFresh⟩ := fits.lanes
  let kept := entered :: sites.map Site.arrived
  have inKept : ∀ site ∈ sites, site.arrived ∈ kept := fun site inside =>
    List.mem_cons_of_mem _ (List.mem_map_of_mem inside)
  -- The operands go to the common registers.
  obtain ⟨r₀, run₀, saved, keeps₀⟩ := copy_pair w.regs entered execReg
  have arrived₀ : ∀ site ∈ sites, ∀ lane, r₀.mask site.arrived lane = w.regs.mask site.arrived lane := fun site inside lane => by
    have even : site.arrived % 2 = 0 := ((fits.gather site inside).kept _ (inKept site inside)).1
    exact Keeps.evenMask (pairs := [entered]) keeps₀ even (by simpa using evenEntered) (fun same => enteredFresh
      (List.mem_singleton.mp same ▸ List.mem_map_of_mem inside)) lane
  have apart : ∀ r : Regs, (∀ site ∈ sites, ∀ lane, r.mask site.arrived lane = w.regs.mask site.arrived lane) →
      ∀ pick : Site → Moves, (sites.map fun site => (site.arrived, pick site)).Pairwise fun a b =>
        ∀ lane, r.mask a.1 lane = true → r.mask b.1 lane = false := fun r same pick => by
    rw [List.pairwise_map]
    exact arrived.2.imp_of_mem fun {a b} inA inB split lane on => by
      rw [same a inA] at on
      rw [same b inB]
      exact split lane on
  have blocks : ∀ (pick : Site → Moves), (∀ site ∈ sites, (pick site).Fits kept scratch) →
      (∀ site ∈ sites, ∀ move ∈ (pick site).words, ∀ index : Nat, move.2 = .scalar (.reg index) →
        index ∉ movedRegs (sites.map pick) scratch) →
      ∀ r : Regs, (∀ site ∈ sites, ∀ lane, r.mask site.arrived lane = w.regs.mask site.arrived lane) →
      ∃ r', Run (sites.flatMap fun site => (pick site).code site.arrived scratch) r r' ∧
        AllMoved (sites.map fun site => (site.arrived, pick site)) scratch r r' := fun pick good scalar r same => by
    obtain ⟨r', run, moved⟩ := blocks_run (kept := kept) fits.pair (sites.map pick)
      (sites.map fun site => (site.arrived, pick site))
      (by simpa only [List.forall_mem_map] using good) (by simpa only [List.forall_mem_map] using inKept)
      (by simpa only [List.forall_mem_map] using fun site inside => List.mem_map_of_mem (f := pick) inside)
      (by simpa only [List.forall_mem_map] using scalar) r (apart r same pick)
    rw [List.flatMap_map] at run
    exact ⟨r', run, moved⟩
  obtain ⟨r₁, run₁, moved₁⟩ := blocks Site.gather fits.gather (fun site inside move here index same => fun there =>
    fits.gatherScalar site inside move here index same (List.mem_append_right _ there)) r₀ arrived₀
  obtain ⟨r₂, run₂, exec₂, keeps₂⟩ := copy_pair r₁ execReg entered
  have pairs : ∀ (pick : Site → Moves), (∀ site ∈ sites, (pick site).Fits kept scratch) → ∀ low ∈ kept, ∀ block ∈
      sites.map (fun site => (site.arrived, pick site)), low ∉ block.2.pairs := fun pick good low inside block member => by
    obtain ⟨site, here, rfl⟩ := List.mem_map.mp member
    exact ((good site here).kept low inside).2.2.2
  have keptFacts : ∀ low ∈ kept, low % 2 = 0 ∧ low < execReg ∧ low ≠ scratch := fun low inside => by
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨evenEntered, lowEntered, enteredScratch⟩
    · obtain ⟨site, here, rfl⟩ := List.mem_map.mp inside
      have := (fits.gather site here).kept _ (inKept site here)
      exact ⟨this.1, this.2.1, this.2.2.1⟩
  have kept₁ : ∀ low ∈ kept, ∀ lane, r₁.mask low lane = r₀.mask low lane := fun low inside lane => by
    have facts := keptFacts low inside
    exact moved₁.bits low facts.1 facts.2.1 facts.2.2 lane fun block member _ => pairs Site.gather fits.gather low inside block member
  have kept₂ : ∀ low ∈ kept, ∀ lane, r₂.mask low lane = r₀.mask low lane := fun low inside lane => by
    have facts := keptFacts low inside
    rw [Keeps.evenMask (pairs := [execReg]) keeps₂ facts.1 (by simpa using even_exec) (by simp; omega) lane, kept₁ low inside]
  have execAll : r₂.exec = w.regs.exec := exec_of_mask fun lane => by
    rw [exec₂, kept₁ entered List.mem_cons_self, saved]
  obtain ⟨value, ready⟩ := row.value r₂
  -- The row runs for each member mask.
  obtain ⟨list, r₃, walkLoop, spacedLoop, -, exec₃, held, -, keeps₃⟩ := group_loop_expected program target s key loop top
    bottom leave body vregs sregs (operands value) out (result value) low (row.body value) meeting.enter meeting.turns
    meeting.exit { w with regs := r₂, pc := loop } running rfl ready (by rw [execAll]; exact some_)
  have kept₃ : ∀ low ∈ kept, ∀ lane, r₃.mask low lane = r₀.mask low lane := fun low inside lane => by
    have away := fits.row low inside
    rw [keeps₃.sameMask low away.1 away.2, kept₂ low inside]
  have arrived₃ : ∀ site ∈ sites, ∀ lane, r₃.mask site.arrived lane = w.regs.mask site.arrived lane := fun site inside lane => by
    rw [kept₃ _ (inKept site inside), arrived₀ site inside]
  -- The results go to the sites.
  obtain ⟨r₄, run₄, moved₄⟩ := blocks Site.scatter fits.scatter fits.scatterScalar r₃ arrived₃
  obtain ⟨r₅, run₅, exec₅, keeps₅⟩ := copy_pair r₄ execReg entered
  have gathered := run₀.append (run₁.append run₂)
  have scattered := run₄.append run₅
  obtain ⟨paddedGather, spacedGather, -⟩ := padded_expected target _ _ _ gathered
  obtain ⟨paddedScatter, spacedScatter, -⟩ := padded_expected target _ _ _ scattered
  have walkGather := (paddedGather.append (run_idle maxStates r₂)).walk meeting.gather w running here rfl
  have walkScatter := ((run_idle maxStates r₃).append paddedScatter).walk meeting.scatter
    { w with regs := r₃, pc := leave } running rfl rfl
  have words₅ : ∀ index : Nat, r₅.vgpr index = r₄.vgpr index := fun index => keeps₅.1 index List.not_mem_nil
  have words₂ : ∀ index : Nat, r₂.vgpr index = r₁.vgpr index := fun index => keeps₂.1 index List.not_mem_nil
  refine ⟨_, r₂, r₃, r₅, value, (walkGather.append walkLoop).append walkScatter, ?_, fun site inside lane on => ⟨fun move there => ?_,
    fun move there => ?_⟩, ready, fun lane on => ?_, fun site inside lane on => ⟨fun move there => ?_, fun move there => ?_⟩, ?_,
    fun lane index outside own => ?_, fun index outside => ?_, fun index outside => ?_⟩
  · rw [← List.append_assoc]
    exact joined_expected target _ _ (joined_expected target _ _ spacedGather spacedLoop) spacedScatter
  · have moved := (moved₁.delivered (site.arrived, site.gather) (List.mem_map_of_mem inside) lane
      (by rw [arrived₀ site inside]; exact on)).1 move there
    rw [words₂, moved]
    exact keeps₀.sameSource move.2 (by simp) (fun index same member => fits.gatherScalar site inside move there index same
      (List.mem_append_left _ member)) lane
  · have moved := (moved₁.delivered (site.arrived, site.gather) (List.mem_map_of_mem inside) lane
      (by rw [arrived₀ site inside]; exact on)).2 move there
    have even := (fits.gather site inside).even move there
    rw [Keeps.evenMask (pairs := [execReg]) keeps₂ even.1 (by simpa using even_exec) (by simp; omega) lane, moved]
    exact Keeps.evenMask (pairs := [entered]) keeps₀ even.2.1 (by simpa using evenEntered)
      (by simpa using fits.gatherBits site inside move there) lane
  · have holds := held lane (by change r₂.exec[lane] = true; rw [execAll]; exact on)
    have same : group r₂ key lane = fun other => w.regs.exec[other] && decide ((r₂.vgpr key)[other] = (r₂.vgpr key)[lane]) :=
      funext fun other => by rw [group, execAll]
    exact same ▸ holds
  · rw [words₅]
    exact (moved₄.delivered (site.arrived, site.scatter) (List.mem_map_of_mem inside) lane
      (by rw [arrived₃ site inside]; exact on)).1 move there
  · have even := (fits.scatter site inside).even move there
    rw [Keeps.evenMask (pairs := [execReg]) keeps₅ even.1 (by simpa using even_exec) (by simp; omega) lane]
    exact (moved₄.delivered (site.arrived, site.scatter) (List.mem_map_of_mem inside) lane
      (by rw [arrived₃ site inside]; exact on)).2 move there
  · refine exec_of_mask fun lane => ?_
    have facts := keptFacts entered List.mem_cons_self
    rw [exec₅, moved₄.bits entered facts.1 facts.2.1 facts.2.2 lane fun block member _ =>
      pairs Site.scatter fits.scatter entered List.mem_cons_self block member, kept₃ entered List.mem_cons_self, saved]
  · rw [List.mem_append, not_or] at outside
    have first : ∀ site ∈ sites, index ∉ site.gather.vregs := fun site inside member => outside.2
      (List.mem_flatMap.mpr ⟨site.gather, List.mem_map_of_mem inside, member⟩)
    rw [words₅, moved₄.words lane index (by
        simp only [List.forall_mem_map]
        exact fun site inside on => own site inside (by rwa [arrived₃ site inside] at on)),
      keeps₃.1 index outside.1]
    change (r₂.vgpr index)[lane] = _
    rw [words₂, moved₁.words lane index (by
        simp only [List.forall_mem_map]
        exact fun site inside _ => first site inside), keeps₀.1 index List.not_mem_nil]
  · simp only [List.mem_append, not_or, movedRegs_mem, List.mem_map] at outside
    obtain ⟨⟨⟨noRow, noLoop⟩, noEntered⟩, noPairs, noScratch⟩ := outside
    have noMoves : ∀ pick : Site → Moves, (∀ site ∈ sites, (∃ a ∈ sites, a.gather = pick site) ∨ ∃ a ∈ sites, a.scatter = pick site) →
        index ∉ movedRegs ((sites.map fun site => (site.arrived, pick site)).map Prod.snd) scratch := fun pick listed member => by
      rcases movedRegs_mem.mp member with ⟨moves, inside, pair⟩ | rest
      · simp only [List.map_map, List.mem_map, Function.comp] at inside
        obtain ⟨site, inside, rfl⟩ := inside
        exact noPairs ⟨pick site, listed site inside, pair⟩
      · exact noScratch rest
    have noExec : index ∉ [execReg, execReg + 1] := fun member => noScratch (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      omega)
    rw [keeps₅.2 index noExec, moved₄.sgprs index (noMoves Site.scatter fun site inside => .inr ⟨site, inside, rfl⟩),
      keeps₃.2 index (by rw [List.mem_append, not_or]; exact ⟨noRow, noLoop⟩)]
    change r₂.sgpr index = _
    rw [keeps₂.2 index noExec, moved₁.sgprs index (noMoves Site.gather fun site inside => .inl ⟨site, inside, rfl⟩),
      keeps₀.2 index noEntered]
  · rw [List.mem_append, not_or] at outside
    have same : ((sites.map fun site => (site.arrived, site.gather)).map Prod.snd) = sites.map Site.gather := by
      rw [List.map_map]; rfl
    rw [keeps₂.2 index fun member => outside.2 (movedRegs_mem.mpr (.inr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
        omega))), moved₁.sgprs index (by rw [same]; exact outside.2), keeps₀.2 index outside.1]

end AMDGPU.Lowering.Rows
