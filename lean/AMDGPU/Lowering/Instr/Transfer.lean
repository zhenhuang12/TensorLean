import AMDGPU.Lowering.Instr.TransferSpec
import AMDGPU.Lowering.Instr.Copy

/-! Proofs for transfers of boxes, reductions and groups of transfers. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- A load leaves the registers of the other lanes. -/
theorem load_inactive {m : Machine Group waves} {g : Group} {i : Fin waves} {op : Pending} {rest : Wave} {space : Space}
    {dst count : Nat} {active : Fin 64 → Bool} {address : Nat → Fin 64 → Option Nat} {result : Completion}
    (lands : LoadLands m g i op rest space dst count active address) (allowed : m.Allows g op result) :
    ∀ word < count, ∀ lane : Fin 64, active lane = false →
      (((m.complete g i op rest result).wave g i).regs.vgpr (dst + word))[lane] = (rest.regs.vgpr (dst + word))[lane] := by
  intro word small lane off
  have value := (lands result allowed).1 word small lane
  rw [off] at value
  exact value

/-- A one-word load, with the lanes that do not load. -/
theorem load_word (r : Regs) (src : Address) (from' : Location) (queue : Queue) (temp next : Nat)
    (located : r.locate src = some from') (queued : from'.queue = some queue) :
    ∃ loads, (Instr.load 1 temp src).effect r next = .memory queue loads ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g loads result →
        (∀ lane : Fin 64, r.exec[lane] = true → ((from'.address 0)[lane]).isSome → ∀ k < 4,
          m.Visible g .vector from'.space (((from'.address 0)[lane]).getD 0 + k)
            (wordByte (((m.complete g i loads rest result).wave g i).regs.vgpr temp)[lane] k)) ∧
        (∀ lane : Fin 64, r.exec[lane] = false →
          (((m.complete g i loads rest result).wave g i).regs.vgpr temp)[lane] = (rest.regs.vgpr temp)[lane]) ∧
        Keeps rest.regs ((m.complete g i loads rest result).wave g i).regs [temp] [] := by
  obtain ⟨loads, effect, lands⟩ := load_words_expected (Group := Group) (waves := waves) r src from' queue 1 temp
    next located queued
  refine ⟨loads, effect, fun m g i rest result allowed => ?_⟩
  obtain ⟨words, keeps⟩ := load_visible (lands m g i rest) allowed
  have rest_ := load_inactive (lands m g i rest) allowed
  exact ⟨fun lane on some_ => words 0 Nat.zero_lt_one lane on some_, fun lane => rest_ 0 Nat.zero_lt_one lane, keeps⟩

theorem box_word_expected : BoxWordExpected Group waves := by
  intro r src dst from' to' loadQueue storeQueue temp saved within next next' foundSrc queuedSrc foundDst queuedDst inOrder
    free savedLow withinLow scalars inside stores' target insideSrc insideDst separate
  obtain ⟨a, runA, zero, keepsA⟩ := vector_step (r := r) (instr := .vop1 .mov temp (.scalar (.lit 0)))
    (value := fun _ => 0) fun _ => rfl
  obtain ⟨b, runB, copied, keepsB⟩ := copy_pair a saved execReg
  obtain ⟨r₁, runC, both, keepsC⟩ := and_pair b execReg execReg within
  obtain ⟨r₂, runD, restored, keepsD⟩ := copy_pair r₁ execReg saved
  have execA : a.exec = r.exec := keepsA.sameExec (by simp)
  have execB : b.exec = r.exec :=
    (keepsB.sameExec (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans execA
  have before := (keepsA.append keepsB).append keepsC
  have whole := before.append keepsD
  have active : ∀ lane : Fin 64, r₁.exec[lane] = (r.exec[lane] && r.mask within lane) := fun lane => by
    rw [exec_mask, both, ← exec_mask, execB, (keepsA.append keepsB).sameMask within
      (by simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false]; omega)]
  have exec₂ : ∀ lane : Fin 64, r₂.exec[lane] = r.exec[lane] := fun lane => by
    rw [exec_mask, restored,
      keepsC.sameMask saved (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), copied, ← exec_mask, execA]
  have located₁ : r₁.locate src = some from' := locate_congr foundSrc queuedSrc
    (fun index member => before.1 index fun here => by
      simp only [List.append_nil, List.mem_singleton] at here
      exact free index (List.mem_append_left _ member) here)
    (fun index member => before.2 index fun here => by
      have := scalars index (List.mem_append_left _ member)
      simp only [List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at here
      omega)
    fun flat => absurd flat inOrder
  obtain ⟨loads, effect, lands⟩ := load_word (Group := Group) (waves := waves) r₁ src from' loadQueue temp next located₁
    queuedSrc
  refine ⟨r₁, r₂, loads, (runA.append runB).append runC, effect, runD, fun m g i rest result allowed same => ?_⟩
  obtain ⟨on_, off, keeps⟩ := lands m g i rest result allowed
  rw [same] at off keeps
  have exec₃ : ∀ lane : Fin 64, (((m.complete g i loads rest result).wave g i).regs).exec[lane] = r.exec[lane] :=
    fun lane => by rw [keeps.sameExec (by simp), exec₂]
  have all := (whole.append keeps).mono (v' := [temp]) (s' := [saved, saved + 1] ++ [execReg, execReg + 1]) (by simp)
    fun index member => by
      simp only [List.nil_append, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      omega
  have located₃ := locate_congr foundDst queuedDst
    (fun index member => all.1 index fun here =>
      free index (List.mem_append_right _ member) (List.mem_singleton.mp here))
    (fun index member => all.2 index fun here => by
      have := scalars index (List.mem_append_right _ member)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at here
      omega)
    fun _ => Vector.ext fun lane bound => exec₃ ⟨lane, bound⟩
  refine ⟨Vector.ext fun lane bound => exec₃ ⟨lane, bound⟩, all, ?_⟩
  obtain ⟨stores, effect', lands'⟩ := store_seen (Group := Group) (waves := waves) _ dst to' storeQueue 1 temp next'
    located₃ queuedDst (fun lane => r.exec[lane]) exec₃
    (fun index k value => if r.mask within index.1 then
      m.Visible g .vector from'.space (((from'.address 0)[index.1]).getD 0 + k) value else value = 0)
    (fun index on k small => by
      have only : index.2.val = 0 := by omega
      rw [only, Nat.add_zero]
      split_ifs with within_
      · exact on_ index.1 (by rw [active, on, within_]; rfl) (insideSrc index.1 ⟨on, within_⟩) k small
      · rw [off index.1 (by rw [active, Bool.eq_false_iff.mpr within_, Bool.and_false]),
          ((keepsB.append keepsC).append keepsD).1 temp (by simp), zero.active index.1 on]
        exact zero_byte k) insideDst separate
  exact ⟨stores, effect', fun m₂ rest₂ result₂ allowed₂ => lands' m₂ g i rest₂ result₂ allowed₂⟩

theorem reduce_word_expected : ReduceWordExpected Group waves := by
  intro r src dst from' to' loadQueue atomQueue op temp next next' foundSrc queuedSrc foundDst queuedDst apart inside
  obtain ⟨loads, effect, lands⟩ := load_words_expected (Group := Group) (waves := waves) r src from' loadQueue 1 temp
    next foundSrc queuedSrc
  refine ⟨loads, effect, fun m g i rest result allowed same => ?_⟩
  obtain ⟨words, keeps⟩ := load_visible (lands m g i rest) allowed
  replace keeps : Keeps rest.regs ((m.complete g i loads rest result).wave g i).regs [temp] [] := keeps
  rw [same] at keeps
  have exec := keeps.sameExec (by simp)
  have located := locate_congr foundDst queuedDst
    (fun index member => keeps.1 index fun here => apart index member (List.mem_singleton.mp here))
    (fun index _ => keeps.2 index List.not_mem_nil) fun _ => exec
  refine ⟨keeps, fun lane on k small => words 0 Nat.zero_lt_one lane on (inside lane on) k small, ?_⟩
  obtain ⟨atoms, effect', writes, lands'⟩ := atom_row_settled (Group := Group) (waves := waves) _ dst to' atomQueue op none temp 0
    next' located queuedDst
  refine ⟨atoms, effect', fun m₂ rest₂ result₂ allowed₂ current => ?_⟩
  obtain ⟨order, perm, memory, others, groups, -⟩ := lands' m₂ g i rest₂ result₂ allowed₂ fun byte write => by
    obtain ⟨space, lane, on, place, found, low, high⟩ := writes _ _ write
    rw [← Nat.add_sub_cancel' low]
    exact current space.symm lane (by rw [← exec]; exact on) place found _ (by omega)
  rw [exec] at perm
  exact ⟨⟨order, perm, memory⟩, others, groups⟩

theorem group_count_expected : GroupCountExpected := by
  intro Operation groups vm n suffix_ last
  refine ⟨fun short => ?_, List.IsSuffix.length_le⟩
  have tail : last.flatten <:+ groups.flatten := by
    refine ⟨(groups.take (groups.length - n)).flatten, ?_⟩
    rw [← List.flatten_append, List.take_append_drop]
  exact List.suffix_of_suffix_length_le suffix_ tail short

end AMDGPU.Lowering.Rows
