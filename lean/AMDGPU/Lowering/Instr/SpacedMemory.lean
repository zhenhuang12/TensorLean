import AMDGPU.Lowering.Instr.SpacedMemorySpec
import AMDGPU.Lowering.Instr.Spaced

/-! Proofs for the wait states of sequences that access memory or repeat. -/

namespace AMDGPU.Lowering.Rows

open Instr (requiredStates wellSpaced spacedAfter)

theorem spaced_of_free (target : Target) (code : List Instr)
    (free : ∀ first ∈ code, ∀ second ∈ code, requiredStates target first second = 0) :
    wellSpaced target code = true := by
  induction code with
  | nil => rfl
  | cons first rest step =>
    simp only [wellSpaced, Bool.and_eq_true]
    exact ⟨spacedAfter_of_le _ _ _ _ fun second member =>
        (free first List.mem_cons_self second (List.mem_cons_of_mem _ member)).le,
      step fun a inA b inB => free a (List.mem_cons_of_mem _ inA) b (List.mem_cons_of_mem _ inB)⟩

theorem spaced_of_pairs (target : Target) (code : List Instr)
    (free : code.Pairwise fun first second => requiredStates target first second = 0) :
    wellSpaced target code = true := by
  induction free with
  | nil => rfl
  | cons here _ step =>
    simp only [wellSpaced, Bool.and_eq_true]
    exact ⟨spacedAfter_of_le _ _ _ _ fun second member => (here second member).le, step⟩

theorem meets_nil (list : List Nat) : Instr.meets [] list = false ∧ Instr.meets list [] = false :=
    by
  constructor <;> simp [Instr.meets]

theorem poll_spaced_expected : PollSpacedExpected := by
  intro target blank value addr s turns limit offset
  refine spaced_of_free _ _ fun first inFirst second inSecond => ?_
  have members : ∀ instr ∈ (List.replicate turns
      (pollTurn blank value addr s limit ++ [.cbranch .scc1 offset])).flatten,
      instr ∈ pollTurn blank value addr s limit ++ [.cbranch .scc1 offset] := fun instr member => by
    obtain ⟨turn, inside, here⟩ := List.mem_flatten.mp member
    rwa [(List.mem_replicate.mp inside).2] at here
  have a := members first inFirst
  have b := members second inSecond
  simp only [pollTurn, waitAll, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at a b
  rcases a with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [requiredStates, Instr.scalarRules, Instr.matrixRules, Instr.isValu, Instr.matrix?,
        Instr.when,
      Instr.wideStoreData, Instr.isTrans, Instr.loadsLds, Instr.meets, Instr.vwrites,
          Instr.soperands,
          Instr.addressScalars]

/-- Between instructions of copies only a store asks for a state. -/
theorem copy_states (target : Target) (first second : CopyStep) (a b : Instr) (inA : a ∈ first.code)
    (inB : b ∈ second.code) : requiredStates target a b ≤ 1 ∧
      ((∀ count temp dst, a ≠ .store count temp dst) → requiredStates target a b = 0) := by
  simp only [CopyStep.code, waitAll, List.mem_cons, List.not_mem_nil, or_false] at inA inB
  rcases inA with rfl | rfl | rfl | rfl <;> rcases inB with rfl | rfl | rfl | rfl <;>
    simp [requiredStates, Instr.scalarRules, Instr.matrixRules, Instr.isValu, Instr.matrix?,
        Instr.when,
      Instr.isTrans, Instr.loadsLds, Instr.wideStoreData, meets_nil] <;>
    repeat (split <;> try omega)

theorem copies_spaced_expected : CopiesSpacedExpected := by
  refine ⟨fun target steps => ?_, fun target => by cases target <;> decide⟩
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    have later : ∀ instr ∈ rest.flatMap CopyStep.code, ∃ other : CopyStep, instr ∈ other.code :=
        fun instr member => by
      obtain ⟨other, -, here⟩ := List.mem_flatMap.mp member
      exact ⟨other, here⟩
    have states : ∀ a ∈ step.code, ∀ b, (b ∈ step.code ∨ b ∈ rest.flatMap CopyStep.code) →
        requiredStates target a b ≤ 1 ∧
          ((∀ count temp dst, a ≠ .store count temp dst) → requiredStates target a b = 0) := by
      rintro a inA b (inB | inB)
      · exact copy_states target step step a b inA inB
      · obtain ⟨other, here⟩ := later b inB
        exact copy_states target step other a b inA here
    rw [List.flatMap_cons]
    generalize rest.flatMap CopyStep.code = tail at ih states
    let load : Instr := .load step.count step.temp step.src
    let store : Instr := .store step.count step.temp step.dst
    have idle_ : ∀ a ∈ step.code, (∀ count temp dst,
        a ≠ .store count temp dst) → ∀ list : List Instr,
        (∀ b ∈ list, b ∈ step.code ∨ b ∈ tail) → spacedAfter target a 0 list = true :=
            fun a inA other list inside =>
      spacedAfter_of_le _ _ _ _ fun b member => ((states a inA b (inside b member)).2 other).le
    have waits : spacedAfter target store 0 (.nop 1 :: tail) = true :=
      spacedAfter_idle target store 1 0 tail (spacedAfter_of_le _ _ _ _ fun b member =>
        (states store (by simp [CopyStep.code, store]) b (.inr member)).1)
    change wellSpaced target (load :: waitAll :: store :: .nop 1 :: tail) = true
    simp only [wellSpaced, Bool.and_eq_true]
    refine ⟨idle_ _ (by simp [CopyStep.code, load]) (by intros; simp [load]) _ ?_, idle_ _
        (by simp [CopyStep.code]) (by intros; simp [waitAll]) _ ?_, waits,
      idle_ _ (by simp [CopyStep.code]) (by intros; simp) _ ?_, ih⟩ <;>
    · intro b member
      simp only [CopyStep.code, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at member ⊢
      first
        | exact .inr member
        | exact .inr (.inr member)
        | exact .inr (.inr (.inr (.inr member)))

/-- A store of one dword needs no state for its data. -/
theorem narrow_store_data (temp : Nat) (dst : Address) :
    Instr.wideStoreData (.store 1 temp dst) = [] := by
  cases dst with
  | bufferBase target addr resource base offset => cases base <;> rfl
  | _ => rfl

set_option maxHeartbeats 1000000 in
theorem transfers_spaced_expected : TransfersSpacedExpected := by
  intro target src dst temp saved
  refine ⟨fun within => ?_, fun below byte size low scalars => ?_, fun op => ?_⟩
  · refine spaced_of_free _ _ fun first inFirst second inSecond => ?_
    simp only [boxBefore, fillAfter, waitAll, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false]
      at inFirst inSecond
    rcases inFirst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases inSecond with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [requiredStates, Instr.scalarRules, Instr.matrixRules, Instr.isValu, Instr.matrix?,
          Instr.when,
        Instr.isTrans, Instr.loadsLds, Instr.movesResult, ↓narrow_store_data, Instr.wideStoreData,
            Instr.swrites,
            meets_nil]
  · have free : ∀ address, address = src ∨ address = dst →
        Instr.meets [below, below + 1] (Instr.addressScalars address) = false :=
            fun address which => by
      simp only [Instr.meets, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
          List.contains_eq_mem,
        decide_eq_false_iff_not]
      constructor <;> intro member <;>
      · have := scalars _ (List.mem_append.mpr (which.imp (· ▸ member) (· ▸ member)))
        omega
    have freeSrc := free src (.inl rfl)
    have freeDst := free dst (.inr rfl)
    refine spaced_of_pairs _ _ ?_
    simp [fillBefore, fillAfter, waitAll, requiredStates, Instr.scalarRules, Instr.matrixRules,
        Instr.isValu,
      Instr.matrix?, Instr.when, Instr.isTrans, Instr.loadsLds, Instr.movesResult,
          ↓narrow_store_data, Instr.wideStoreData,
          Instr.swrites, Instr.soperands, meets_nil, freeSrc,
      freeDst]
  · refine spaced_of_free _ _ fun first inFirst second inSecond => ?_
    simp only [waitAll, List.mem_cons, List.not_mem_nil, or_false] at inFirst inSecond
    rcases inFirst with rfl | rfl | rfl <;> rcases inSecond with rfl | rfl | rfl <;>
      simp [requiredStates, Instr.scalarRules, Instr.matrixRules, Instr.isValu, Instr.matrix?,
          Instr.when,
        Instr.isTrans, Instr.loadsLds, Instr.movesResult, ↓narrow_store_data, Instr.wideStoreData,
            meets_nil]

theorem padded_spaced_expected : PaddedSpacedExpected := padded_spaced

end AMDGPU.Lowering.Rows
