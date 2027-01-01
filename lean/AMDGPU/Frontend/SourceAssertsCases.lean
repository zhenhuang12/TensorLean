import AMDGPU.Frontend.LineInfoCases
import AMDGPU.Frontend.SourceAssertsSpec
import Lean.Elab.Tactic
import AMDGPU.Frontend.Stages

/-! Source assertions are read without changing the source, and stand at the code of their statement. -/

namespace AMDGPU.Frontend

theorem marks_lines {name : String} : ∀ {lines : List Line} {number depth : Nat} {marked : List Mark},
    marks name number depth lines = .ok marked → marked.length = lines.length ∧
      ∀ (i : Nat) (line : Line) (mark : Mark), lines[i]? = some line → marked[i]? = some mark →
        mark ≠ .source → isComment line = true := by
  intro lines
  induction lines with
  | nil =>
    intro number depth marked found
    cases depth <;> cases found
    exact ⟨rfl, by simp⟩
  | cons first rest ih =>
    intro number depth marked found
    have extend : ∀ {own : Mark} {later : List Mark}, (own ≠ .source → isComment first = true) →
        (∃ number depth, marks name number depth rest = .ok later) →
        (own :: later).length = (first :: rest).length ∧
          ∀ (i : Nat) (line : Line) (mark : Mark), (first :: rest)[i]? = some line →
            (own :: later)[i]? = some mark → mark ≠ .source → isComment line = true := by
      rintro own later comment ⟨number, depth, tail⟩
      obtain ⟨length, comments⟩ := ih tail
      refine ⟨by simp [length], fun i line mark here marker other => ?_⟩
      cases i with
      | zero => cases here; cases marker; exact comment other
      | succ i => exact comments i line mark here marker other
    cases depth <;> simp only [marks] at found <;> split at found
    · obtain ⟨later, tail, found⟩ := Result.bind_ok found
      cases found
      exact extend (fun other => absurd rfl other) ⟨_, _, tail⟩
    · obtain ⟨_, own, found⟩ := Result.bind_ok found
      obtain ⟨_, _, found⟩ := Result.bind_ok found
      obtain ⟨_, _, found⟩ := Result.bind_ok found
      obtain ⟨later, tail, found⟩ := Result.bind_ok found
      cases found
      exact extend (fun _ => require_ok own) ⟨_, _, tail⟩
    · obtain ⟨later, tail, found⟩ := Result.bind_ok found
      cases found
      exact extend (fun other => absurd rfl other) ⟨_, _, tail⟩
    · obtain ⟨_, own, found⟩ := Result.bind_ok found
      obtain ⟨_, _, found⟩ := Result.bind_ok found
      obtain ⟨_, _, found⟩ := Result.bind_ok found
      obtain ⟨later, tail, found⟩ := Result.bind_ok found
      cases found
      exact extend (fun _ => require_ok own) ⟨_, _, tail⟩

theorem firstChange_none : ∀ {found source : List Line} {number : Nat},
    firstChange number found source = none → found = source := by
  intro found
  induction found with
  | nil => intro source number same; cases source with
    | nil => rfl
    | cons => cases same
  | cons line found ih =>
    intro source number same
    cases source with
    | nil => cases same
    | cons expected source =>
      unfold firstChange at same
      split at same
      · rename_i equal; rw [equal, ih same]
      · cases same

theorem assertAt_placed {name : String} {source : List Line} {number count : Nat} {text : List Line}
    {a : SourceAssert} (found : assertAt name source number count text = .ok a) :
    a.file = name ∧ a.line = number ∧ Placed source a count := by
  unfold assertAt at found
  dsimp only at found
  obtain ⟨⟨claim, hints⟩, _, found⟩ := Result.bind_ok found
  dsimp only at found
  split at found
  · rename_i skipped first
    cases found
    obtain ⟨inside, code, before⟩ := List.findIdx?_eq_some_iff_getElem.1 first
    rw [List.length_drop] at inside
    have here : source[count + skipped]? = some (source[count + skipped]'(by omega)) :=
      List.getElem?_eq_getElem _
    refine ⟨rfl, rfl, by dsimp only; omega, by dsimp only; omega,
      ⟨source[count + skipped]'(by omega), here, by simpa using code, ?_⟩, ?_⟩
    · dsimp only; rw [here]; rfl
    · intro j line low high at_
      dsimp only at high
      obtain ⟨small, same⟩ := List.getElem?_eq_some_iff.1 at_
      have := before (j - count) (by omega)
      simp only [List.getElem_drop, show count + (j - count) = j by omega, same] at this
      simpa using this
  · cases found

theorem assertsFrom_placed {name : String} {source : List Line} :
    ∀ {rest : List (Line × Mark)} {number count : Nat} {asserts : List SourceAssert},
      assertsFrom name source number count rest = .ok asserts →
      asserts.length = (rest.map (·.2)).countP (· = .first) ∧
      ∀ a ∈ asserts, a.file = name ∧ ∃ i, (rest.map (·.2))[i]? = some .first ∧ a.line = number + i ∧
        Placed source a (count + ((rest.map (·.2)).take i).countP (· = .source)) := by
  intro rest
  induction rest with
  | nil => intro number count asserts found; cases found; simp
  | cons entry rest ih =>
    intro number count asserts found
    obtain ⟨line, mark⟩ := entry
    cases mark with
    | source =>
      obtain ⟨length, placed⟩ := ih found
      refine ⟨by simpa using length, fun a member => ?_⟩
      obtain ⟨file, i, first, at_, place⟩ := placed a member
      refine ⟨file, i + 1, by simpa using first, by omega, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using place
    | more =>
      obtain ⟨length, placed⟩ := ih found
      refine ⟨by simpa using length, fun a member => ?_⟩
      obtain ⟨file, i, first, at_, place⟩ := placed a member
      exact ⟨file, i + 1, by simpa using first, by omega, by simpa using place⟩
    | first =>
      unfold assertsFrom at found
      obtain ⟨here, own, found⟩ := Result.bind_ok found
      obtain ⟨later, tail, found⟩ := Result.bind_ok found
      cases found
      obtain ⟨length, placed⟩ := ih tail
      refine ⟨by simpa using length, fun a member => ?_⟩
      rcases List.mem_cons.1 member with rfl | member
      · obtain ⟨file, at_, place⟩ := assertAt_placed own
        exact ⟨file, 0, rfl, at_, by simpa using place⟩
      · obtain ⟨file, i, first, at_, place⟩ := placed a member
        exact ⟨file, i + 1, by simpa using first, by omega, by simpa using place⟩

/-- What a successful reading consists of. -/
theorem readSourceAsserts_ok {name : String} {source annotated : List Line}
    {asserts : List SourceAssert} (found : readSourceAsserts name source annotated = .ok asserts) :
    ∃ marked, marks name 1 0 annotated = .ok marked ∧ unannotated annotated marked = source ∧
      assertsFrom name source 1 0 (annotated.zip marked) = .ok asserts := by
  unfold readSourceAsserts at found
  obtain ⟨marked, marking, found⟩ := Result.bind_ok found
  split at found
  · cases found
  · rename_i same
    exact ⟨marked, marking, firstChange_none same, found⟩

theorem read_asserts_expected : ReadAssertsExpected := by
  intro name source annotated asserts found
  obtain ⟨marked, marking, same, found⟩ := readSourceAsserts_ok found
  have whole : (annotated.zip marked).map (·.2) = marked :=
    List.map_snd_zip (Nat.le_of_eq (marks_lines marking).1)
  obtain ⟨length, placed⟩ := assertsFrom_placed found
  rw [whole] at length placed
  refine ⟨marked, marking, same, length, fun a member => ?_⟩
  obtain ⟨file, i, first, at_, place⟩ := placed a member
  have : a.line - 1 = i := by omega
  rw [this]
  exact ⟨file, first, by omega, by simpa using place⟩

theorem place_expected : PlaceExpected := by
  intro a k info words found
  unfold SourceAssert.words at found
  dsimp only at found
  split at found
  · cases found
  · rename_i some_
    cases found
    refine ⟨by simpa using some_, fun pc => ?_⟩
    rw [mem_wordsFrom]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨⟨file, line⟩, member, range, same⟩
      dsimp only at range same
      subst same
      exact ⟨line, member, range⟩
    · rintro ⟨line, member, range⟩
      exact ⟨(a.file, line), member, range, rfl⟩

/-- Close `a = b` by letting the kernel evaluate both sides. `decide +kernel` needs a decidable
equality, which `SrcExpr` lacks, and `rfl` evaluates outside the kernel first, which takes gigabytes. -/
elab "kernel_rfl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun goal => do
  let some (_, left, _) := (← Lean.Meta.whnfR (← goal.getType)).eq?
    | throwError "kernel_rfl: not an equation"
  goal.assign (← Lean.Meta.mkEqRefl left)
  return []

theorem example_expected : ExampleExpected := by
  exact ⟨by kernel_rfl, by kernel_rfl⟩

theorem placed_nil (file : File) (read : (file.onlyKernel >>= fun _ => file.lineInfo).isOk = true) :
    placedWords file [] = .ok [] := by
  unfold placedWords
  cases kernel : file.onlyKernel with
  | error => rw [kernel] at read; cases read
  | ok k =>
    rw [kernel] at read
    change file.lineInfo.isOk = true at read
    cases info : file.lineInfo with
    | error => rw [info] at read; cases read
    | ok => rfl

/-- Assertions are placed one by one. -/
theorem placed_cons {file : File} {first : SourceAssert} {rest : List SourceAssert} {own : List Nat}
    {later : List (List Nat)} (here : placedWords file [first] = .ok [own])
    (tail : placedWords file rest = .ok later) : placedWords file (first :: rest) = .ok (own :: later) := by
  unfold placedWords at here tail ⊢
  obtain ⟨k, kernel, here⟩ := Result.bind_ok here
  obtain ⟨info, lines, here⟩ := Result.bind_ok here
  obtain ⟨k', kernel', tail⟩ := Result.bind_ok tail
  obtain ⟨info', lines', tail⟩ := Result.bind_ok tail
  cases kernel.symm.trans kernel'
  cases lines.symm.trans lines'
  rw [List.mapM_cons] at here
  obtain ⟨words, found, here⟩ := Result.bind_ok here
  cases here
  have all : (first :: rest).mapM (·.words k info) = .ok (own :: later) := by
    rw [List.mapM_cons, found, tail]; rfl
  rw [kernel, lines]
  exact all

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem captured_places_expected : CapturedPlacesExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    repeat' first
      | exact placed_nil _ (by decide +kernel)
      | refine placed_cons (by decide +kernel) ?_

theorem wrong_asserts_expected : WrongAssertsExpected := by
  unfold WrongAssertsExpected; decide +kernel

theorem no_place_expected : NoPlaceExpected := by
  decide_each [NoPlaceExpected]

end AMDGPU.Frontend
