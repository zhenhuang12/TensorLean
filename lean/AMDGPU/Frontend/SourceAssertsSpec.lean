import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.SourceAsserts

/-!
Expected reading and placing of source assertions, the counterpart of `Frontend/SourceAsserts.lean`.
`tests/amdgpu/SourceAssertsRun.lean` reads annotated copies of the four captured source files with the
same functions. No proofs are imported.
-/

namespace AMDGPU.Frontend

/-- `a` stands before the first line of code behind the first `count` source lines. -/
def Placed (source : List Line) (a : SourceAssert) (count : Nat) : Prop :=
  count < a.before ∧ a.before ≤ a.beforeLast ∧
  (∃ line, source[a.before - 1]? = some line ∧ isCode line = true ∧
    a.beforeText = String.ofList (trim line)) ∧
  ∀ skipped line, count ≤ skipped → skipped + 1 < a.before → source[skipped]? = some line →
    isCode line = false

/-- Reading succeeds only if the copy without its assertions is the captured source. Every marked
assertion is read, with its line in the copy, and stands before the next line of code. -/
def ReadAssertsExpected : Prop :=
  ∀ (name : String) (source annotated : List Line) (asserts : List SourceAssert),
    readSourceAsserts name source annotated = .ok asserts →
    ∃ marked, marks name 1 0 annotated = .ok marked ∧ unannotated annotated marked = source ∧
      asserts.length = marked.countP (· = .first) ∧
      ∀ a ∈ asserts, a.file = name ∧ marked[a.line - 1]? = some .first ∧ 0 < a.line ∧
        Placed source a ((marked.take (a.line - 1)).countP (· = .source))

/-- An assertion's words are the instructions whose location, or a call site they are inlined at, is on
a line of its statement. There is at least one. -/
def PlaceExpected : Prop :=
  ∀ (a : SourceAssert) (k : Kernel) (info : LineInfo) (words : List Nat),
    a.words k info = .ok words → words ≠ [] ∧
      ∀ pc, pc ∈ words ↔ pc < k.words.length ∧ ∃ line, (a.file, line) ∈ info.chain (k.addressOf pc) ∧
        a.before ≤ line ∧ line ≤ a.beforeLast

/-! ### Reading -/

/-- Lines of the captured `bwd.py` with two assertions between them. -/
def annotatedExample : List Line := [
  "    mask_md = mask_m[:, None]",
  "    # compute and write-back to delta",
  "    # TENSORLEAN_ASSERT(0 <= pid_m * PRE_BLOCK and not IS_FP8, tensorlean.by_nonlinear())",
  "    # NOTE: Both o and do are FP32",
  "    delta = tl.sum(o.to(tl.float32) * do.to(tl.float32), axis=1)",
  "    # TENSORLEAN_ASSERT(hid < 2 ** 4,",
  "    #     tensorlean.cases(bid == 0, bid > 0), tensorlean.rlimit(3))",
  "",
  "    off_delta = (",
  "        bid * stride_delta_b",
  "        + offs_m * stride_delta_m",
  "    )"].map (·.toList)

/-- Lines that end in blanks: an assertion on one line, one on two lines, and the code around them. -/
def blankExample : List Line := [
  "a = 1  ",
  "# TENSORLEAN_ASSERT(a < 2, tensorlean.by_gf2()) \t ",
  "b = 2 \t",
  "# TENSORLEAN_ASSERT(a < 3, ",
  "#   tensorlean.rlimit(3))  ",
  "c = 3 "].map (·.toList)

/-- The same lines without the assertions. -/
def sourceExample : List Line :=
  annotatedExample.zipIdx.filterMap fun (line, i) => if i ∈ [2, 5, 6] then none else some line

def ExampleExpected : Prop :=
  readSourceAsserts "bwd.py" sourceExample annotatedExample = .ok [
    { file := "bwd.py", line := 3, lastLine := 3, before := 4, beforeLast := 4
      beforeText := "delta = tl.sum(o.to(tl.float32) * do.to(tl.float32), axis=1)"
      after := 1, afterText := "mask_md = mask_m[:, None]"
      claim := .binary "and" (.binary "<=" (.num 0) (.binary "*" (.var "pid_m") (.var "PRE_BLOCK")))
        (.unary "not" (.var "IS_FP8"))
      hints := [.byNonlinear] },
    { file := "bwd.py", line := 6, lastLine := 7, before := 6, beforeLast := 9
      beforeText := "off_delta = ("
      after := 4, afterText := "delta = tl.sum(o.to(tl.float32) * do.to(tl.float32), axis=1)"
      claim := .binary "<" (.var "hid") (.binary "**" (.num 2) (.num 4))
      hints := [.cases [.binary "==" (.var "bid") (.num 0), .binary ">" (.var "bid") (.num 0)],
        .rlimit 3] }] ∧
  -- Blanks at the end of a line are in no text and do not hide the closing parenthesis.
  readSourceAsserts "a.py" (["a = 1  ", "b = 2 \t", "c = 3 "].map (·.toList)) blankExample = .ok [
    { file := "a.py", line := 2, lastLine := 2, before := 2, beforeLast := 2, beforeText := "b = 2"
      after := 1, afterText := "a = 1", claim := .binary "<" (.var "a") (.num 2), hints := [.byGf2] },
    { file := "a.py", line := 4, lastLine := 5, before := 3, beforeLast := 3, beforeText := "c = 3"
      after := 2, afterText := "b = 2", claim := .binary "<" (.var "a") (.num 3), hints := [.rlimit 3] }]

/-! ### Places in the captured kernels -/

/-- An assertion before the statement on lines `first` to `last`. -/
def assertBefore (file : String) (first last : Nat) : SourceAssert :=
  { file, line := first, lastLine := first, before := first, beforeLast := last, beforeText := ""
    after := 0, afterText := "", claim := .bool true, hints := [] }

def placedWords (file : File) (asserts : List SourceAssert) : Result (List (List Nat)) := do
  let k ← file.onlyKernel
  let info ← file.lineInfo
  asserts.mapM (·.words k info)

/-- Statements on one line and over several, before and inside loops and in an inlined function. The
words are those `llvm-dwarfdump` gives for the lines. -/
def CapturedPlacesExpected : Prop :=
  placedWords Captures.attnFwd950 [assertBefore "fwd_prefill.py" 1041 1041,
      assertBefore "fwd_prefill.py" 459 459, assertBefore "fwd_prefill.py" 1309 1314] =
    .ok [[83, 85], [1060, 1061, 1081], [1429, 1430, 1433, 1434]] ∧
  placedWords Captures.bwdPreprocess950 [assertBefore "bwd.py" 2830 2830,
      assertBefore "bwd.py" 2814 2820] =
    .ok [[103, 104, 122, 138], [73, 74, 75, 76, 77, 79, 80]] ∧
  placedWords Captures.bwdNoncausal950 [assertBefore "bwd.py" 3141 3141,
      assertBefore "bwd.py" 4137 4143] =
    .ok [[2640, 2641, 2642, 2643, 2644, 2645, 2646, 2647], [170, 171, 173]] ∧
  placedWords Captures.attnFwd942 [assertBefore "fwd_prefill.py" 1174 1174,
      assertBefore "fwd_prefill.py" 592 592, assertBefore "fwd_prefill.py" 1442 1447] =
    .ok [[83, 85], [1105, 1106, 1154], [1783, 1790, 1791]] ∧
  placedWords Captures.bwdPreprocess942 [assertBefore "bwd.py" 2825 2825,
      assertBefore "bwd.py" 2809 2815] =
    .ok [[102, 103, 126, 134], [73, 74, 75, 76, 77, 79, 80]] ∧
  placedWords Captures.bwdNoncausal942 [assertBefore "bwd.py" 3136 3136,
      assertBefore "bwd.py" 4108 4114] =
    .ok [[3843, 3844, 3850, 3851, 3852, 3853, 3854, 3855], [106, 107, 108, 111]]

/-! ### Wrong edits -/

/-- What is said of the example with line `number` of the copy replaced. -/
def exampleMessage (number : Nat) (line : String) : Option String :=
  errorOf (readSourceAsserts "bwd.py" sourceExample (annotatedExample.set (number - 1) line.toList))

/-- A changed source line, an assertion that is not closed, goes on in code or has text behind it, and
claims and hints that cannot be read are rejected with file and line. -/
def WrongAssertsExpected : Prop :=
  exampleMessage 5 "    delta = tl.sum(o.to(tl.float32) * o.to(tl.float32), axis=1)" =
    some "bwd.py:4: the copy differs from the captured source at this line" ∧
  exampleMessage 3 "    pid_m = 0" =
    some "bwd.py:3: the copy differs from the captured source at this line" ∧
  exampleMessage 3 "    # TENSORLEAN_ASSERT(hid < (2" =
    some "bwd.py:5: an assertion continues on comment lines only" ∧
  exampleMessage 3 "    # TENSORLEAN_ASSERT" =
    some "bwd.py:3: TENSORLEAN_ASSERT without its arguments" ∧
  exampleMessage 3 "    # TENSORLEAN_ASSERT(True) and more" = some "bwd.py:3: text behind the assertion" ∧
  exampleMessage 3 "    # TENSORLEAN_ASSERT()" = some "bwd.py:3: expression ends early" ∧
  exampleMessage 3 "    # TENSORLEAN_ASSERT(0 <= hid < 2)" = some "bwd.py:3: chained comparison" ∧
  exampleMessage 3 "    # TENSORLEAN_ASSERT(-not hid)" = some "bwd.py:3: unexpected not" ∧
  exampleMessage 3 "    # TENSORLEAN_ASSERT(tl.sum(o) > 0)" = some "bwd.py:3: call of tl.sum" ∧
  exampleMessage 3 "    # TENSORLEAN_ASSERT(hid > 010)" = some "bwd.py:3: bad number 010" ∧
  exampleMessage 3 "    # TENSORLEAN_ASSERT(hid > 0, tensorlean.by_magic())" =
    some "bwd.py:3: no hint tensorlean.by_magic with these arguments" ∧
  exampleMessage 3 "    # TENSORLEAN_ASSERT(hid > 0, tensorlean.rlimit(0))" =
    some "bwd.py:3: no hint tensorlean.rlimit with these arguments" ∧
  errorOf (readSourceAsserts "bwd.py" ["x = 1".toList]
    ["x = 1".toList, "# TENSORLEAN_ASSERT(x == 1)".toList]) =
      some "bwd.py:2: no code after the assertion"

/-- An assertion before a statement that no instruction comes from has no place: in each capture, the
first line of the file, and a line of the kernel's text in the other source file. -/
def NoPlaceExpected : Prop :=
  ∀ file ∈ [Captures.attnFwd950, Captures.bwdPreprocess950, Captures.bwdNoncausal950,
      Captures.attnFwd942, Captures.bwdPreprocess942, Captures.bwdNoncausal942],
    ∀ source ∈ ["bwd.py", "fwd_prefill.py"],
      (placedWords file [assertBefore source 1 1]).isOk = false

end AMDGPU.Frontend
