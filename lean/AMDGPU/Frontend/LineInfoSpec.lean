import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.LineInfo

/-!
Expected source locations of a kernel's code. PTX has them in `.loc` lines, which
`Frontend/Lex.lean` reads. A code object has them in its DWARF sections. The expected values of the
captured files were computed from the output of `llvm-dwarfdump` (LLVM 18). No proofs are imported.
-/

namespace AMDGPU.Frontend

/-- The code between two consecutive rows of a line table has the location of the first one. -/
def RangesExpected : Prop :=
  ∀ (rows : List File.LineRow) (ranges : List LineRange), File.rangesOf rows = .ok ranges →
    ∀ range, range ∈ ranges ↔ range.start < range.stop ∧ ∃ i next,
      rows[i]? = some (range.start, some range.location) ∧ rows[i + 1]? = some (range.stop, next)

/-- The location of an address comes from a range that holds it, and an address in a range has one. -/
def LocationExpected : Prop :=
  ∀ (info : LineInfo) (address : Nat),
    (∀ place, info.location address = some place →
      ∃ range ∈ info.ranges, range.start ≤ address ∧ address < range.stop ∧ range.location = place) ∧
    ∀ range ∈ info.ranges, range.start ≤ address → address < range.stop →
      (info.location address).isSome

/-- Every call site of an address is that of an inlined call with this address, and all are listed. -/
def SitesExpected : Prop :=
  ∀ (info : LineInfo) (address : Nat) (place : Location), place ∈ info.sites address ↔
    ∃ call ∈ info.calls, call.site = place ∧
      ∃ range ∈ call.ranges, range.1 ≤ address ∧ address < range.2

/-- The words of a source line are those whose location or call sites include it. -/
def WordsAtLineExpected : Prop :=
  ∀ (k : Kernel) (info : LineInfo) (place : Location) (pc : Nat),
    pc ∈ k.wordsAtLine info place ↔ pc < k.words.length ∧ place ∈ info.chain (k.addressOf pc)

/-! ### The captured kernels -/

/-- One number for a list of numbers, by which the reader and `llvm-dwarfdump` are compared. -/
def digest (numbers : List Nat) : Nat :=
  numbers.foldl (fun sum number => (sum * 1000003 + number) % (2 ^ 61 - 1)) 0

/-- The source files of the captured kernels. A place is written as its file's index here. -/
def sourceNames : List String := ["bwd.py", "fwd_prefill.py", "standard.py", "utils.py"]

/-- How many address ranges the line table has and the digest of all of them, each as start, stop, file
and line. Then the digest of the address ranges of the inlined calls. -/
def lineDigest (file : File) : Result (Nat × Nat × Nat) := do
  let info ← file.lineInfo
  return (info.ranges.length,
    digest (info.ranges.flatMap fun r =>
      [r.start, r.stop, sourceNames.idxOf r.location.1, r.location.2]),
    digest (info.calls.flatMap fun call => call.ranges.flatMap fun (start, stop) => [start, stop]))

def CapturedLinesExpected : Prop :=
  lineDigest Captures.attnFwd950 = .ok (392, 352913909817142518, 484753808186270956) ∧
  lineDigest Captures.bwdPreprocess950 = .ok (75, 1467647020188358623, 1363583439497209047) ∧
  lineDigest Captures.bwdNoncausal950 = .ok (501, 2169999481165553547, 1657685669597061181) ∧
  lineDigest Captures.attnFwd942 = .ok (319, 883365178399954737, 728171687551262911) ∧
  lineDigest Captures.bwdPreprocess942 = .ok (81, 564766577404145551, 694749484315408428) ∧
  lineDigest Captures.bwdNoncausal942 = .ok (678, 612463650732728231, 1112048597457179624)
/-- The call sites of the inlined functions, in the order of the debugging entries. -/
def capturedCalls (file : File) : Result (List Location) := do
  return (← file.lineInfo).calls.map (·.site)

def CapturedCallsExpected : Prop :=
  capturedCalls Captures.attnFwd950 = .ok [("fwd_prefill.py", 880), ("fwd_prefill.py", 1149),
    ("fwd_prefill.py", 410), ("standard.py", 191), ("fwd_prefill.py", 425), ("standard.py", 293)] ∧
  capturedCalls Captures.bwdPreprocess950 = .ok [("bwd.py", 2840), ("standard.py", 293)] ∧
  capturedCalls Captures.bwdNoncausal950 = .ok [("bwd.py", 4077), ("bwd.py", 4341), ("bwd.py", 4202),
    ("bwd.py", 4203), ("bwd.py", 4338)] ∧
  capturedCalls Captures.attnFwd942 = .ok [("fwd_prefill.py", 1013), ("fwd_prefill.py", 1282),
    ("fwd_prefill.py", 474), ("standard.py", 191), ("fwd_prefill.py", 489), ("standard.py", 293)] ∧
  capturedCalls Captures.bwdPreprocess942 = .ok [("bwd.py", 2835), ("standard.py", 293)] ∧
  capturedCalls Captures.bwdNoncausal942 = .ok [("bwd.py", 4319), ("bwd.py", 4055), ("bwd.py", 4180),
    ("bwd.py", 4181), ("bwd.py", 4316)]

/-! ### Wrong edits -/

/-- Each capture, with the offsets of `.debug_line`, of its line program and of `.debug_info`. -/
def capturedDebug : List (File × Nat × Nat × Nat) :=
  [(Captures.attnFwd950, 12703, 12905, 11653), (Captures.bwdPreprocess950, 4708, 4890, 4408),
    (Captures.bwdNoncausal950, 19708, 19902, 19047), (Captures.attnFwd942, 15496, 15698, 14870),
    (Captures.bwdPreprocess942, 4778, 4960, 4342), (Captures.bwdNoncausal942, 25701, 25895, 25080)]

/-- What is said of the file's debugging sections with `count` bytes at `offset` replaced. -/
def lineMessage (file : File) (offset count value : Nat) : Option String :=
  errorOf (file.patch offset count value).lineInfo

/-- Another length, version or opcode table, an impossible line, an unknown opcode and an unknown
debugging entry are rejected with their byte. -/
def WrongLinesExpected : Prop :=
  ∀ entry ∈ capturedDebug, let (file, table, program, info) := entry
    lineMessage file table 1 0 = some s!"byte {table}: more than one line table" ∧
    lineMessage file (table + 4) 2 5 =
      some s!"byte {table + 4}: DWARF line table version is 5, expected 4" ∧
    lineMessage file (table + 11) 1 2 =
      some s!"byte {table + 11}: operations per instruction is 2, expected 1" ∧
    lineMessage file (table + 14) 1 0 = some s!"byte {table + 14}: line range 0" ∧
    lineMessage file (table + 6) 1 0 =
      some s!"byte {program}: line program expected at byte {table + 10}" ∧
    lineMessage file program 1 13 = some s!"byte {program}: negative line" ∧
    lineMessage file program 2 0x0f00 =
      some s!"byte {program + 2}: extended line opcode 9 of 15 bytes" ∧
    lineMessage file info 1 0 = some s!"byte {info}: more than one compilation unit" ∧
    lineMessage file (info + 4) 2 5 = some s!"byte {info + 4}: DWARF version is 5, expected 4" ∧
    lineMessage file (info + 10) 1 4 = some s!"byte {info + 10}: address size is 4, expected 8" ∧
    lineMessage file (info + 11) 1 0x7f = some s!"byte {info + 11}: unknown debugging entry 127"

end AMDGPU.Frontend
