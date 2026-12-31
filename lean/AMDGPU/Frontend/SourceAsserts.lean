import AMDGPU.Frontend.LineInfo

/-!
Source assertions of a Triton kernel, the counterpart of `Frontend/SourceAsserts.lean`. An assertion is
a comment on lines of its own in a copy of the captured Python source:

    # TENSORLEAN_ASSERT(claim, tensorlean.by_nonlinear(), …)

A long one continues on further comment lines up to its closing parenthesis. Claims use Python's
expressions over source variables. The other lines of the copy must be the captured source, whose lines
the code object names, so an assertion's place is the source line it stands before.
-/

namespace AMDGPU.Frontend

/-- A source expression. Operators carry Python's names and meaning, `//` rounds down. -/
inductive SrcExpr where
  /-- a variable or a field of one, as written (`BLOCK_M`, `params.b`) -/
  | var (name : String)
  | num (value : Int)
  | bool (value : Bool)
  | none
  /-- a ghost term or a hint, by its name without `tensorlean.` -/
  | ghost (name : String) (args : List SrcExpr)
  | unary (op : String) (arg : SrcExpr)
  | binary (op : String) (lhs rhs : SrcExpr)
  /-- `ifTrue if test else ifFalse` -/
  | cond (test ifTrue ifFalse : SrcExpr)
  | index (array position : SrcExpr)
  deriving Repr, BEq, Inhabited

mutual
  /-- An expression in Python's notation, each operation in parentheses. -/
  def SrcExpr.show : SrcExpr → String
    | .var name => name
    | .num value => toString value
    | .bool value => if value then "True" else "False"
    | .none => "None"
    | .ghost name args => s!"tensorlean.{name}({SrcExpr.showAll args})"
    | .unary op arg => if op = "not" then s!"(not {arg.show})" else s!"({op}{arg.show})"
    | .binary op lhs rhs => s!"({lhs.show} {op} {rhs.show})"
    | .cond test ifTrue ifFalse => s!"({ifTrue.show} if {test.show} else {ifFalse.show})"
    | .index array position => s!"{array.show}[{position.show}]"

  /-- Expressions with commas between them. -/
  def SrcExpr.showAll : List SrcExpr → String
    | [] => ""
    | [last] => last.show
    | first :: rest => s!"{first.show}, {SrcExpr.showAll rest}"
end

/-- How the conditions of an assertion are proved. -/
inductive Hint where
  | byBitvector | byNonlinear | byGf2
  /-- by induction over the loop at whose head the assertion stands -/
  | byInduction
  /-- a case split, the cases covering every run -/
  | cases (conditions : List SrcExpr)
  /-- `units` times the usual budget -/
  | rlimit (units : Nat)
  /-- read memory as its writers wrote it -/
  | expandReads
  /-- use the assertion for one property only -/
  | forNoWraps | forStructural | forFunctional
  deriving Repr, BEq

def Hint.show : Hint → String
  | .byBitvector => "by_bitvector"
  | .byNonlinear => "by_nonlinear"
  | .byGf2 => "by_gf2"
  | .byInduction => "by_induction"
  | .cases conditions => s!"cases({SrcExpr.showAll conditions})"
  | .rlimit units => s!"rlimit({units})"
  | .expandReads => "expand_reads"
  | .forNoWraps => "for_no_wraps"
  | .forStructural => "for_structural"
  | .forFunctional => "for_functional"

structure SourceAssert where
  /-- the source file, by its name -/
  file : String
  /-- first and last line in the annotated copy -/
  line : Nat
  lastLine : Nat
  /-- The place: first and last source line of the statement the assertion stands before, and the text
  of the first. -/
  before : Nat
  beforeLast : Nat
  beforeText : String
  /-- the source line it follows, 0 at the start of the file, and its text -/
  after : Nat
  afterText : String
  claim : SrcExpr
  hints : List Hint
  deriving Repr, BEq

/-! ### Expressions -/

inductive SrcToken where
  | name (text : String)
  | num (value : Nat)
  | op (text : String)
  deriving Repr, DecidableEq

def isNameStart (c : Char) : Bool := c.isAlpha || c == '_'
def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

def digit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

def digits (base : Nat) (text : List Char) : Option Nat :=
  if text.isEmpty then none else text.foldlM (fun value c => do
    let d ← digit? c
    if d < base then some (base * value + d) else none) 0

/-- Python's integer literals: decimal without leading zeros, and hexadecimal. -/
def number? : List Char → Option Nat
  | '0' :: 'x' :: rest => digits 16 rest
  | ['0'] => some 0
  | '0' :: _ => none
  | text => digits 10 text

def operators : List String :=
  ["**", "//", "<<", ">>", "<=", ">=", "==", "!=", "+", "-", "*", "/", "%", "<", ">", "&", "|", "^",
    "~", "(", ")", "[", "]", ","]

def lexSource : (fuel : Nat) → List Char → Result (List SrcToken)
  | _, [] => .ok []
  | 0, _ => .error "expression too long"
  | fuel + 1, c :: rest =>
    if c.isWhitespace then lexSource fuel rest
    else if isNameStart c then
      let text := (c :: rest).takeWhile isNameChar
      return .name (String.ofList text) :: (← lexSource fuel ((c :: rest).dropWhile isNameChar))
    else if c.isDigit then
      let text := (c :: rest).takeWhile isNameChar
      match number? text with
      | some value => return .num value :: (← lexSource fuel ((c :: rest).dropWhile isNameChar))
      | none => .error s!"bad number {String.ofList text}"
    else match operators.find? fun op => op.toList.isPrefixOf (c :: rest) with
      | some op => return .op op :: (← lexSource fuel ((c :: rest).drop op.toList.length))
      | none => .error s!"unexpected character {c}"

def SrcToken.text : SrcToken → String
  | .name text | .op text => text
  | .num value => toString value

/-- Binding strength of Python's binary operators, `not` between `and` and the comparisons. -/
def precedence : SrcToken → Option Nat
  | .name "or" => some 1
  | .name "and" => some 2
  | .op op =>
    if ["<", "<=", ">", ">=", "==", "!="].contains op then some 4
    else match op with
      | "|" => some 5
      | "^" => some 6
      | "&" => some 7
      | "<<" | ">>" => some 8
      | "+" | "-" => some 9
      | "*" | "/" | "//" | "%" => some 10
      | "**" => some 12
      | _ => none
  | _ => none

def keywords : List String :=
  ["and", "or", "not", "if", "else", "in", "is", "lambda", "for", "await", "yield"]

/-- The next token must be `op`. -/
def expectOp (op : String) : List SrcToken → Result (List SrcToken)
  | .op found :: rest => if found = op then .ok rest else .error s!"expected {op}, found {found}"
  | token :: _ => .error s!"expected {op}, found {token.text}"
  | [] => .error s!"expected {op} at the end"

mutual
  /-- An expression and the tokens after it. -/
  def expression : (fuel : Nat) → List SrcToken → Result (SrcExpr × List SrcToken)
    | 0, _ => .error "expression nested too deeply"
    | fuel + 1, tokens => do
      let (value, rest) ← binaryFrom fuel 1 tokens
      match rest with
      | .name "if" :: rest =>
        let (test, rest) ← binaryFrom fuel 1 rest
        let .name "else" :: rest := rest | .error "if without else"
        let (other, rest) ← expression fuel rest
        return (.cond test value other, rest)
      | _ => return (value, rest)

  /-- Operators that bind at least as strongly as `least`. -/
  def binaryFrom : (fuel least : Nat) → List SrcToken → Result (SrcExpr × List SrcToken)
    | 0, _, _ => .error "expression nested too deeply"
    | fuel + 1, least, tokens => do
      let (first, rest) ← match tokens with
        | .name "not" :: rest =>
          -- an operand of a comparison or a stronger operator cannot start with `not`
          if 3 < least then .error "unexpected not" else do
            let (value, rest) ← binaryFrom fuel 3 rest
            pure (.unary "not" value, rest)
        | _ => operand fuel tokens
      continueBinary fuel least first rest

  def continueBinary : (fuel least : Nat) → SrcExpr → List SrcToken → Result (SrcExpr × List SrcToken)
    | 0, _, _, _ => .error "expression nested too deeply"
    | _ + 1, _, first, [] => .ok (first, [])
    | fuel + 1, least, first, token :: rest =>
      match precedence token with
      | none => .ok (first, token :: rest)
      | some strength =>
        if strength < least then .ok (first, token :: rest) else do
          -- `**` groups to the right, the others to the left
          let (second, after) ← binaryFrom fuel (if strength = 12 then 11 else strength + 1) rest
          if strength = 4 && (after.head?.bind precedence) == some 4 then
            .error "chained comparison"
          continueBinary fuel least (.binary token.text first second) after

  def operand : (fuel : Nat) → List SrcToken → Result (SrcExpr × List SrcToken)
    | 0, _ => .error "expression nested too deeply"
    | _ + 1, [] => .error "expression ends early"
    | fuel + 1, .num value :: rest => subscripts fuel (.num value) rest
    | fuel + 1, .op op :: rest =>
      if op = "(" then do
        let (value, rest) ← expression fuel rest
        subscripts fuel value (← expectOp ")" rest)
      else if ["-", "+", "~"].contains op then do
        let (value, rest) ← binaryFrom fuel 11 rest
        return (.unary op value, rest)
      else .error s!"unexpected {op}"
    | fuel + 1, .name name :: rest =>
      if name = "True" then .ok (.bool true, rest)
      else if name = "False" then .ok (.bool false, rest)
      else if name = "None" then .ok (.none, rest)
      else if keywords.contains name then .error s!"unexpected {name}"
      else match rest with
        | .op "(" :: rest =>
          if "tensorlean.".toList.isPrefixOf name.toList then do
            let ghost := String.ofList (name.toList.drop 11)
            match rest with
            | .op ")" :: rest => return (.ghost ghost [], rest)
            | _ =>
              let (args, rest) ← arguments fuel rest
              return (.ghost ghost args, ← expectOp ")" rest)
          else .error s!"call of {name}"
        | _ => subscripts fuel (.var name) rest

  def subscripts : (fuel : Nat) → SrcExpr → List SrcToken → Result (SrcExpr × List SrcToken)
    | 0, _, _ => .error "expression nested too deeply"
    | fuel + 1, value, .op "[" :: rest => do
      let (position, rest) ← expression fuel rest
      subscripts fuel (.index value position) (← expectOp "]" rest)
    | _ + 1, value, rest => .ok (value, rest)

  /-- Expressions between commas. -/
  def arguments : (fuel : Nat) → List SrcToken → Result (List SrcExpr × List SrcToken)
    | 0, _ => .error "expression nested too deeply"
    | fuel + 1, tokens => do
      let (first, rest) ← expression fuel tokens
      match rest with
      | .op "," :: rest =>
        let (others, rest) ← arguments fuel rest
        return (first :: others, rest)
      | _ => return ([first], rest)
end

def hintOf : SrcExpr → Result Hint
  | .ghost "by_bitvector" [] => .ok .byBitvector
  | .ghost "by_nonlinear" [] => .ok .byNonlinear
  | .ghost "by_gf2" [] => .ok .byGf2
  | .ghost "by_induction" [] => .ok .byInduction
  | .ghost "cases" conditions => .ok (.cases conditions)
  | .ghost "rlimit" [.num (.ofNat (units + 1))] => .ok (.rlimit (units + 1))
  | .ghost "expand_reads" [] => .ok .expandReads
  | .ghost "for_no_wraps" [] => .ok .forNoWraps
  | .ghost "for_structural" [] => .ok .forStructural
  | .ghost "for_functional" [] => .ok .forFunctional
  | .ghost name _ => .error s!"no hint tensorlean.{name} with these arguments"
  | _ => .error "a hint is a call of tensorlean"

/-- Claim and hints from the text between the parentheses. -/
def parseAssert (text : List Char) : Result (SrcExpr × List Hint) := do
  let tokens ← lexSource (text.length + 1) text
  let (parts, rest) ← arguments (8 * tokens.length + 8) tokens
  match rest, parts with
  | [], claim :: hints => return (claim, ← hints.mapM hintOf)
  | token :: _, _ => .error s!"unexpected {token.text}"
  | [], [] => .error "no claim"

/-! ### Lines -/

/-- A source line without its end. -/
abbrev Line := List Char

/-- The lines of a file. The last one is empty if the file ends with a line end. -/
def linesFrom : (current : List Nat) → (done : List Line) → (bytes : List Nat) → List Line
  | current, done, [] => ((current.reverse.map Char.ofNat) :: done).reverse
  | current, done, byte :: rest =>
    if byte = 10 then linesFrom [] ((current.reverse.map Char.ofNat) :: done) rest
    else linesFrom (byte :: current) done rest

def File.lines (file : File) : List Line := linesFrom [] [] file.bytes

def trimLeft (line : Line) : Line := line.dropWhile Char.isWhitespace

def trim (line : Line) : Line := (trimLeft (trimLeft line).reverse).reverse

def isComment (line : Line) : Bool := (trimLeft line).head? == some '#'

/-- The comment's text behind `#`. -/
def commentText (line : Line) : Line := (trimLeft line).drop 1

/-- What an assertion comment starts with, behind `#`. -/
def assertStart : List Char := "TENSORLEAN_ASSERT".toList

def startsAssert (line : Line) : Bool :=
  isComment line && assertStart.isPrefixOf (trimLeft (commentText line))

/-- Parentheses open after `text`, if `depth` are before. The text behind the last closing one. -/
def closing : (depth : Nat) → List Char → Nat × List Char
  | depth, [] => (depth, [])
  | depth, c :: rest =>
    if c = '(' then closing (depth + 1) rest
    else if c = ')' then if depth ≤ 1 then (0, rest) else closing (depth - 1) rest
    else closing depth rest

/-- A line of the annotated copy. -/
inductive Mark where
  | source
  /-- the first line of an assertion -/
  | first
  /-- a further line of an assertion -/
  | more
  deriving DecidableEq, Repr

/-- Tell assertion lines from source lines. `depth` parentheses of an assertion are open. -/
def marks (name : String) : (number depth : Nat) → List Line → Result (List Mark)
  | _, 0, [] => .ok []
  | number, _ + 1, [] => .error s!"{name}:{number}: assertion without its closing parenthesis"
  | number, depth, line :: rest => do
    if depth = 0 && !startsAssert line then
      return .source :: (← marks name (number + 1) 0 rest)
    require (isComment line) s!"{name}:{number}: an assertion continues on comment lines only"
    let text := if depth = 0 then (trimLeft (commentText line)).drop assertStart.length
      else commentText line
    require (depth != 0 || (trimLeft text).head? == some '(')
      s!"{name}:{number}: TENSORLEAN_ASSERT without its arguments"
    let (after, behind) := closing depth text
    require ((trim behind).isEmpty) s!"{name}:{number}: text behind the assertion"
    return (if depth = 0 then .first else .more) :: (← marks name (number + 1) after rest)

/-- The lines of the annotated copy that are not assertions. -/
def unannotated (lines : List Line) (marked : List Mark) : List Line :=
  ((lines.zip marked).filter (·.2 = .source)).map (·.1)

/-- Whether a line holds code. -/
def isCode (line : Line) : Bool := !(trim line).isEmpty && !isComment line

/-- Inside of what a line ends: brackets, and a string with its quote, tripled or not. -/
structure Inside where
  depth : Nat := 0
  quote : Option (Char × Bool) := none
  /-- the line ends with a backslash -/
  continued : Bool := false

/-- Follow brackets, strings and comments along a line. -/
def inside : (fuel : Nat) → Inside → Line → Inside
  | 0, state, _ => state
  | _, state, [] => { state with quote := state.quote.filter (·.2) }
  | _, state, ['\\'] => { state with continued := true }
  | fuel + 1, state, c :: rest =>
    match state.quote with
    | some (q, triple) =>
      if c = '\\' then inside fuel state (rest.drop 1)
      else if c = q then
        if !triple then inside fuel { state with quote := none } rest
        else if [q, q].isPrefixOf rest then inside fuel { state with quote := none } (rest.drop 2)
        else inside fuel state rest
      else inside fuel state rest
    | none =>
      if c = '#' then state
      else if c = '"' || c = '\'' then
        if [c, c].isPrefixOf rest then inside fuel { state with quote := some (c, true) } (rest.drop 2)
        else inside fuel { state with quote := some (c, false) } rest
      else if c = '(' || c = '[' || c = '{' then inside fuel { state with depth := state.depth + 1 } rest
      else if c = ')' || c = ']' || c = '}' then inside fuel { state with depth := state.depth - 1 } rest
      else inside fuel state rest

/-- Lines after the first one that belong to the same statement. -/
def statementRest : Inside → List Line → Nat
  | _, [] => 0
  | state, line :: rest =>
    let after := inside (line.length + 1) { state with continued := false } line
    if after.depth = 0 && after.quote.isNone && !after.continued then 0
    else statementRest after rest + 1

/-- The assertion on the lines from `number` on, with `count` source lines before it. -/
def assertAt (name : String) (source : List Line) (number count : Nat) (text : List Line) :
    Result SourceAssert := do
  let at_ := s!"{name}:{number}: "
  let whole := ((text.map commentText).intersperse [' ']).flatten
  let arguments := (trimLeft ((trimLeft whole).drop assertStart.length)).drop 1
  -- the closing parenthesis is the last character
  let (claim, hints) ← (parseAssert (trim arguments).dropLast).mapError (at_ ++ ·)
  let some skipped := (source.drop count).findIdx? isCode | .error (at_ ++ "no code after the assertion")
  let before := count + skipped
  let line := source[before]?.getD []
  let after := ((source.take count).reverse.findIdx? isCode).map fun back => count - back
  return { file := name, line := number, lastLine := number + text.length - 1, before := before + 1
           beforeLast := before + 1 + statementRest {} (source.drop before)
           beforeText := String.ofList (trim line), after := after.getD 0
           afterText := String.ofList (trim ((after.bind fun n => source[n - 1]?).getD []))
           claim, hints }

/-- Go through the annotated lines and read the assertion that starts at each first line. -/
def assertsFrom (name : String) (source : List Line) :
    (number count : Nat) → List (Line × Mark) → Result (List SourceAssert)
  | _, _, [] => .ok []
  | number, count, (_, .source) :: rest => assertsFrom name source (number + 1) (count + 1) rest
  | number, count, (_, .more) :: rest => assertsFrom name source (number + 1) count rest
  | number, count, (line, .first) :: rest => do
    let more := (rest.takeWhile (·.2 = .more)).map (·.1)
    let here ← assertAt name source number count (line :: more)
    return here :: (← assertsFrom name source (number + 1) count rest)

/-- The first source line that the annotated copy changes, if any. -/
def firstChange : (number : Nat) → (found source : List Line) → Option Nat
  | _, [], [] => none
  | number, line :: found, expected :: source =>
    if line = expected then firstChange (number + 1) found source else some number
  | number, _, _ => some number

/-- The assertions in an annotated copy of the captured source file `name`. -/
def readSourceAsserts (name : String) (source annotated : List Line) : Result (List SourceAssert) := do
  let marked ← marks name 1 0 annotated
  match firstChange 1 (unannotated annotated marked) source with
  | some line => .error s!"{name}:{line}: the copy differs from the captured source at this line"
  | none => assertsFrom name source 1 0 (annotated.zip marked)

/-! ### Places in the code -/

/-- The words of the instructions that the statement behind the assertion compiles to, there or
inlined. -/
def SourceAssert.words (a : SourceAssert) (k : Kernel) (info : LineInfo) : Result (List Nat) :=
  let found := k.wordsFrom info fun (file, line) =>
    decide (a.before ≤ line ∧ line ≤ a.beforeLast) && file == a.file
  if found.isEmpty then
    .error s!"{a.file}:{a.line}: no instruction of {k.name} comes from lines {a.before} to {a.beforeLast}"
  else .ok found

end AMDGPU.Frontend
