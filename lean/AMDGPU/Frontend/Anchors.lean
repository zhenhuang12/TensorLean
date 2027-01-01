import AMDGPU.Frontend.SourceAsserts

/-!
Registers that hold the variables of the source, the counterpart of `Frontend/Anchors.lean`. A captured
Triton code object does not record them. The unmodified compiler writes them, for the unmodified source,
when `LLVM_EXTRACT_DI_LOCAL_VARIABLES=1` is set, as DWARF 4 locations in a second code object. `anchors`
reads them there and accepts them only if that file has the captured kernel's code and descriptor.

An anchor says where the compiler keeps a variable. Nothing here proves it, so a certificate states
the relation between register and variable itself and proves it from the code.
-/

namespace AMDGPU.Frontend

/-- A 32-bit register, one value for each lane in the last two. -/
inductive Register where
  | sgpr (index : Nat)
  | vgpr (index : Nat)
  | agpr (index : Nat)
  deriving DecidableEq, Repr

/-- What a variable's value is, or one 32-bit part of it. -/
inductive Held where
  | place (register : Register)
  | num (value : Int)
  | op (name : String) (lhs rhs : Held)
  /-- the compiler dropped this part -/
  | absent
  deriving DecidableEq, Repr

def Held.places : Held → List Register
  | .place register => [register]
  | .op _ lhs rhs => lhs.places ++ rhs.places
  | .num _ | .absent => []

/-- From word `start` up to word `stop` of the kernel, the variable is in `parts`. A lane of a tensor
has one part for each of its elements. -/
structure HeldRange where
  start : Nat
  stop : Nat
  parts : List Held
  deriving DecidableEq, Repr

structure Anchor where
  name : String
  ranges : List HeldRange
  deriving DecidableEq, Repr

structure Anchors where
  /-- the names of the kernel's arguments, in the order of its signature -/
  arguments : List String
  /-- the variables with a register or a value, an inlined or split one several times -/
  held : List Anchor
  deriving DecidableEq, Repr

namespace File

/-- LLVM AMDGPU usage, "AMDGPU DWARF Register Mapping", for wave64. -/
def dwarfPlace (offset number : Nat) : Result Register :=
  if 32 ≤ number ∧ number < 96 then computed (number - 32) (.ok ∘ .sgpr)
  else if 1088 ≤ number ∧ number < 1130 then computed (number - 1024) (.ok ∘ .sgpr)
  else if 2560 ≤ number ∧ number < 2816 then computed (number - 2560) (.ok ∘ .vgpr)
  else if 3072 ≤ number ∧ number < 3328 then computed (number - 3072) (.ok ∘ .agpr)
  else .error s!"byte {offset}: DWARF register {number}"

/-- Evaluate a location expression up to `stop` (DWARF 4, sections 2.5 and 2.6). `stack` has its top
first and `parts` the pieces before, the last one first. -/
def heldParts (file : File) (stop : Nat) :
    (fuel offset : Nat) → (stack parts : List Held) → Result (List Held)
  | 0, offset, _, _ => .error s!"byte {offset}: location without an end"
  | fuel + 1, offset, stack, parts =>
    if offset = stop then
      match stack, parts with
      | [value], [] => .ok [value]
      | [], parts => .ok parts.reverse
      | _, _ => .error s!"byte {offset}: location ends with {stack.length} values"
    else do
      require (offset < stop) s!"byte {offset}: location past its end"
      let code ← file.read offset 1
      let next := offset + 1
      let push (value : Held) (next : Nat) := file.heldParts stop fuel next (value :: stack) parts
      let binary (name : String) := match stack with
        | rhs :: lhs :: rest => file.heldParts stop fuel next (.op name lhs rhs :: rest) parts
        | _ => .error s!"byte {offset}: location operation {code} without its operands"
      match code with
      | 0x10 =>
        let (value, next) ← file.unsigned next
        push (.num value) next
      | 0x11 =>
        let (value, next) ← file.signed next
        push (.num value) next
      | 0x21 => binary "|"
      | 0x22 => binary "+"
      | 0x2d => binary "<"
      | 0x90 =>
        let (number, next) ← file.unsigned next
        push (.place (← dwarfPlace offset number)) next
      | 0x92 =>
        let (number, next) ← file.unsigned next
        let (added, next) ← file.signed next
        let register := Held.place (← dwarfPlace offset number)
        push (if added = 0 then register else .op "+" register (.num added)) next
      | 0x93 =>
        let (size, next) ← file.unsigned next
        require (size == 4) s!"byte {offset}: part of {size} bytes"
        match stack with
        | [] => file.heldParts stop fuel next [] (.absent :: parts)
        | [value] => file.heldParts stop fuel next [] (value :: parts)
        | _ => .error s!"byte {offset}: part of {stack.length} values"
      | 0x9f => file.heldParts stop fuel next stack parts
      | _ =>
        if 0x30 ≤ code ∧ code < 0x50 then push (.num (code - 0x30 : Nat)) next
        else .error s!"byte {offset}: location operation {code}"

/-- A location list of `.debug_loc`, with addresses relative to `base`. Empty ranges are left out. -/
def heldRanges (file : File) (base : Nat) : (fuel offset : Nat) → Result (List HeldRange)
  | 0, offset => .error s!"byte {offset}: location list without an end"
  | fuel + 1, offset => do
    let start ← file.read offset 8
    let stop ← file.read (offset + 8) 8
    if start = 0 ∧ stop = 0 then return []
    require (start ≤ stop) s!"byte {offset}: location range out of order"
    let size ← file.read (offset + 16) 2
    let parts ← file.heldParts (offset + 18 + size) (size + 1) (offset + 18) [] []
    let later ← file.heldRanges base fuel (offset + 18 + size)
    if start = stop then return later
    computed (base + start) fun first => computed (base + stop) fun last =>
      return ⟨first, last, parts⟩ :: later

/-- A debugging entry: its offset, its tag, and its attributes with their forms. -/
structure DebugEntry where
  offset : Nat
  tag : Nat
  values : List (Nat × Nat × Nat)

def debugEntries (file : File) (kinds : List Abbreviation) (stop : Nat) :
    (fuel offset : Nat) → Result (List DebugEntry)
  | 0, offset => .error s!"byte {offset}: debugging entries without an end"
  | fuel + 1, offset =>
    if offset = stop then .ok [] else do
      let (code, next) ← file.unsigned offset
      if code = 0 then return ← file.debugEntries kinds stop fuel next
      let some kind := kinds.find? (·.code == code)
        | .error s!"byte {offset}: unknown debugging entry {code}"
      let (values, next) ← file.attributes kind.fields next
      return ⟨offset, kind.tag, values⟩ :: (← file.debugEntries kinds stop fuel next)

/-- The name of an entry, there or at the entry it is an instance of. `unit` and `strings` are the
offsets of the unit and of `.debug_str`. -/
def entryName (file : File) (unit strings : Nat) (entries : List DebugEntry) (entry : DebugEntry) :
    Result String := do
  let named ← match entry.values.lookup 0x31 with
    | none => pure entry
    | some (_, origin) => match entries.find? (·.offset == unit + origin) with
      | some found => pure found
      | none => .error s!"byte {entry.offset}: no debugging entry at byte {unit + origin}"
  match named.values.lookup 0x03 with
  | some (0x0e, name) => return (← file.cstring (strings + name)).1
  | _ => .error s!"byte {named.offset}: debugging entry without a name"

/-- The argument names and the variables that `.debug_info` and `.debug_loc` list, by address. -/
def heldVariables (file : File) : Result Anchors := do
  let sections ← file.sections
  let info ← section_ sections ".debug_info"
  let strings := (← section_ sections ".debug_str").offset
  let locations := (← section_ sections ".debug_loc").offset
  let start := info.offset
  let stop := start + 4 + (← file.read start 4)
  require (stop == start + info.size) s!"byte {start}: more than one compilation unit"
  file.expect (start + 4) 2 4 "DWARF version"
  file.expect (start + 6) 4 0 "abbreviation offset"
  file.expect (start + 10) 1 8 "address size"
  let kinds ← file.abbreviations 256 (← section_ sections ".debug_abbrev").offset
  let entries ← file.debugEntries kinds stop info.size (start + 11)
  let some (_, base) := (entries.head?.bind (·.values.lookup 0x11))
    | .error s!"byte {start + 11}: unit without its first address"
  -- the arguments of the kernel's own entry, not of its instances
  let own := entries.filter fun entry => entry.tag == 0x05 && (entry.values.lookup 0x31).isNone
  let located := entries.filter fun entry =>
    (entry.tag == 0x05 || entry.tag == 0x34) && (entry.values.lookup 0x02).isSome
  return {
    arguments := ← own.mapM (file.entryName start strings entries)
    held := ← located.mapM fun entry => do
      let some (0x17, list) := entry.values.lookup 0x02
        | .error s!"byte {entry.offset}: location that is not a list"
      return ⟨← file.entryName start strings entries entry,
        ← file.heldRanges base file.size (locations + list)⟩ }

end File

/-- The first word that differs, from `word` on. -/
def firstDifference : (word : Nat) → (found expected : List Nat) → Option Nat
  | _, [], [] => none
  | word, first :: found, other :: expected =>
    if first = other then firstDifference (word + 1) found expected else some word
  | word, _, _ => some word

def Kernel.hasPlace (k : Kernel) : Register → Bool
  | .sgpr index => hasScalar k.descriptor.registers index
  | .vgpr index => k.descriptor.registers.hasVgpr index
  | .agpr index => k.descriptor.registers.hasAgpr index

/-- A range of addresses as a range of the kernel's words, its registers being allocated. -/
def Kernel.heldRange (k : Kernel) (name : String) (range : HeldRange) : Result HeldRange := do
  require (k.address ≤ range.start && range.start < range.stop &&
      range.stop ≤ k.address + 4 * k.words.length && (range.start - k.address) % 4 == 0 &&
      (range.stop - k.address) % 4 == 0)
    s!"{name}: addresses {range.start} to {range.stop} are not instructions of {k.name}"
  range.parts.forM fun part => require (part.places.all k.hasPlace)
    s!"{name}: a register at address {range.start} is not allocated"
  File.computed ((range.start - k.address) / 4) fun first =>
    File.computed ((range.stop - k.address) / 4) fun last => return ⟨first, last, range.parts⟩

/-- The variables of a captured kernel, read from `debug`, the same compilation with locations. -/
def Kernel.anchors (k : Kernel) (debug : File) : Result Anchors := do
  let other ← debug.onlyKernel
  require (other.name == k.name) s!"the locations are for {other.name}, the capture is {k.name}"
  require (other.id == k.id) s!"the locations are for {other.id.name}, the capture is for {k.id.name}"
  match firstDifference 0 other.words k.words with
  | some word => .error s!"word {word}: the code with locations differs from the captured code"
  | none =>
    require (other.descriptorWords == k.descriptorWords && other.address == k.address)
      "the descriptor or the address differs from the captured one"
    let found ← debug.heldVariables
    require (found.arguments.length ≤ k.params.length)
      s!"{found.arguments.length} argument names, the kernel has {k.params.length} arguments"
    return { found with held := ← found.held.mapM fun anchor => do
      return { anchor with ranges := ← anchor.ranges.mapM (k.heldRange anchor.name) } }

/-- Words `start` up to `stop` of a captured kernel are the words from `other` on of a compilation with locations. -/
structure Aligned where
  start : Nat
  stop : Nat
  other : Nat
  deriving DecidableEq, Repr

/-- The part of a range that lies in an aligned part of the code with locations, as words of the captured kernel. -/
def Aligned.moved? (part : Aligned) (range : HeldRange) : Option HeldRange :=
  let start := max range.start part.other
  let stop := min range.stop (part.other + (part.stop - part.start))
  if start < stop then
    some ⟨part.start + (start - part.other), part.start + (stop - part.other), range.parts⟩
  else none

/-- Whether the parts are inside both programs, in the same order. -/
def alignedFrom (size otherSize : Nat) : (word other : Nat) → List Aligned → Bool
  | _, _, [] => true
  | word, other, part :: parts =>
    decide (word ≤ part.start ∧ part.start < part.stop ∧ part.stop ≤ size ∧ other ≤ part.other ∧
      part.other + (part.stop - part.start) ≤ otherSize) &&
    alignedFrom size otherSize part.stop (part.other + (part.stop - part.start)) parts

/-- The first word of the captured kernel in the parts that differs from its counterpart. -/
def alignedDifference (words other : List Nat) (parts : List Aligned) : Option Nat :=
  parts.findSome? fun part =>
    let size := part.stop - part.start
    firstDifference part.start ((words.drop part.start).take size) ((other.drop part.other).take size)

/-- The variables of a captured kernel where the compilation with locations has the same code, for a compiler that
makes a few other instructions when it writes locations. The certificate names the parts. Elsewhere no variable has
a place. -/
def Kernel.alignedAnchors (k : Kernel) (debug : File) (parts : List Aligned) : Result Anchors := do
  let other ← debug.onlyKernel
  require (other.name == k.name) s!"the locations are for {other.name}, the capture is {k.name}"
  require (other.id == k.id) s!"the locations are for {other.id.name}, the capture is for {k.id.name}"
  require (other.descriptorWords == k.descriptorWords && other.descriptor == k.descriptor) "the descriptor differs from the captured one"
  require (alignedFrom k.words.length other.words.length 0 0 parts) "the aligned parts are not parts of both programs"
  match alignedDifference k.words other.words parts with
  | some word => .error s!"word {word}: the code with locations differs from the captured code"
  | none =>
    let found ← other.anchors debug
    require (found.arguments.length ≤ k.params.length)
      s!"{found.arguments.length} argument names, the kernel has {k.params.length} arguments"
    return { found with held := found.held.map fun anchor =>
      { anchor with ranges := parts.flatMap fun part => anchor.ranges.filterMap part.moved? } }

namespace Anchors

/-- Where the variables of this name are when the instruction at word `pc` starts. -/
def heldAt (anchors : Anchors) (name : String) (pc : Nat) : List (List Held) :=
  (anchors.held.filter (·.name == name)).flatMap fun anchor =>
    (anchor.ranges.filter fun range => decide (range.start ≤ pc ∧ pc < range.stop)).map (·.parts)

/-- The position in the signature of the argument of this name. -/
def argument? (anchors : Anchors) (name : String) : Option Nat := anchors.arguments.idxOf? name

end Anchors

mutual
  /-- The variables of an expression, from left to right. -/
  def SrcExpr.names : SrcExpr → List String
    | .var name => [name]
    | .num _ | .bool _ | .none => []
    | .ghost _ args => SrcExpr.namesOfAll args
    | .unary _ arg => arg.names
    | .binary _ lhs rhs => lhs.names ++ rhs.names
    | .cond test ifTrue ifFalse => test.names ++ ifTrue.names ++ ifFalse.names
    | .index array position => array.names ++ position.names

  def SrcExpr.namesOfAll : List SrcExpr → List String
    | [] => []
    | first :: rest => first.names ++ SrcExpr.namesOfAll rest
end

/-- An assertion's variable at one of the words the assertion stands before. -/
structure PlacedVariable where
  name : String
  word : Nat
  held : List (List Held)
  deriving DecidableEq, Repr

/-- Each variable of the claim at each word of the assertion's statement at which it has a place. A
variable that is no argument and has no place there is an error. -/
def SourceAssert.places (a : SourceAssert) (k : Kernel) (info : LineInfo) (anchors : Anchors) :
    Result (List PlacedVariable) := do
  let words ← a.words k info
  let found ← a.claim.names.eraseDups.mapM fun name => do
    let here := (words.map fun word => ⟨name, word, anchors.heldAt name word⟩).filter
      fun (p : PlacedVariable) => !p.held.isEmpty
    require (!here.isEmpty || (anchors.argument? name).isSome)
      s!"{a.file}:{a.line}: {name} has no register at lines {a.before} to {a.beforeLast}"
    return here
  return found.flatten

end AMDGPU.Frontend
