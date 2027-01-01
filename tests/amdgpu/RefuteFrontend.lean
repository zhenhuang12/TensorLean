import AMDGPU.Frontend.AssertedSourceSpec
import AMDGPU.Frontend.EnvSpec
import AMDGPU.Frontend.InstrSpec
import AMDGPU.Frontend.KernelSpec
import AMDGPU.Frontend.LexFormsSpec
import AMDGPU.Frontend.LexSpec
import AMDGPU.Frontend.LineProgramSpec
import AMDGPU.Frontend.LoadSpec
import AMDGPU.Frontend.ModeSpec
import AMDGPU.Lowering.Contract.BindingSpec

/-!
Given files and values with which `refute_frontend.py` proves that a statement about the front end is false
once a step of the reader is changed. Nothing here holds only for the unchanged reader.
-/

open AMDGPU AMDGPU.Frontend AMDGPU.Frontend.Bytes

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-! ### Files -/

def F : File := Captures.bwdPreprocess950

def bothModes : TargetId := ⟨.gfx950, none, none⟩

theorem header {file : File} {id : TargetId} (accepted : file.target = .ok id)
    (wrong : ¬((∀ entry ∈ headerFields, file.field entry.1 entry.2.1 = entry.2.2) ∧
      (file.field 8 1 = 3 ∨ file.field 8 1 = 4))) : ¬HeaderExpected :=
  fun holds => wrong ⟨((holds file id).1 accepted).2.1, ((holds file id).1 accepted).2.2.1⟩

theorem flags {file : File} {id : TargetId} (accepted : file.target = .ok id)
    (wrong : ¬TargetIs file id) : ¬HeaderExpected :=
  fun holds => wrong ((holds file id).1 accepted).2.2.2

theorem debugName {name rest : String} (same : name = ".debug_" ++ rest) :
    ".debug_".toList.isPrefixOf name.toList = true := by
  rw [same, String.toList_append]
  exact List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)

/-- A section with this name, type, flags and address. -/
def sectionOf (name : String) (kind flags address : Nat) : Section :=
  ⟨name, kind, flags, address, 0, 0, 0, 0, 0, 0⟩

/-- Close a goal from a section of a form that is not listed. -/
macro "wrong_form " form:ident : tactic => `(tactic|
  (rcases $form:ident with listed | ⟨⟨rest, same⟩, kind, flags⟩
   · revert listed; decide +kernel
   · first
     | (revert kind; decide +kernel)
     | (revert flags; decide +kernel)
     | exact absurd (debugName same) (by decide +kernel)))

def value {α : Type} (result : Result (List α)) : List α :=
  match result with | .ok list => list | .error _ => []

theorem ascii {file : File} : ∀ {name : List Char} {offset : Nat}, NameAt file offset name →
    name.all (·.toNat < 128) = true
  | [], _, _ => rfl
  | char :: rest, _, here => by
    rw [List.all_cons, ascii here.2.2, Bool.and_true]
    exact decide_eq_true here.2.1.2

/-- Sections of which one has a name or a place that the statement excludes. -/
theorem sections {file : File} (accepted : file.sections = .ok (value file.sections))
    (wrong : (value file.sections).all (fun s => s.name.toList.all (·.toNat < 128) &&
      (s.kind == 8 || decide (s.offset + s.size ≤ file.size)) &&
      (s.flags / 2 % 2 == 1 || s.address == 0)) = false) : ¬SectionFormsExpected := by
  intro holds
  obtain ⟨_, _, each⟩ := holds _ _ accepted
  refine absurd (List.all_eq_true.2 fun s member => ?_) (Bool.eq_false_iff.1 wrong)
  obtain ⟨index, here⟩ := List.getElem?_of_mem member
  obtain ⟨name, _, _, place, ends⟩ := each index s here
  simpa [and_assoc] using ⟨by simpa using ascii name, ends, place⟩

/-- Segments of which one has another form or lies elsewhere, or that overlap. -/
theorem segments {file : File} (accepted : file.segments = .ok (value file.segments))
    (wrong : ((value file.segments).all (fun s => segmentPairs.contains (s.kind, s.flags) &&
      decide (s.offset + s.size ≤ file.size) && decide (s.size ≤ s.memory)) &&
      decide (((value file.segments).filter (·.kind = 1)).Pairwise fun a b =>
        a.address + a.memory ≤ b.address)) = false) : ¬SegmentFormsExpected := by
  intro holds
  obtain ⟨_, ordered, each⟩ := holds _ _ accepted
  refine absurd ?_ (Bool.eq_false_iff.1 wrong)
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.2 fun s member => ?_, decide_eq_true ordered⟩
  obtain ⟨index, here⟩ := List.getElem?_of_mem member
  obtain ⟨_, form, inside, size⟩ := each index s here
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨List.contains_iff_mem.2 form, inside⟩, size⟩

/-! ### Line numbers -/

/-- A file of these bytes. -/
def bytesOf (bytes : List Nat) : File :=
  ⟨bytes.length, bytes.foldr (fun byte rest => byte + 256 * rest) 0⟩

def lineHeader : File.LineHeader := ⟨4, -5, 14, 13, ["a.py"]⟩

theorem small_number {file : File} {offset number next : Nat} (small : file.field offset 1 < 128)
    (here : UnsignedAt file offset number next) : number = file.field offset 1 ∧ next = offset + 1 := by
  cases here with
  | last => exact ⟨rfl, rfl⟩
  | more large => omega

/-- No line program starts with an extended operation of another code or size. -/
theorem no_extended {file : File} {header : File.LineHeader} {stop offset : Nat} {state : File.LineState}
    {rows : List File.LineRow} (run : LineRun file header stop offset state rows) (inside : offset < stop)
    (base : header.opcodeBase = 13) (zero : file.field offset 1 = 0) (small : file.field (offset + 1) 1 < 128)
    (wrong : ¬(file.field (offset + 1) 1 = 1 ∧ file.field (offset + 2) 1 = 1 ∨
      file.field (offset + 1) 1 = 9 ∧ file.field (offset + 2) 1 = 2 ∨ file.field (offset + 2) 1 = 4)) : False := by
  cases run with
  | endSequence _ _ _ size extended =>
    obtain ⟨count, rfl⟩ := small_number small size
    exact wrong (.inl ⟨count.symm, extended⟩)
  | setAddress _ _ _ size extended =>
    obtain ⟨count, rfl⟩ := small_number small size
    exact wrong (.inr (.inl ⟨count.symm, extended⟩))
  | discriminator _ _ _ size extended =>
    obtain ⟨-, rfl⟩ := small_number small size
    exact wrong (.inr (.inr extended))
  | done => omega
  | flag _ _ code => simp [zero] at code
  | _ => omega

/-- No line program chooses file 0 and then appends a row. -/
theorem no_file {file : File} {header : File.LineHeader} {stop offset : Nat} {state : File.LineState}
    {rows : List File.LineRow} (run : LineRun file header stop offset state rows) (inside : offset + 2 < stop)
    (base : header.opcodeBase = 13) (choose_ : file.field offset 1 = 4) (none_ : file.field (offset + 1) 1 = 0)
    (append : file.field (offset + 2) 1 = 1) : False := by
  cases run with
  | setFile _ _ _ operand later =>
    obtain ⟨rfl, rfl⟩ := small_number (by omega) operand
    have append : file.field (offset + 1 + 1) 1 = 1 := append
    cases later with
    | copy _ _ _ own =>
      obtain ⟨index, _, _, file, _⟩ := own
      simp only [none_] at file
      omega
    | done => omega
    | flag _ _ code => simp [append] at code
    | _ => omega
  | done => omega
  | flag _ _ code => simp [choose_] at code
  | _ => omega

/-- The unit header of `.debug_info`, at byte 4408, and `.debug_line`, at byte 4708. -/
def info : Nat := 4408
def lines : Nat := 4708

theorem unit {file : File} {sections : List Section} {files : List String}
    (accepted : (file.callsOf sections files).isOk = true)
    (wrong : (sections.filter (·.name = ".debug_info")).all (fun s =>
      decide (file.field s.offset 4 + 4 = s.size ∧ file.field (s.offset + 4) 2 = 4 ∧
        file.field (s.offset + 6) 4 = 0 ∧ file.field (s.offset + 10) 1 = 8)) = false) : ¬UnitExpected := by
  intro holds
  cases made : file.callsOf sections files with
  | error => rw [made] at accepted; cases accepted
  | ok calls =>
    obtain ⟨s, only, facts⟩ := holds _ _ _ _ made
    rw [only] at wrong
    simp [facts] at wrong

def lineSection (file : File) : Section :=
  ((value file.sections).find? (·.name == ".debug_line")).getD (sectionOf "" 0 0 0)

theorem table {file : File} {s : Section} (accepted : (file.lineTable s).isOk = true)
    (wrong : ¬(file.field s.offset 4 + 4 = s.size ∧ file.field (s.offset + 4) 2 = 4 ∧
      file.field (s.offset + 11) 1 = 1 ∧ 0 < file.field (s.offset + 14) 1 ∧ file.field (s.offset + 15) 1 = 13 ∧
      ∀ index < 12, file.field (s.offset + 16 + index) 1 = standardOperands.getD index 0)) :
    ¬LineTableExpected := by
  intro holds
  cases made : file.lineTable s with
  | error => rw [made] at accepted; cases accepted
  | ok found =>
    obtain ⟨length, version, operations, range, base, standard, _⟩ := holds _ _ found.1 found.2 made
    refine wrong ⟨length, version, operations, range, base, fun index small => ?_⟩
    have here : standardOperands[index]? = some (standardOperands.getD index 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [standardOperands] using small)]
      rfl
    exact standard _ _ here

theorem form {file : File} {offset kind number next : Nat}
    (accepted : file.formValue offset kind = .ok (number, next))
    (wrong : kind ∉ [0x01, 0x05, 0x06, 0x07, 0x0b, 0x0c, 0x0e, 0x13, 0x17, 0x0f, 0x19, 0x08, 0x18]) :
    ¬AttributeFormsExpected := by
  intro holds
  rcases holds _ _ _ _ _ accepted with ⟨_, fixed, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · simp only [fixedForms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at fixed
    refine wrong ?_
    rcases fixed with h | h | h | h | h | h | h | h | h <;> (rw [h.1]; decide)
  all_goals exact wrong (by decide)

/-! ### Names and code -/

/-- A kernel with this code, whose only entry point is its first word. -/
def kernelOf (words : List Nat) : Kernel :=
  { name := "f", id := bothModes
    descriptor :=
      { groupBytes := 0, privateBytes := 0, kernargBytes := 0, entryOffset := 0
        registers := { sgprs := 104, vgprs := 8, accumOffset := 4 }, mode := .standard
        usesScratch := false, userSgprs := 0, groupIdX := false, groupIdY := false, groupIdZ := false
        workItemDims := 0, dispatchPtr := false, queuePtr := false, kernargPtr := false, dispatchId := false
        privateSizeSgpr := false, dynamicStack := false, preloadWords := 0, preloadOffset := 0 }
    descriptorWords := []
    metadata :=
      { name := "f", symbol := "f.kd", params := [], kernargBytes := 0, kernargAlign := 4, groupBytes := 0
        privateBytes := 0, waveSize := 64, sgprs := 0, vgprs := 0, agprs := none, maxWorkgroup := 1
        workgroup := none, dynamicStack := false, uniform := true }
    address := 0, offset := 0, words }

def withParams (names : List (Option String)) : Kernel :=
  { kernelOf [] with metadata := { (kernelOf []).metadata with
      params := names.map fun name => ⟨name, 0, 8, "by_value", none⟩ } }

/-- `s_cbranch_scc0` to four words in front of the code, and `s_endpgm`. -/
def branchesAhead : List Nat := [0xbf84fffb, 0xbf810000]

theorem ahead {table : Table} {instr : Instr} {size : Nat}
    (accepted : (kernelOf branchesAhead).checkedCode = .ok table)
    (first : Decode.program table 0 = some (instr, size))
    (wrong : (match instr with
      | .branch offset | .cbranch _ offset => decide (0 ≤ (size : ℤ) + offset)
      | _ => true) = false) : ¬TargetsExpected := by
  intro holds
  obtain ⟨found, own, here, plain, conditional⟩ := holds _ _ accepted 0 (by decide) _ 0 (.here 0)
  rw [first] at here
  cases here
  cases instr
  case branch => exact absurd (plain _ rfl) (by simpa using wrong)
  case cbranch => exact absurd (conditional _ _ rfl) (by simpa using wrong)
  all_goals cases wrong

/-- `v_add_f32 v2, v0, v1` and `s_endpgm` in a kernel whose descriptor flushes denormals. -/
def flushingKernel : Kernel :=
  let k := kernelOf [addition, ends]
  { k with descriptor := { k.descriptor with mode := 0x3c0 } }

/-- `v_mov_b32 v255, v0` in word 10, which only fills the space in front of the second entry point. -/
def unallocated : File := F.patch (0x800 + 4 * 10) 4 0x7ffe0300

def textSection : Section := ⟨".text", 1, 6, 0x1000, 0, 0x100, 0, 0, 0, 0⟩

/-- A function `name` in section `index`. -/
def functionOf (name : String) (index binding address size : Nat) : Symbol :=
  ⟨name, 2, binding, 3, index, address, size, 24⟩

/-! ### Named registers -/

/-- What an effect writes, in the first lane. -/
def written : Effect → List Word
  | .regs writes _ => writes.map fun write => match write with
    | .s _ value => value
    | .v _ _ value => value[(0 : Fin 64)]
    | .scc value => if value then 1 else 0
  | _ => []

/-- All registers hold 1 as a binary32 number, except for one scalar or vector register. -/
def registers (scalar : SReg × Word) (vector : VReg × Word) : Regs :=
  { sgpr := fun r => if r = scalar.1 then scalar.2 else 0x3f800000
    vgpr := fun r => Vector.ofFn fun _ => if r = vector.1 then vector.2 else 0x3f800000
    scc := false }

def filled : Regs := registers (0, 0x3f800000) (0, 0x3f800000)

theorem scalar_read {instr : Instr} {r : SReg} (value : Word) (unnamed : r ∉ instr.sregs)
    (wrong : written (instr.effect filled 0) ≠
      written (instr.effect (registers (r, value) (0, 0x3f800000)) 0)) : ¬NamedReadsExpected := by
  intro holds
  refine wrong (congrArg written (holds instr _ _ 0 (fun i named => ?_) (fun _ _ => rfl) rfl))
  have other : i ≠ r := fun same => unnamed (same ▸ named)
  simp [filled, registers, other]

theorem vector_read {instr : Instr} {r : VReg} (value : Word) (unnamed : r ∉ instr.vregs)
    (wrong : written (instr.effect filled 0) ≠
      written (instr.effect (registers (0, 0x3f800000) (r, value)) 0)) : ¬NamedReadsExpected := by
  intro holds
  refine wrong (congrArg written (holds instr _ _ 0 (fun _ _ => rfl) (fun i named => ?_) rfl))
  have other : i ≠ r := fun same => unnamed (same ▸ named)
  simp [filled, registers, other]

theorem scalar_write {instr : Instr} {writes : List RegWrite} {pc : Nat} {dst : SReg} {value : Word}
    (acts : instr.effect filled 0 = .regs writes pc) (member : .s dst value ∈ writes)
    (unnamed : dst ∉ instr.sregs) : ¬NamedWritesExpected :=
  fun holds => unnamed ((holds _ _ _ _ _ acts).1 _ _ member)

theorem vector_write {instr : Instr} {writes : List RegWrite} {pc : Nat} {dst : VReg} {mask value}
    (acts : instr.effect filled 0 = .regs writes pc) (member : .v dst mask value ∈ writes)
    (unnamed : dst ∉ instr.vregs) : ¬NamedWritesExpected :=
  fun holds => unnamed ((holds _ _ _ _ _ acts).2 _ _ _ member)

theorem loaded {instr : Instr} {queue : Queue} {op : Pending} {dst : SReg}
    (acts : instr.effect filled 0 = .memory queue op) (member : dst ∈ op.sregs)
    (unnamed : dst ∉ instr.sregs) : ¬NamedMemoryExpected :=
  fun holds => unnamed ((holds _ _ _ _ _ acts).2 _ member)

/-! ### Kernel names -/

open AMDGPU.Lowering.Contract in
/-- The grammar reads `2EE1` as the value 1 of the type `EE`, and `bar` behind the arguments. -/
theorem enumeration : KernelNamed "_ZN2ns3fooIL2EE1EE3barEv" "ns::foo::bar" := by
  have name (digit : Char) (text : String) (isDigit : digit.isDigit = true)
      (size : decimal [digit] = text.length) (own : IsName text.toList) :
      SourceName (digit :: text.toList) text :=
    ⟨[digit], rfl, ⟨by simp, by simpa using isDigit⟩, size, own⟩
  have literal : Inside .list ('L' :: (['2', 'E', 'E'] ++ ['1', 'E'] ++ ['E'])) :=
    .literal (.type (.name (name '2' "EE" rfl rfl ⟨'E', ['E'], rfl, rfl⟩))
      (.character (.inl rfl) (.inl rfl) (.closeLiteral (.inr rfl)))) .close
  have parts : NestedParts none _ ([] ++ ["ns"] ++ ["foo"] ++ ["bar"]) [] :=
    .name (.list (.name (.name .nil (name '2' "ns" rfl rfl ⟨'n', ['s'], rfl, rfl⟩))
      (name '3' "foo" rfl rfl ⟨'f', ['o', 'o'], rfl, rfl⟩)) (by simp) literal)
      (name '3' "bar" rfl rfl ⟨'b', ['a', 'r'], rfl, rfl⟩)
  have whole : MangledNames "_ZN2ns3fooIL2EE1EE3barEv".toList "ns::foo::bar" :=
    .function (after := ['v']) (.nested parts (by simp)) (by unfold Qualified; decide) (by decide)
      fun rest same => by cases same
  unfold KernelNamed
  rw [ite_eq_left (by decide)]
  exact whole

/-! ### Annotated copies -/

/-- A line whose first character other than white space is not `#` is no comment line. -/
theorem codeLine {line : Line}
    (first : (line.dropWhile Char.isWhitespace).head? ≠ some '#') : ¬CommentLine line := by
  rintro ⟨blanks, rest, rfl, blank⟩
  refine first ?_
  rw [List.dropWhile_append_of_pos blank]
  rfl

def plainCopy : List Line := ["x = 1".toList, "y = 2".toList]

/-- Close `a = b` with `rfl`, which only the kernel checks. `decide +kernel` evaluates a false claim again outside the kernel
to explain it, which does not end in useful time for the reader of annotated copies. -/
elab "kernel_rfl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun goal => do
  let some (_, left, _) := (← Lean.Meta.whnfR (← goal.getType)).eq?
    | throwError "kernel_rfl: not an equation"
  goal.assign (← Lean.Meta.mkEqRefl left)
  return []

/-- The reader refuses the lines that end in blanks. -/
theorem blanksRefused (refused : (readSourceAsserts "a.py" (["a = 1  ", "b = 2 \t", "c = 3 "].map (·.toList)) blankExample).isOk = false) :
    ¬ExampleExpected := fun holds => by rw [holds.2] at refused; cases refused
