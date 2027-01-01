import AMDGPU.Frontend.Program
import AMDGPU.Frontend.TranslateCapturedSpec

/-!
Loading a file in stages. The kernel keeps everything that one check computes, and the largest capture takes
12 GB in a single one. `load_of_stages` makes the same statement from checks of the container, the decoder, the
registers, the branches and the structure, each on the literal result of the one before. The other lemmas give
what a loaded file says of its parts, so that no proof about a capture has to read or decode it again.
-/

namespace AMDGPU.Frontend

/-- Split a conjunction and let the kernel evaluate every part on its own, one after the other. -/
macro "decide_parts" : tactic => `(tactic| (repeat' apply And.intro) <;> decide +kernel)

/-- The same for statements about every element of literal lists. The arguments are the definitions to unfold. -/
macro "decide_each" "[" lists:Lean.Parser.Tactic.simpLemma,+ "]" : tactic => `(tactic|
  (simp only [$lists,*, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] ; decide_parts))

/-! ### The container -/

/-- The container of a file, from one check for the sections, the segments, their agreement and the symbols. -/
theorem container_of_stages {file : File} {c : Container}
    (sections : file.sections.isValue c.sections = true) (segments : file.segments.isValue c.segments = true)
    (agree : Result.isValue (do
      c.sections.forM (File.checkPlace c.segments)
      File.requireApart 0 (c.sections.filter (·.isLoaded))
      File.checkSegment c.segments 2 (← File.section_ c.sections ".dynamic")
      File.checkSegment c.segments 4 (← File.section_ c.sections ".note")
      file.checkDynamic c.sections) () = true)
    (symbols : (file.symbols c.sections).isValue c.symbols = true) : file.container = .ok c := by
  obtain ⟨_, placed, agree⟩ := Result.bind_ok (Result.eq_of_isValue agree)
  obtain ⟨_, apart, agree⟩ := Result.bind_ok agree
  obtain ⟨dynamic, foundDynamic, agree⟩ := Result.bind_ok agree
  obtain ⟨_, dynamicSegment, agree⟩ := Result.bind_ok agree
  obtain ⟨note, foundNote, agree⟩ := Result.bind_ok agree
  obtain ⟨_, noteSegment, table⟩ := Result.bind_ok agree
  unfold File.container
  simp only [Result.eq_of_isValue sections, Result.eq_of_isValue segments, placed, apart, foundDynamic,
    dynamicSegment, foundNote, noteSegment, table, Result.eq_of_isValue symbols, bind, Except.bind, pure,
    Except.pure]

theorem kernel_of_container {file : File} {id : TargetId} {c : Container} (target : file.target = .ok id)
    (container : file.container = .ok c) (name : String) :
    file.kernel name = file.kernelIn id c (file.metadata c.sections id) name := by
  unfold File.kernel
  rw [target, container]
  rfl

/-! ### The decoder in the standard mode -/

def setsMode : Option (Instr × Nat) → Bool
  | some (.setMode .., _) | some (.indexOn _, _) => true
  | _ => false

theorem inMode_standard (vgprs : Nat) (instr : Instr) (kept : ∀ offset width value flush,
    instr ≠ .setMode offset width value flush) : Decode.inMode vgprs .standard instr = .ok instr := by
  cases instr
  case setMode => exact absurd rfl (kept _ _ _ _)
  all_goals rfl

theorem modes_kept {mode : Decode.Mode} : ∀ {entries : Table}, entries.all (!setsMode ·) = true →
    Decode.modes mode entries = List.replicate entries.length mode
  | [], _ => rfl
  | entry :: entries, kept => by
    rw [List.all_cons, Bool.and_eq_true] at kept
    have later := modes_kept (mode := mode) kept.2
    have shape : Decode.modes mode (entry :: entries) = mode :: Decode.modes mode entries := by
      rcases entry with _ | ⟨instr, size⟩
      · rfl
      · cases instr <;> first | rfl | exact absurd kept.1 (by simp [setsMode])
    rw [shape, later]
    rfl

theorem mapM_same {α β : Type} {step : α → Result β} : ∀ {list : List α} {found : List β},
    List.Forall₂ (fun a b => step a = .ok b) list found → list.mapM step = .ok found
  | _, _, .nil => rfl
  | _, _, .cons here rest => by rw [List.mapM_cons, here, mapM_same rest]; rfl

/-- Without a change of the mode, code that starts in the standard mode is what the encodings say. -/
theorem codeInMode_standard {target : Target} {words : List Nat} {entries : Table}
    (decoded : Decode.code target words = .ok ⟨entries⟩) (kept : entries.all (!setsMode ·) = true) :
    Decode.codeInMode target .standard words = .ok entries := by
  have all (index : Nat) : ((Decode.modes .standard entries).toArray[index]?.all
      (· == Decode.Mode.standard)) = true := by
    rw [modes_kept kept, List.getElem?_toArray, List.getElem?_replicate]
    split <;> simp
  unfold Decode.codeInMode
  rw [decoded]
  change (require _ _ >>= fun _ => _) = _
  rw [all]
  change (((entries.zip _).zipIdx).mapM _) = _
  apply mapM_same
  rw [List.forall₂_iff_get]
  refine ⟨by simp [modes_kept kept], fun index inside there => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_zipIdx, List.getElem_zip, modes_kept kept,
    List.getElem_replicate]
  have own : setsMode entries[index] = false := by
    simpa using List.all_eq_true.1 kept _ (List.getElem_mem there)
  generalize entries[index] = entry at own ⊢
  rcases entry with _ | ⟨instr, size⟩
  · rfl
  have meaning := inMode_standard (Decode.namedVgprs entries) instr (by rintro _ _ _ _ rfl; cases own)
  have all' (index : Nat) := modes_kept kept ▸ all index
  dsimp only
  split
  · rw [all', meaning]; rfl
  · rw [meaning]; rfl

/-! ### Checked code -/

/-- What `Kernel.checkedCode` asks of a decoded table. -/
def Kernel.accept (k : Kernel) (entries : Table) : Result Table := do
  checkRegisters k.descriptor.registers k.descriptor.privateBytes entries.length entries
  let code := withoutPadding entries
  k.entryPoints.forM fun pc =>
    require (isInstruction code pc) s!"word {pc}: entry point inside an instruction"
  checkTargets code code
  return entries

theorem checkedCode_eq {k : Kernel} {table : Table} (code : k.code = .ok table) :
    k.checkedCode = k.accept table := by
  unfold Kernel.checkedCode Kernel.accept; rw [code]; rfl

theorem code_standard {k : Kernel} {table : Table} (mode : k.descriptor.mode = .standard)
    (decoded : Decode.code k.target k.words = .ok ⟨table⟩) (kept : table.all (!setsMode ·) = true) :
    k.code = .ok table := by
  unfold Kernel.code; rw [mode]; exact codeInMode_standard decoded kept

theorem accept_of_stages {k : Kernel} {table : Table}
    (registers : (checkRegisters k.descriptor.registers k.descriptor.privateBytes table.length table).isValue ()
      = true)
    (entries : (k.entryPoints.forM fun pc => require (isInstruction (withoutPadding table) pc)
      s!"word {pc}: entry point inside an instruction").isValue () = true)
    (targets : (checkTargets (withoutPadding table) (withoutPadding table)).isValue () = true) :
    k.accept table = .ok table := by
  unfold Kernel.accept
  rw [Result.eq_of_isValue registers]
  dsimp only [bind, Except.bind]
  rw [Result.eq_of_isValue entries]
  dsimp only
  rw [Result.eq_of_isValue targets]
  rfl

/-- The load of a file whose kernel starts in the standard mode and keeps it, from one check for each stage. -/
theorem load_of_stages {file : File} {program : Loaded}
    (kernel : file.onlyKernel.isValue program.kernel = true)
    (mode : program.kernel.descriptor.mode = .standard)
    (decoded : Result.isValue (Decode.code program.kernel.target program.kernel.words) ⟨program.table⟩ = true)
    (kept : program.table.all (!setsMode ·) = true)
    (registers : (checkRegisters program.kernel.descriptor.registers program.kernel.descriptor.privateBytes
      program.table.length program.table).isValue () = true)
    (entries : (program.kernel.entryPoints.forM fun pc =>
      require (isInstruction (withoutPadding program.table) pc)
        s!"word {pc}: entry point inside an instruction").isValue () = true)
    (targets : (checkTargets (withoutPadding program.table) (withoutPadding program.table)).isValue () = true)
    (structured : (program.kernel.entryPoints.mapM fun entry =>
      return (entry, ← translate program.table entry)).isValue program.structured = true) :
    file.load = .ok program := by
  have code := code_standard mode (Result.eq_of_isValue decoded) kept
  have checked : program.kernel.checkedCode = .ok program.table :=
    (checkedCode_eq code).trans (accept_of_stages registers entries targets)
  unfold File.load
  rw [Result.eq_of_isValue kernel]
  change program.kernel.load = _
  unfold Kernel.load
  rw [checked]
  have structured := Result.eq_of_isValue structured
  simp only [bind, Except.bind] at structured ⊢
  rw [structured]
  rfl

/-! ### The parts of a loaded file -/

theorem mapM_translate {table : Table} : ∀ {entries : List Nat} {structured : List (Nat × Stmt)},
    entries.mapM (fun entry => return (entry, ← translate table entry)) = .ok structured →
      structured.map (·.1) = entries ∧
        ∀ entry ∈ structured, translate table entry.1 = .ok entry.2 := by
  intro entries
  induction entries with
  | nil => intro structured made; cases made; simp
  | cons first rest ih =>
    intro structured made
    rw [List.mapM_cons] at made
    obtain ⟨own, here, made⟩ := Result.bind_ok made
    obtain ⟨statement, found, here⟩ := Result.bind_ok here
    cases here
    obtain ⟨later, tail, made⟩ := Result.bind_ok made
    cases made
    obtain ⟨names, all⟩ := ih tail
    refine ⟨by simp [names], fun entry member => ?_⟩
    rcases List.mem_cons.1 member with rfl | member
    · exact found
    · exact all entry member

theorem kernel_load {kernel : Kernel} {program : Loaded} (made : kernel.load = .ok program) :
    program.kernel = kernel ∧ kernel.checkedCode = .ok program.table ∧
    program.structured.map (·.1) = kernel.entryPoints ∧
    ∀ entry ∈ program.structured, translate program.table entry.1 = .ok entry.2 := by
  unfold Kernel.load at made
  obtain ⟨table, code, made⟩ := Result.bind_ok made
  obtain ⟨structured, statements, made⟩ := Result.bind_ok made
  cases made
  exact ⟨rfl, code, mapM_translate statements⟩

section

variable {file : File} {program : Loaded}

theorem loaded_kernel (loaded : file.load = .ok program) : file.onlyKernel = .ok program.kernel := by
  obtain ⟨kernel, only, made⟩ := Result.bind_ok loaded
  rw [only, (kernel_load made).1]

theorem loaded_checked (loaded : file.load = .ok program) :
    program.kernel.checkedCode = .ok program.table := by
  obtain ⟨kernel, only, made⟩ := Result.bind_ok loaded
  obtain ⟨same, checked, _⟩ := kernel_load made
  rw [same, checked]

theorem loaded_code (loaded : file.load = .ok program) : program.kernel.code = .ok program.table := by
  obtain ⟨table, code, checked⟩ := Result.bind_ok (loaded_checked loaded)
  obtain ⟨_, _, checked⟩ := Result.bind_ok checked
  obtain ⟨_, _, checked⟩ := Result.bind_ok checked
  obtain ⟨_, _, checked⟩ := Result.bind_ok checked
  cases checked
  exact code

theorem mem_of_lookup {entry : Nat} {statement : Stmt} : ∀ {list : List (Nat × Stmt)},
    list.lookup entry = some statement → (entry, statement) ∈ list
  | (first, own) :: rest, found => by
    rw [List.lookup_cons] at found
    split at found
    · rename_i same
      cases found
      rw [beq_iff_eq.1 same]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup found)

theorem loaded_structured (loaded : file.load = .ok program) {entry : Nat} {statement : Stmt}
    (found : program.structured.lookup entry = some statement) :
    file.structured entry = .ok (program.table, statement) := by
  obtain ⟨kernel, _, made⟩ := Result.bind_ok loaded
  have all := (kernel_load made).2.2.2 _ (mem_of_lookup found)
  unfold File.structured
  rw [loaded_kernel loaded]
  change (program.kernel.checkedCode >>= _) = _
  rw [loaded_checked loaded]
  change (translate program.table entry >>= _) = _
  rw [all]
  rfl

theorem loaded_heads (loaded : file.load = .ok program) :
    loopHeads file = .ok (program.structured.map fun entry => (entry.1, entry.2.heads)) := by
  obtain ⟨kernel, _, made⟩ := Result.bind_ok loaded
  obtain ⟨same, _, names, all⟩ := kernel_load made
  unfold loopHeads
  rw [loaded_kernel loaded]
  change (program.kernel.checkedCode >>= _) = _
  rw [loaded_checked loaded]
  change program.kernel.entryPoints.mapM _ = _
  rw [same, ← names]
  apply mapM_same
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro entry member
  rw [all entry member]
  rfl

end

/-! ### One changed branch -/

/-- `kernel` with another offset in the branch at word `index`. -/
def Kernel.redirect (kernel : Kernel) (index offset : Nat) : Kernel :=
  { kernel with words := kernel.words.modify index fun word => word / 2 ^ 16 * 2 ^ 16 + offset }

/-- The code of `Kernel.redirect`. -/
def Loaded.redirect (program : Loaded) (index offset : Nat) : Table :=
  program.table.set index ((Decode.instruction program.kernel.target
    ((program.kernel.redirect index offset).words.getD index 0) []).toOption)

theorem redirect_checked {file : File} {program : Loaded} {index offset : Nat}
    (kernel : file.onlyKernel.isValue (program.kernel.redirect index offset) = true)
    (mode : program.kernel.descriptor.mode = .standard)
    (decoded : Result.isValue (Decode.code program.kernel.target (program.kernel.redirect index offset).words)
      ⟨program.redirect index offset⟩ = true)
    (kept : (program.redirect index offset).all (!setsMode ·) = true) :
    (file.onlyKernel >>= (·.checkedCode)) =
      (program.kernel.redirect index offset).accept (program.redirect index offset) := by
  rw [Result.eq_of_isValue kernel]
  exact checkedCode_eq (code_standard (k := program.kernel.redirect index offset) mode
    (Result.eq_of_isValue decoded) kept)

theorem redirect_structured {file : File} {table : Table} {entry : Nat} {message : String}
    (checked : (file.onlyKernel >>= (·.checkedCode)) = .ok table)
    (rejected : errorOf (translate table entry) = some message) :
    errorOf (file.structured entry) = some message := by
  obtain ⟨kernel, only, checked⟩ := Result.bind_ok checked
  unfold File.structured
  rw [only]
  change errorOf (kernel.checkedCode >>= _) = _
  rw [checked]
  change errorOf (translate table entry >>= _) = _
  cases made : translate table entry with
  | error => rw [made] at rejected; exact rejected
  | ok => rw [made] at rejected; cases rejected

/-- What is said of another branch, from one check for each stage of `File.structured`. -/
theorem wrong_structure {file : File} {program : Loaded} {index offset : Nat} {message : String}
    (kernel : (file.patch (0xd00 + 4 * index) 2 offset).onlyKernel.isValue
      (program.kernel.redirect index offset) = true)
    (mode : program.kernel.descriptor.mode = .standard)
    (decoded : Result.isValue (Decode.code program.kernel.target (program.kernel.redirect index offset).words)
      ⟨program.redirect index offset⟩ = true)
    (kept : (program.redirect index offset).all (!setsMode ·) = true)
    (accepted : (program.kernel.redirect index offset).accept (program.redirect index offset) =
      .ok (program.redirect index offset))
    (rejected : errorOf (translate (program.redirect index offset) 64) = some message) :
    errorOf ((file.patch (0xd00 + 4 * index) 2 offset).structured 64) = some message :=
  redirect_structured ((redirect_checked kernel mode decoded kept).trans accepted) rejected

end AMDGPU.Frontend
