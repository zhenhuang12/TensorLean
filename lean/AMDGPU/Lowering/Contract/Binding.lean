import AMDGPU.Lowering.Contract.BindingSpec
import Lean.Elab.Tactic

namespace AMDGPU.Lowering.Contract

open Lean (Json)
open Spec

theorem width_expected : WidthExpected :=
  ⟨rfl, rfl, rfl, fun target => by cases target <;> exact ⟨rfl, rfl⟩, rfl, rfl, fun _ => rfl,
    fun _ _ => rfl, rfl⟩

theorem dispatch_vars_expected : DispatchVarsExpected :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem bound_names_expected : BoundNamesExpected := by
  intro name var rest
  simp [Binding.ofVars]

theorem element_vars_expected : ElementVarsExpected := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fits_expected : FitsExpected := by
  refine ⟨fun args offset type => ?_, fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  unfold SrcVar.fits
  cases width : type.width? <;> simp [width]

theorem read_type_expected : ReadTypeExpected := by
  intro target depth json type written
  induction written with
  | bool depth => cases depth <;> rfl
  | float depth named =>
    cases target <;>
    simp only [formatNames, sharedNames, List.cons_append, List.nil_append, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at named <;>
    rcases named with h | h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
      cases depth <;> rfl
  | int depth width signed => cases depth <;> cases width <;> rfl
  | @pointer depth json type _ read =>
    have step : readType target (depth + 1) (.mkObj [("pointer", json)]) =
        (readType target depth json).map .pointer := rfl
    rw [step, read]
    rfl

theorem read_format_rejects : ReadFormatRejects := by
  intro target name unknown
  have other : name ∉ ["f16", "bf16", "f32", "f64", "fp16", "fp32", "e4m3fn", "e4m3fnuz",
      "e5m2fnuz", "e4m3", "e5m2"] := by cases target <;> exact unknown
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
  unfold readFormat
  split <;> simp_all [Except.toOption]

theorem read_var_expected : ReadVarExpected := by
  intro target
  refine ⟨fun offset json type written => ?_, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  have step : readVar target (.mkObj [("kernarg", .num offset), ("srcType", json)]) =
      (readType target 8 json).bind fun type => .ok (.kernarg offset type) := rfl
  rw [step, read_type_expected target 8 json type written]
  rfl

theorem read_var_rejects : ReadVarRejects := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem captured_binding_expected : CapturedBindingExpected := by
  intro target
  cases target <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem captured_binding_rejects : CapturedBindingRejects := by
  intro target
  cases target <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tensor_map_named : TensorMapNamed := by
  intro target args name map
  change Except.error (name ++ ": " ++ _) = _
  rw [String.append_assoc]
  rfl

theorem kernel_entry_expected : KernelEntryExpected := fun _ => ⟨rfl, rfl, rfl, rfl⟩

theorem target_format_expected : TargetFormatExpected := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> rfl

theorem readEntry_name {target : Target} {args : List Launch.Arg} {entry : String × Json}
    {bound : String × SrcVar} (read : readEntry target args entry = .ok bound) :
    bound.1 = entry.1 := by
  unfold readEntry at read
  split at read
  · simp at read
  · split at read
    · cases read; rfl
    · simp at read

theorem mapM_names {target : Target} {args : List Launch.Arg} :
    ∀ {entries : List (String × Json)} {bound : List (String × SrcVar)},
      entries.mapM (readEntry target args) = .ok bound → bound.map (·.1) = entries.map (·.1)
  | [], bound, read => by cases read; rfl
  | entry :: rest, bound, read => by
    rw [List.mapM_cons] at read
    cases first : readEntry target args entry with
    | error => rw [first] at read; cases read
    | ok var =>
      cases later : rest.mapM (readEntry target args) with
      | error => rw [first, later] at read; cases read
      | ok vars =>
        rw [first, later] at read
        cases read
        simp [readEntry_name first, mapM_names later]

theorem lookup_isSome {name : String} {vars rest : List (String × SrcVar)}
    (listed : name ∈ vars.map (·.1)) : ((vars ++ rest).lookup name).isSome := by
  induction vars with
  | nil => simp at listed
  | cons var vars ih =>
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · rename_i other
      simp only [List.map_cons, List.mem_cons] at listed
      exact ih (listed.resolve_left (by simpa using other))

theorem names_of_file_expected : NamesOfFileExpected := by
  refine ⟨rfl, rfl, rfl, fun target args json kernel binding read => ?_⟩
  unfold Binding.ofJson at read
  unfold Binding.namesOfFile
  cases found : kernelEntry json kernel with
  | error => rw [found] at read; cases read
  | ok entry =>
    rw [found] at read
    simp only [readVars, bind, Except.bind] at read ⊢
    cases object : entry.getObjVal? "vars" with
    | error => rw [object] at read; cases read
    | ok value =>
      rw [object] at read
      cases value with
      | obj vars =>
        refine ⟨_, rfl, fun name listed => ?_⟩
        cases bound : vars.toList.mapM (readEntry target args) with
        | error => simp only [bound] at read; cases read
        | ok pairs =>
          simp only [bound] at read
          cases read
          rw [← mapM_names bound] at listed
          simp only [Binding.ofVars, List.append_assoc]
          exact lookup_isSome listed
      | _ => cases read

theorem file_readers_expected : FileReadersExpected := by
  intro path bindingPath target args kernel parsed
  exact ⟨rfl, rfl, rfl⟩

/-! ### Names -/

theorem entryKernelName_eq {listed : String} {chars : List Char} {source : String}
    (written : listed = String.ofList chars)
    (demangled : "_Z".toList.isPrefixOf chars = false)
    (kernel : declaredKernel chars = some source.toList) (named : source ≠ "") :
    entryKernelName listed = .ok source := by
  have nonempty : source.toList ≠ [] := by simpa using named
  subst written
  simp only [entryKernelName, srcKernelName, String.toList_ofList, demangled, kernel]
  cases listed : source.toList with
  | nil => exact absurd listed nonempty
  | cons char chars => simp [← listed]

theorem entryKernelName_mangled {symbol : String} {chars : List Char} {source : String}
    (written : symbol = String.ofList chars) (mangled : "_Z".toList.isPrefixOf chars = true)
    (kernel : mangledKernel? chars = some source) : entryKernelName symbol = .ok source := by
  subst written
  simp only [entryKernelName, mangledKernelName?, String.toList_ofList, mangled, kernel, ite_true]

open Lean Elab Tactic Meta in
/-- Close `text = String.ofList ?chars` for a string literal. -/
elab "string_chars" : tactic => do
  let goal ← getMainGoal
  let some (_, text, chars) := (← goal.getType').eq? | throwError "not an equation"
  let .lit (.strVal value) := (← instantiateMVars text) | throwError "not a literal"
  let list := toExpr value.toList
  let some written := chars.app1? ``String.ofList | throwError "not characters"
  unless ← isDefEq written list do throwError "other characters"
  goal.assign (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``String) text)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem launch_names_expected : LaunchNamesExpected := by
  refine ⟨rfl, ?_⟩
  simp only [launchedEntries, List.forall_mem_cons]
  repeat' refine And.intro ?_ ?_
  all_goals first
    | exact entryKernelName_eq (by string_chars) (by decide +kernel) (by decide +kernel) (by decide)
    | exact entryKernelName_mangled (by string_chars) (by decide +kernel) (by decide +kernel)
    | simp

/-- `Plain` as the facts the name reader tests. -/
theorem Plain.head {char : Char} {rest : List Char} (plain : Plain (char :: rest)) :
    (char ≠ '(' ∧ char ≠ ' ' ∧ char ≠ '<' ∧ char ≠ '>' ∧ char ≠ ',') ∧
      openingBrackets.contains char = false ∧ closingBrackets.contains char = false ∧ Plain rest := by
  have first := plain char (by simp)
  have marks : "<>()[]{}, ".toList = ['<', '>', '(', ')', '[', ']', '{', '}', ',', ' '] := by decide
  have opening : openingBrackets = ['<', '(', '[', '{'] := by decide
  have closing : closingBrackets = ['>', ')', ']', '}'] := by decide
  rw [marks] at first
  rw [opening, closing]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at first
  refine ⟨by tauto, ?_, ?_, fun other mem => plain other (by simp [mem])⟩ <;>
    simp [first]

theorem anonymous_eq : anonymousNamespace = ['(', 'a', 'n', 'o', 'n', 'y', 'm', 'o', 'u', 's', ' ',
    'n', 'a', 'm', 'e', 's', 'p', 'a', 'c', 'e', ')', ':', ':'] := by decide

theorem dropAnonymous_other {char : Char} (other : char ≠ '(') (rest : List Char) :
    dropAnonymous 0 (char :: rest) = char :: dropAnonymous 0 rest := by
  have no : anonymousNamespace.isPrefixOf (char :: rest) = false := by
    rw [anonymous_eq]; simp [List.isPrefixOf, other.symm]
  rw [dropAnonymous, no]; rfl

theorem dropAnonymous_plain : ∀ {text : List Char}, Plain text → ∀ rest,
    dropAnonymous 0 (text ++ rest) = text ++ dropAnonymous 0 rest
  | [], _, _ => rfl
  | _ :: _, plain, rest => by
    rw [List.cons_append, dropAnonymous_other plain.head.1.1, dropAnonymous_plain plain.head.2.2.2]
    rfl

theorem declaredName_plain : ∀ {text : List Char}, Plain text → ∀ name arguments rest,
    declaredName 0 name arguments (text ++ rest) =
      declaredName 0 (text.reverse ++ name) arguments rest
  | [], _, _, _, _ => rfl
  | _ :: _, plain, name, arguments, rest => by
    obtain ⟨⟨a, b, c, -, -⟩, -, -, tail⟩ := plain.head
    rw [List.cons_append, declaredName, ite_eq_left rfl, ite_eq_right a, ite_eq_right b, ite_eq_right c,
      declaredName_plain tail]
    simp

theorem declaredName_inside {depth : Nat} : ∀ {text : List Char}, Plain text → ∀ name arguments rest,
    declaredName (depth + 1) name arguments (text ++ rest) =
      declaredName (depth + 1) name arguments rest
  | [], _, _, _, _ => rfl
  | _ :: _, plain, name, arguments, rest => by
    obtain ⟨-, a, b, tail⟩ := plain.head
    rw [List.cons_append, declaredName, ite_eq_right (by omega), a, b]
    exact declaredName_inside tail name arguments rest

theorem templateArguments_plain {depth : Nat} : ∀ {text : List Char}, Plain text → ∀ argument rest,
    templateArguments depth argument (text ++ rest) =
      templateArguments depth (text.reverse ++ argument) rest
  | [], _, _, _ => rfl
  | _ :: _, plain, argument, rest => by
    obtain ⟨⟨-, -, -, c, d⟩, a, b, tail⟩ := plain.head
    rw [List.cons_append, templateArguments, ite_eq_right (by simp [c]), ite_eq_right (by simp [d]), a, b]
    simp only [Bool.false_eq_true, ite_false]
    rw [templateArguments_plain tail]
    simp

/-- The name of the class a wrapper launches, from the text of its template arguments. -/
theorem launchedName {name parameters : List Char} (named : Plain name)
    (given : Plain parameters) (rest : List Char) (before : List Char) (integer : isInteger before = true) :
    (match (before :: templateArguments 0 [] (' ' :: name ++ '<' :: parameters ++ '>' :: '>' :: rest)).dropWhile
        (!isInteger ·) with
      | _ :: launched :: _ => some (declaredName 0 [] [] launched).1
      | _ => none) = some name := by
  have opened : openingBrackets.contains '<' = true := by decide
  have closed : closingBrackets.contains '>' = true := by decide
  have notOpen : openingBrackets.contains '>' = false := by decide
  have blank : openingBrackets.contains ' ' = false ∧ closingBrackets.contains ' ' = false := by decide
  have parsed : templateArguments 0 [] (' ' :: name ++ '<' :: parameters ++ '>' :: '>' :: rest) =
      [' ' :: name ++ '<' :: parameters ++ ['>']] := by
    simp only [List.cons_append, List.append_assoc]
    rw [templateArguments, ite_eq_right (by decide), ite_eq_right (by decide), blank.1, blank.2]
    simp only [Bool.false_eq_true, ite_false]
    rw [templateArguments_plain named, templateArguments, ite_eq_right (by decide), ite_eq_right (by decide), opened,
      ite_eq_left rfl, templateArguments_plain given, templateArguments, ite_eq_right (by omega), ite_eq_right (by omega),
      notOpen, closed]
    simp [templateArguments]
  rw [parsed]
  simp only [List.dropWhile, integer, Bool.not_true]
  simp only [List.cons_append, List.append_assoc]
  rw [declaredName, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl, declaredName_plain named, declaredName,
    ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, declaredName_inside given,
    declaredName, ite_eq_right (by omega), notOpen, closed]
  simp [declaredName]

theorem dropAnonymous_call (rest : List Char) :
    dropAnonymous 0 ('(' :: 'k' :: rest) = '(' :: dropAnonymous 0 ('k' :: rest) := by
  have no : anonymousNamespace.isPrefixOf ('(' :: 'k' :: rest) = false := by
    rw [anonymous_eq]; simp [List.isPrefixOf]
  rw [dropAnonymous, no]; rfl

theorem dropAnonymous_last {text : List Char} (plain : Plain text) :
    dropAnonymous 0 ('(' :: text) = '(' :: text := by
  have no : anonymousNamespace.isPrefixOf ('(' :: text) = false := by
    rw [anonymous_eq, Bool.eq_false_iff]
    intro found
    have := (List.isPrefixOf_iff_prefix.mp found).subset (List.mem_cons.mpr (.inr (by decide :
      ' ' ∈ _)))
    exact plain ' ' (by simpa using this) (by decide)
  rw [dropAnonymous, no]
  have rest := dropAnonymous_plain plain []
  rw [List.append_nil] at rest
  simp only [Bool.false_eq_true, ite_false, rest, dropAnonymous, List.append_nil]

theorem opening_eq : openingBrackets = ['<', '(', '[', '{'] := rfl
theorem closing_eq : closingBrackets = ['>', ')', ']', '}'] := by decide

/-- After the class and the end of the wrapper's arguments come its parameters, which end the name. -/
theorem declaredName_launched {name parameters : List Char} (named : Plain name)
    (given : Plain parameters) (wrapper arguments rest : List Char) :
    declaredName 1 wrapper arguments
      (name ++ '<' :: (parameters ++ '>' :: '>' :: '(' :: rest)) = (wrapper.reverse, arguments) := by
  rw [declaredName_inside named]
  simp only [declaredName, opening_eq, closing_eq]
  simp [declaredName_inside given, declaredName, opening_eq, closing_eq]

theorem templateArguments_next {text : List Char} (plain : Plain text) (argument rest : List Char) :
    templateArguments 0 argument (text ++ ',' :: rest) =
      (text.reverse ++ argument).reverse :: templateArguments 0 [] rest := by
  rw [templateArguments_plain plain, templateArguments]
  simp

theorem srcKernelName_eq {demangled name : String} (named : name ≠ "")
    (kernel : declaredKernel demangled.toList = some name.toList) :
    srcKernelName demangled = .ok name := by
  have nonempty : name.toList ≠ [] := by simpa using named
  rw [srcKernelName, kernel]
  cases listed : name.toList with
  | nil => exact absurd listed nonempty
  | cons char chars => simp [← listed]

/-- The text of a launched class and what follows it has no anonymous namespace. -/
theorem dropAnonymous_launched {name parameters arguments : List Char} (named : Plain name)
    (given : Plain parameters) (passed : Plain arguments) :
    dropAnonymous 0 (name ++ '<' :: (parameters ++ '>' :: '>' :: '(' :: arguments)) =
      name ++ '<' :: (parameters ++ '>' :: '>' :: '(' :: arguments) := by
  rw [dropAnonymous_plain named, dropAnonymous_other (by decide), dropAnonymous_plain given,
    dropAnonymous_other (by decide), dropAnonymous_other (by decide), dropAnonymous_last passed]

theorem wrapped {name parameters rest wrapper : List Char} {before : List (List Char)}
    (named : Plain name) (given : Plain parameters)
    (wraps : kernelWrappers.contains (String.ofList wrapper) = true) {signature arguments : List Char}
    (declared : declaredName 0 [] [] (dropAnonymous 0 signature) = (wrapper, arguments))
    (listed : (templateArguments 0 [] arguments).dropWhile (!isInteger ·) =
      before ++ templateArguments 0 [] (' ' :: name ++ '<' :: parameters ++ '>' :: '>' :: rest))
    {integer : List Char} (single : before = [integer]) (isInt : isInteger integer = true) :
    declaredKernel signature = some name := by
  have launched := launchedName named given rest integer isInt
  rw [List.dropWhile_cons_of_neg (by simp [isInt])] at launched
  unfold declaredKernel
  rw [declared]
  simp only [wraps, ite_true, listed, single, List.singleton_append]
  exact launched

/-- `kentry` with an architecture, as `std::enable_if<…>::type ck_tile::kentry<ck_tile::gfx950_t, 2,`. -/
def packedPrefix : List Char :=
  ("std::enable_if<!(kattr_no_packed_fp32_ops_v<ck_tile::gfx950_t>), void>::type " ++
    "ck_tile::kentry<ck_tile::gfx950_t, 2,").toList

def plainPrefix : List Char := "void ck_tile::kentry<1,".toList

set_option maxRecDepth 4000 in
theorem wrapper_expected : WrapperExpected := by
  refine ⟨rfl, fun name parameters arguments nonempty named given passed => ?_⟩
  have clean := dropAnonymous_launched named given passed
  constructor <;> refine srcKernelName_eq nonempty ?_
  · have split (rest : List Char) : dropAnonymous 0 (packedPrefix ++ ' ' :: rest) =
        packedPrefix ++ ' ' :: dropAnonymous 0 rest := by
      simp [packedPrefix, dropAnonymous_other, dropAnonymous_call]
    have declared (rest : List Char) : declaredName 0 [] [] (packedPrefix ++ ' ' :: rest) =
        declaredName 1 "ck_tile::kentry".toList.reverse
          ("ck_tile::gfx950_t, 2,".toList ++ ' ' :: rest) rest := by
      simp only [packedPrefix, String.toList_append, String.reduceToList, List.cons_append,
        List.nil_append]
      rfl
    have listed (rest : List Char) : (templateArguments 0 [] ("ck_tile::gfx950_t, 2,".toList ++ rest)).dropWhile
        (!isInteger ·) = [[' ', '2']] ++ templateArguments 0 [] rest := by
      have architecture : isInteger "ck_tile::gfx950_t".toList = false := by decide
      have size : isInteger [' ', '2'] = true := by decide
      simp only [String.reduceToList] at architecture
      simp [templateArguments, opening_eq, closing_eq, List.dropWhile, architecture, size]
    refine wrapped (wrapper := "ck_tile::kentry".toList) named given (by decide)
      (arguments := "ck_tile::gfx950_t, 2,".toList ++ ' ' :: (name.toList ++ '<' :: (parameters.toList ++
        '>' :: '>' :: '(' :: arguments.toList))) (rest := '(' :: arguments.toList) ?_ ?_ rfl
      (by decide : isInteger [' ', '2'] = true)
    · have text : ("std::enable_if<!(kattr_no_packed_fp32_ops_v<ck_tile::gfx950_t>), void>::type " ++
          "ck_tile::kentry<ck_tile::gfx950_t, 2, " ++ name ++ "<" ++ parameters ++ ">>(" ++
            arguments).toList = packedPrefix ++ ' ' :: (name.toList ++ '<' :: (parameters.toList ++
              '>' :: '>' :: '(' :: arguments.toList)) := by
        simp [packedPrefix]
      rw [text, split, clean, declared, declaredName_launched named given]
      simp
    · rw [listed]; simp
  · have split (rest : List Char) : dropAnonymous 0 (plainPrefix ++ ' ' :: rest) =
        plainPrefix ++ ' ' :: dropAnonymous 0 rest := by
      simp [plainPrefix, dropAnonymous_other]
    have declared (rest : List Char) : declaredName 0 [] [] (plainPrefix ++ ' ' :: rest) =
        declaredName 1 "ck_tile::kentry".toList.reverse ("1,".toList ++ ' ' :: rest) rest := by
      simp only [plainPrefix, String.reduceToList, List.cons_append, List.nil_append]
      rfl
    have listed (rest : List Char) : (templateArguments 0 [] ("1,".toList ++ rest)).dropWhile
        (!isInteger ·) = [['1']] ++ templateArguments 0 [] rest := by
      have size : isInteger ['1'] = true := by decide
      simp [templateArguments, opening_eq, closing_eq, size]
    refine wrapped (wrapper := "ck_tile::kentry".toList) named given (by decide)
      (arguments := "1,".toList ++ ' ' :: (name.toList ++ '<' :: (parameters.toList ++
        '>' :: '>' :: '(' :: arguments.toList))) (rest := '(' :: arguments.toList) ?_ ?_ rfl
      (by decide : isInteger ['1'] = true)
    · have text : ("void ck_tile::kentry<1, " ++ name ++ "<" ++ parameters ++ ">>(" ++
            arguments).toList = plainPrefix ++ ' ' :: (name.toList ++ '<' :: (parameters.toList ++
              '>' :: '>' :: '(' :: arguments.toList)) := by
        simp [plainPrefix]
      rw [text, split, clean, declared, declaredName_launched named given]
      simp
    · rw [listed]; simp

theorem kernel_name_expected : KernelNameExpected := by
  unfold KernelNameExpected
  decide +kernel

theorem src_file_expected : SrcFileExpected := by
  unfold SrcFileExpected
  decide +kernel

theorem name_binding_expected : NameBindingExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end AMDGPU.Lowering.Contract
