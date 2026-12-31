import AMDGPU.Lowering.Contract.BindingSpec
import Lean.Elab.Tactic
import Std.Data.TreeMap.Raw.Lemmas
import Std.Data.TreeMap.Raw.WF

namespace AMDGPU.Lowering.Contract

open Lean (Json)
open Spec

theorem width_expected : WidthExpected := by
  refine ⟨fun type => ?_, fun _ _ => rfl, rfl⟩
  cases type with
  | float format =>
    simp only [SrcType.width?, floatWidth?, storedBytes]
    split_ifs with one two four eight
    · rw [one]; rfl
    · rw [two]; rfl
    · rw [four]; rfl
    · rw [eight]; rfl
    · split <;> first | rfl | contradiction
  | int width signed => cases width <;> rfl
  | _ => rfl

theorem elementVars_eq : elementVars = elementNames := by
  funext ⟨name, var⟩
  have float (format : Spec.Numerics.FloatFormat) := width_expected.1 (.float format)
  match var with
  | .kernarg _ (.pointer (.float format)) =>
    simp only [elementVars, elementNames, ← float format]
    change _ = _ :: ((floatWidth? format).map Width.bytes).toList.map _
    cases floatWidth? format <;> rfl
  | .kernarg _ (.pointer (.int width signed)) => cases width <;> rfl
  | .kernarg _ (.pointer .bool) | .kernarg _ (.pointer (.pointer _)) | .kernarg _ (.float _)
  | .kernarg _ (.int _ _) | .kernarg _ .bool | .dispatch _ | .compileTime _ | .compileTimeReal _
  | .compileTimeString _ => rfl

theorem bound_names_expected : BoundNamesExpected := by
  intro vars name
  rw [Binding.ofVars, List.lookup_append, List.lookup_append, elementVars_eq]
  rfl

theorem element_vars_expected : ElementVarsExpected := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fits_expected : FitsExpected := by
  refine ⟨fun args offset type => ?_, fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  unfold SrcVar.fits
  cases width : type.width? <;> simp [width]

theorem read_type_expected : ReadTypeExpected := by
  intro target json type written
  induction written with
  | bool => rw [readType]; rfl
  | float named =>
    rw [readType]
    cases target <;>
    simp only [formatNames, sharedNames, List.cons_append, List.nil_append, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at named <;>
    rcases named with h | h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl
  | int width signed => rw [readType]; cases width <;> rfl
  | @pointer json type _ read =>
    have step : readType target (.mkObj [("pointer", json)]) =
        (readType target json).map .pointer := by rw [readType]; rfl
    rw [step, read]
    rfl

theorem read_format_rejects : ReadFormatRejects := by
  intro target name unknown
  have other : name ∉ ["f16", "bf16", "f32", "f64", "fp16", "fp32", "e4m3fn", "e4m3fnuz",
      "e5m2fnuz", "e4m3", "e5m2"] := by cases target <;> exact unknown
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
  unfold readFormat
  split <;> simp_all [Except.toOption]

theorem read_width_rejects : ReadWidthRejects := by
  intro target bits signed other
  obtain ⟨message, unknown⟩ : ∃ message, readWidth (.num bits) = .error message := by
    have number : (Json.num bits).getNat? = .ok bits := rfl
    unfold readWidth
    simp only [number, bind, Except.bind]
    split
    · exact absurd rfl (other .w8)
    · exact absurd rfl (other .w16)
    · exact absurd rfl (other .w32)
    · exact absurd rfl (other .w64)
    · exact ⟨_, rfl⟩
  rw [readType]
  change ((readWidth (.num bits)).bind _).toOption = none
  rw [unknown]
  rfl

theorem read_var_expected : ReadVarExpected := by
  intro target
  refine ⟨fun offset json type written => ?_, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  have step : readVar target (.mkObj [("kernarg", .num offset), ("srcType", json)]) =
      (readType target json).bind fun type => .ok (.kernarg offset type) := rfl
  rw [step, read_type_expected target json type written]
  rfl

theorem read_var_rejects : ReadVarRejects := by
  intro target
  cases target <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem captured_binding_expected : CapturedBindingExpected := by
  intro target
  cases target <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem captured_binding_rejects : CapturedBindingRejects := by
  intro target
  cases target <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem tensor_map_named : TensorMapNamed := by
  intro target args name map
  change Except.error (name ++ ": " ++ _) = _
  rw [String.append_assoc]
  rfl

theorem kernel_entry_expected : KernelEntryExpected := fun _ => ⟨rfl, rfl, rfl, rfl⟩

theorem target_format_expected : TargetFormatExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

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

theorem names_written (kernel : String) (written : List (String × Json)) : ∃ names,
    Binding.namesOfFile (.mkObj [("kernel", .str kernel), ("vars", .mkObj written)]) kernel =
      .ok names ∧ names.Nodup ∧ ∀ name, name ∈ names ↔ name ∈ written.map Prod.fst := by
  have entry : kernelEntry (.mkObj [("kernel", .str kernel), ("vars", .mkObj written)]) kernel =
      .ok (.mkObj [("kernel", .str kernel), ("vars", .mkObj written)]) := by
    change (if (kernel == kernel) = true then _ else _) = _
    simp
  have valid : (Std.TreeMap.Raw.ofList written compare).WF := Std.TreeMap.Raw.WF.ofList
  refine ⟨(Std.TreeMap.Raw.ofList written compare).toList.map Prod.fst, ?_, ?_, fun name => ?_⟩
  · unfold Binding.namesOfFile
    rw [entry]
    rfl
  · rw [Std.TreeMap.Raw.map_fst_toList_eq_keys]
    exact Std.TreeMap.Raw.nodup_keys valid
  · rw [Std.TreeMap.Raw.map_fst_toList_eq_keys, Std.TreeMap.Raw.mem_keys valid,
      Std.TreeMap.Raw.mem_ofList]
    simp

theorem names_of_file_expected : NamesOfFileExpected := by
  refine ⟨rfl, rfl, rfl, names_written, fun target args json kernel binding read => ?_⟩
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
        cases bound : vars.toList.mapM (readEntry target args) with
        | error => simp only [bound] at read; cases read
        | ok pairs =>
          simp only [bound] at read
          cases read
          refine ⟨pairs, ?_, rfl, fun name listed => ?_⟩
          · rw [show pairs.map Prod.fst = _ from mapM_names bound]; rfl
          · simp only [Binding.ofVars, List.append_assoc]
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

/-! ### Unknown encodings -/

theorem skipArguments_unknown {char : Char} (unknown : char ∉ "ELNIJXPROKVDST".toList)
    (noDigit : char.isDigit = false) (upper : char.isLower = false) (outer : List Bool)
    (rest : List Char) : ∀ (before : List Char),
      (∀ c ∈ before, c.isLower ∨ c ∈ "PROKV".toList) → ∀ (fuel : Nat) (literal : Bool),
        skipArguments fuel (literal :: outer) (before ++ char :: rest) = none
  | [], _, 0, _ => rfl
  | [], _, fuel + 1, literal => by
    simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at unknown
    simp only [List.nil_append, skipArguments]
    split <;> simp_all
  | _ :: _, _, 0, _ => rfl
  | c :: before, plain, fuel + 1, literal => by
    have next := skipArguments_unknown unknown noDigit upper outer rest before
      (fun other mem => plain other (by simp [mem])) fuel literal
    rcases plain c (by simp) with lower | qualifier
    · have cases : c ≠ 'E' ∧ c ≠ 'L' ∧ c ≠ 'N' ∧ c ≠ 'I' ∧ c ≠ 'J' ∧ c ≠ 'X' ∧ c ≠ 'P' ∧ c ≠ 'R' ∧
          c ≠ 'O' ∧ c ≠ 'K' ∧ c ≠ 'V' ∧ c ≠ 'D' ∧ c ≠ 'S' ∧ c ≠ 'T' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
          exact absurd lower (by decide)
      have noDigit : c.isDigit = false := by
        simp only [Char.isLower, Char.isDigit, Bool.and_eq_true, decide_eq_true_eq,
          Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt32.le_iff_toNat_le] at lower ⊢
        right
        have := lower.1
        simp at this ⊢
        omega
      simp only [List.cons_append, skipArguments]
      split <;> simp_all
    · simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at qualifier
      rcases qualifier with rfl | rfl | rfl | rfl | rfl <;> exact next

theorem skipArguments_unknownD {char : Char} (unknown : char ∉ "FBUp".toList) (outer : List Bool)
    (rest : List Char) (fuel : Nat) (literal : Bool) :
    skipArguments fuel (literal :: outer) ('D' :: char :: rest) = none := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at unknown
    simp only [skipArguments]
    split <;> simp_all
    obtain ⟨rfl, rfl⟩ := ‹'D' = _ ∧ _›
    exact (ite_eq_right (by decide)).trans (ite_eq_right (by decide))

theorem identifier_written (digit first : Char) (text rest : List Char)
    (isDigit : digit.isDigit = true := by decide) (noDigit : first.isDigit = false := by decide)
    (size : digit.toNat - '0'.toNat = text.length + 1 := by decide) :
    identifier (digit :: first :: (text ++ rest)) = some (.ofList (first :: text), rest) := by
  have number : leadingNumber (digit :: first :: (text ++ rest)) =
      (text.length + 1, first :: (text ++ rest)) := by
    simp only [leadingNumber, List.takeWhile, List.dropWhile, isDigit, noDigit, List.foldl, size]
    simp
  simp [identifier, number]

/-- Where no fuel reads the text inside a bracket, none reads the bracket. -/
theorem skipArguments_open {bracket : Char} (opens : bracket = 'N' ∨ bracket = 'I') {literal : Bool}
    {outer : List Bool} {rest : List Char}
    (unread : ∀ fuel, skipArguments fuel (false :: literal :: outer) rest = none) :
    ∀ fuel, skipArguments fuel (literal :: outer) (bracket :: rest) = none
  | 0 => rfl
  | fuel + 1 => by rcases opens with rfl | rfl <;> exact unread fuel

theorem digit_other {digit : Char} (isDigit : digit.isDigit = true) :
    digit ∉ "ELNIJXPROKVDST".toList := by
  intro mem
  simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact absurd isDigit (by decide)

theorem skipArguments_name {digit : Char} (isDigit : digit.isDigit = true) {name : String}
    {outer : List Bool} {rest after : List Char}
    (read : identifier (digit :: rest) = some (name, after))
    (unread : ∀ fuel, skipArguments fuel (false :: outer) after = none) :
    ∀ fuel, skipArguments fuel (false :: outer) (digit :: rest) = none
  | 0 => rfl
  | fuel + 1 => by
    have other := digit_other isDigit
    simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    simp only [skipArguments]
    split <;> simp_all

theorem nestedName_name {digit : Char} (isDigit : digit.isDigit = true) {name : String}
    {first : Option String} {arguments rest after : List Char}
    (read : identifier (digit :: rest) = some (name, after))
    (unread : ∀ fuel names, nestedName fuel first names arguments after = none) :
    ∀ fuel names, nestedName fuel first names arguments (digit :: rest) = none
  | 0, _ => rfl
  | fuel + 1, names => by
    have other := digit_other isDigit
    simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    simp only [nestedName]
    split <;> simp_all

theorem nestedName_arguments {first : Option String} {arguments rest : List Char}
    (unread : ∀ fuel, skipArguments fuel [false] rest = none) :
    ∀ fuel names, nestedName fuel first names arguments ('I' :: rest) = none
  | 0, _ => rfl
  | fuel + 1, names => by rw [nestedName, unread]

/-- The integer `1` before a wrapper's kernel changes nothing of what follows it. -/
theorem skipArguments_first {outer : List Bool} {rest : List Char}
    (unread : ∀ fuel, skipArguments fuel (false :: outer) rest = none) :
    ∀ fuel, skipArguments fuel (false :: outer) ('L' :: 'i' :: '1' :: 'E' :: rest) = none
  | 0 | 1 | 2 | 3 => rfl
  | fuel + 4 => unread fuel

/-- An entry whose name stops at an unknown encoding is an error. -/
theorem rejected_of_nestedName {chars : List Char}
    (unread : ∀ fuel names, nestedName fuel none names [] chars = none) :
    (entryKernelName (.ofList ('_' :: 'Z' :: 'N' :: chars))).toOption = none := by
  have mangled : "_Z".toList.isPrefixOf ('_' :: 'Z' :: 'N' :: chars) = true := by simp
  simp only [entryKernelName, mangledKernelName?, String.toList_ofList, mangled, mangledKernel?,
    mangledName, unread, ite_true]
  rfl

theorem unknown_encoding_rejects : UnknownEncodingRejects := by
  refine ⟨fun before char rest plain unknown noDigit upper => ?_, fun char rest unknown => ?_,
    fun char rest unknown noDigit => ?_⟩
  · have unread (outer : List Bool) (fuel : Nat) (literal : Bool) :=
      skipArguments_unknown unknown noDigit upper outer rest before plain fuel literal
    have inner (outer : List Bool) : ∀ fuel, skipArguments fuel (false :: outer)
        ('N' :: '2' :: 'n' :: 's' :: '3' :: 'b' :: 'a' :: 'r' :: 'I' :: (before ++ char :: rest)) =
          none :=
      skipArguments_open (.inl rfl) <| skipArguments_name (digit := '2') (by decide) (identifier_written '2' 'n' ['s'] _) <|
        skipArguments_name (digit := '3') (by decide) (identifier_written '3' 'b' ['a', 'r'] _) <| skipArguments_open (.inr rfl) fun fuel =>
          unread _ fuel false
    have two (rest : List Char) := identifier_written '2' 'n' ['s'] rest
    have three (rest : List Char) := identifier_written '3' 'f' ['o', 'o'] rest
    refine ⟨?_, ?_, ?_⟩ <;> simp only [String.reduceToList, List.cons_append, List.nil_append] <;>
      refine rejected_of_nestedName ?_
    · exact nestedName_name (by decide) (two _) <| nestedName_name (by decide) (three _) <|
        nestedName_arguments fun fuel => unread _ fuel false
    · exact nestedName_name (by decide) (two _) <| nestedName_name (by decide) (three _) <|
        nestedName_arguments (inner [])
    · exact nestedName_name (by decide)
          (identifier_written '7' 'c' ['k', '_', 't', 'i', 'l', 'e'] _) <|
        nestedName_name (by decide) (identifier_written '6' 'k' ['e', 'n', 't', 'r', 'y'] _) <|
          nestedName_arguments (skipArguments_first (inner []))
  · simp only [String.reduceToList, List.cons_append, List.nil_append]
    exact rejected_of_nestedName <|
      nestedName_name (by decide) (identifier_written '2' 'n' ['s'] _) <|
        nestedName_name (by decide) (identifier_written '3' 'f' ['o', 'o'] _) <|
          nestedName_arguments fun fuel => skipArguments_unknownD unknown [] rest fuel false
  · simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at unknown
    simp only [String.reduceToList, List.cons_append, List.nil_append]
    have stop : identifier (char :: rest) = none := by simp [identifier, leadingNumber, noDigit]
    refine rejected_of_nestedName <|
      nestedName_name (by decide) (identifier_written '2' 'n' ['s'] _) fun fuel names => ?_
    cases fuel with
    | zero => rfl
    | succ fuel =>
      simp only [nestedName]
      split <;> simp_all

/-! ### Paths -/

theorem pathComponents_name : ∀ {name : List Char}, '/' ∉ name → ∀ component rest,
    pathComponents component (name ++ rest) = pathComponents (name.reverse ++ component) rest
  | [], _, _, _ => rfl
  | char :: name, plain, component, rest => by
    simp only [List.mem_cons, not_or] at plain
    have step : pathComponents component (char :: (name ++ rest)) =
        pathComponents (char :: component) (name ++ rest) := by
      rw [pathComponents]
      exact fun same => plain.1 same.symm
    rw [List.cons_append, step, pathComponents_name plain.2]
    simp

theorem pathComponents_intercalate : ∀ {components : List String}, components ≠ [] →
    (∀ name ∈ components, '/' ∉ name.toList) →
    pathComponents [] ("/".intercalate components).toList = components
  | [], given, _ => absurd rfl given
  | [name], _, plain => by
    have read := pathComponents_name (plain name (by simp)) [] []
    simpa [pathComponents] using read
  | name :: next :: rest, _, plain => by
    have later := pathComponents_intercalate (components := next :: rest) (by simp)
      fun other mem => plain other (List.mem_cons_of_mem _ mem)
    have text : ("/".intercalate (name :: next :: rest)).toList =
        name.toList ++ '/' :: ("/".intercalate (next :: rest)).toList := by
      simp [String.toList_intercalate, List.intercalate]
    rw [text, pathComponents_name (plain name (by simp)), pathComponents, later]
    simp

/-- Whether a component and the one below it are an official checkout and its source directory. -/
theorem belowRoot_cons (root directory : String) (rest : List String) :
    belowRoot (root :: directory :: rest) = if (root, directory) ∈ officialDirectories then
      some (directory :: rest) else belowRoot (directory :: rest) := by
  rw [belowRoot]
  by_cases aiter : root = "aiter"
  · subst aiter; simp [sourceRoots, officialDirectories]
  by_cases kernels : root = "composable_kernel"
  · subst kernels; simp [sourceRoots, officialDirectories, List.lookup]
  by_cases attention : root = "flash-attention"
  · subst attention; simp [sourceRoots, officialDirectories, List.lookup]
  · simp [sourceRoots, officialDirectories, List.lookup, beq_eq_false_iff_ne.mpr, aiter, kernels,
      attention]

theorem belowRoot_first {root directory : String} {below : List String}
    (official : (root, directory) ∈ officialDirectories) : ∀ {before : List String},
      (∀ outer inner, [outer, inner] <:+: before ++ [root] → (outer, inner) ∉ officialDirectories) →
      belowRoot (before ++ root :: directory :: below) = some (directory :: below)
  | [], _ => by rw [List.nil_append, belowRoot_cons, ite_eq_left official]
  | [name], first => by
    rw [List.cons_append, List.nil_append, belowRoot_cons,
      ite_eq_right (first name root (List.infix_rfl)), belowRoot_cons, ite_eq_left official]
  | name :: next :: before, first => by
    rw [List.cons_append, List.cons_append, belowRoot_cons,
      ite_eq_right (first name next ⟨[], before ++ [root], by simp⟩), ← List.cons_append]
    exact belowRoot_first official fun outer inner inside =>
      first outer inner (inside.trans (List.suffix_cons name _).isInfix)

theorem belowRoot_none : ∀ {components : List String},
    (∀ outer inner, [outer, inner] <:+: components → (outer, inner) ∉ officialDirectories) →
      belowRoot components = none
  | [], _ | [_], _ => rfl
  | name :: next :: rest, unofficial => by
    rw [belowRoot_cons, ite_eq_right (unofficial name next ⟨[], rest, by simp⟩)]
    exact belowRoot_none fun outer inner inside =>
      unofficial outer inner (inside.trans (List.suffix_cons name _).isInfix)

theorem src_file_exact : SrcFileExact := by
  intro components given plain file
  simp only [file, srcFile, pathComponents_intercalate given plain]
  constructor
  · rintro before root directory below rfl official first
    rw [belowRoot_first official first]
    rfl
  · intro unofficial
    rw [belowRoot_none unofficial]
    rfl

/-! ### Name bindings -/

theorem triton_names_expected : TritonNamesExpected :=
  ⟨fun _ _ _ => ⟨rfl, fun _ => rfl⟩, by decide +kernel, by decide +kernel⟩

theorem mapM_getStr (names : List String) :
    (names.map Json.str).mapM (fun json : Json => json.getStr?) = .ok names := by
  induction names with
  | nil => rfl
  | cons name names ih => rw [List.map_cons, List.mapM_cons, ih]; rfl

theorem kernelClass_listed (classes : List (String × String)) (symbol : String) :
    kernelClass? (.mkObj [("kernels", .arr (classes.map fun entry =>
      Json.mkObj [("kernel", .str entry.1), ("class", .str entry.2)]).toArray)]) symbol =
        classes.lookup symbol := by
  change ((classes.map _).find? _).bind _ = _
  induction classes with
  | nil => rfl
  | cons entry classes ih =>
    have first : stringField? (Json.mkObj [("kernel", .str entry.1), ("class", .str entry.2)])
        "kernel" = some entry.1 := rfl
    simp only [List.map_cons, List.find?_cons, first, List.lookup]
    by_cases same : symbol = entry.1
    · subst same
      simp only [beq_self_eq_true]
      rfl
    · simp only [Option.some_beq_some, beq_eq_false_iff_ne.mpr same,
        beq_eq_false_iff_ne.mpr (Ne.symm same)]
      exact ih

theorem class_names_expected : ClassNamesExpected := by
  intro className path symbol symbols classes file binding
  have names (binding : Json) : namedIn file binding symbol = some (if symbol ∈ symbols then
      some ((kernelClass? binding symbol).getD className, srcFile path) else none) := by
    have read : NameBinding.ofJson file binding = ((symbols.map Json.str).mapM (fun json : Json => json.getStr?)).bind
        fun listed => .ok fun symbol => if listed.contains symbol then
          some { srcName := (kernelClass? binding symbol).getD className, file := srcFile path }
        else none := rfl
    rw [namedIn, read, mapM_getStr]
    by_cases listed : symbol ∈ symbols <;> simp [Except.bind, Except.toOption, listed]
  refine ⟨names .null, ?_⟩
  rw [names binding, kernelClass_listed]

theorem listed_names_expected : ListedNamesExpected := by
  intro path symbol entries file
  let write (entry : String × String) : Json :=
    .mkObj [("name", .str entry.1), ("demangled", .str entry.2)]
  have read : NameBinding.ofJson file .null = ((entries.map write).mapM
      (readKernelName (srcFile path))).bind fun kernels => .ok fun symbol => kernels.lookup symbol := rfl
  have entryRead (entry : String × String) : readKernelName (srcFile path) (write entry) =
      (entryKernelName entry.2).map fun source => (entry.1, { srcName := source, file := srcFile path }) := by
    change (entryKernelName entry.2).bind _ = _
    cases entryKernelName entry.2 <;> rfl
  constructor
  · intro sources named
    have all : (entries.map write).mapM (readKernelName (srcFile path)) =
        .ok (((entries.map Prod.fst).zip sources).map fun pair =>
          (pair.1, { srcName := pair.2, file := srcFile path })) := by
      clear read file
      induction entries generalizing sources with
      | nil => rfl
      | cons entry entries ih =>
        cases sources with
        | nil => simp at named
        | cons source sources =>
          simp only [List.map_cons, List.cons.injEq] at named
          rw [List.map_cons, List.mapM_cons, entryRead, named.1, ih sources named.2]
          rfl
    rw [namedIn, read, all]
    simp only [Except.bind, Except.toOption, Option.map_some, Option.some.injEq]
    generalize (entries.map Prod.fst).zip sources = pairs
    induction pairs with
    | nil => rfl
    | cons pair pairs ih =>
      simp only [List.map_cons, List.lookup]
      cases symbol == pair.1
      · exact ih
      · rfl
  · rintro ⟨entry, listed, unnamed⟩
    have failed : ∃ message, (entries.map write).mapM (readKernelName (srcFile path)) =
        .error message := by
      clear read file
      induction entries with
      | nil => simp at listed
      | cons first entries ih =>
        rw [List.map_cons, List.mapM_cons, entryRead]
        cases head : entryKernelName first.2 with
        | error message => exact ⟨message, rfl⟩
        | ok source =>
          rcases List.mem_cons.mp listed with rfl | later
          · rw [head] at unnamed; simp [Except.toOption] at unnamed
          · obtain ⟨message, rest⟩ := ih later
            exact ⟨message, by rw [rest]; rfl⟩
    obtain ⟨message, failed⟩ := failed
    rw [namedIn, read, failed]
    rfl

theorem name_binding_expected : NameBindingExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end AMDGPU.Lowering.Contract
