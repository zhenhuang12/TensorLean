import AMDGPU.Lowering.Contract.KernelNames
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
    rcases named with h | h | h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl
  | int width signed => rw [readType]; cases width <;> rfl
  | @pointer json type _ read =>
    have step : readType target (.mkObj [("pointer", json)]) =
        (readType target json).map .pointer := by rw [readType]; rfl
    rw [step, read]
    rfl

theorem read_format_rejects : ReadFormatRejects := by
  intro target name unknown
  have other : name ∉ ["f16", "bf16", "f32", "f64", "fp16", "fp32", "e4m3fn", "e4m3fnuz",
      "e5m2fnuz", "e5m2ocp", "e4m3", "e5m2"] := by cases target <;> exact unknown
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

theorem tensor_map_file_expected : TensorMapFileExpected := by
  intro target
  cases target <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

theorem kernel_entry_expected : KernelEntryExpected := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem kernelEntry_own (name : String) (vars : Json) :
    kernelEntry (.mkObj [("kernel", .str name), ("vars", vars)]) (some name) =
      .ok (.mkObj [("kernel", .str name), ("vars", vars)]) :=
  ite_eq_left rfl

theorem kernelEntry_other {name other : String} (different : other ≠ name) (vars : Json) :
    (kernelEntry (.mkObj [("kernel", .str name), ("vars", vars)]) (some other)).toOption = none := by
  change (if name = other then _ else _ : Except String Json).toOption = none
  rw [ite_eq_right different.symm]
  rfl

theorem ofJson_missing {json : Json} {kernel : Option String}
    (missing : (kernelEntry json kernel).toOption = none) (target : Target)
    (args : List Launch.Arg) : (Binding.ofJson target args json kernel).toOption = none := by
  unfold Binding.ofJson
  cases found : kernelEntry json kernel with
  | error => rfl
  | ok => rw [found] at missing; cases missing

theorem single_file_expected : SingleFileExpected := by
  intro target args name vars file unnamed
  have own := kernelEntry_own name vars
  refine ⟨?_, ?_, fun given => ?_, fun other different => ⟨?_, ?_⟩⟩
  · unfold Binding.ofJson; rw [own]; rfl
  · unfold Binding.namesOfFile; rw [own]; rfl
  · cases given <;> rfl
  · exact ofJson_missing (kernelEntry_other different vars) target args
  · unfold Binding.namesOfFile
    cases found : kernelEntry file (some other) with
    | error => rfl
    | ok =>
      have missing := kernelEntry_other different vars
      rw [found] at missing
      cases missing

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
    exact kernelEntry_own kernel _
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

/-- The variables that an entry gives are its members, each read on its own. -/
theorem readVars_entries {target : Target} {args : List Launch.Arg} {entry : Json} {vars : List (String × SrcVar)}
    (read : readVars target args entry = .ok vars) : ∃ written, entry.getObjVal? "vars" = .ok (.obj written) ∧
      written.toList.mapM (readEntry target args) = .ok vars := by
  unfold readVars at read
  split at read
  · rename_i written object
    refine ⟨written, object, ?_⟩
    simp only [bind, Except.bind] at read
    split at read
    · cases read
    · rename_i each
      split at read <;> cases read
      exact each
  · cases read

theorem readCluster_names {entry : Json} {cluster : List (String × SrcVar)} (read : readCluster entry = .ok cluster) :
    cluster = [] ∨ cluster.map Prod.fst = ["clusterDim.x", "clusterDim.y", "clusterDim.z"] := by
  unfold readCluster at read
  split at read
  · cases read; exact .inl rfl
  · split at read <;> cases read
    exact .inr rfl

theorem names_of_file_expected : NamesOfFileExpected := by
  refine ⟨rfl, rfl, rfl, names_written, fun target args json kernel binding read => ?_⟩
  unfold Binding.ofJson at read
  unfold Binding.namesOfFile
  cases found : kernelEntry json kernel with
  | error => rw [found] at read; cases read
  | ok entry =>
    rw [found] at read
    simp only [bind, Except.bind] at read ⊢
    cases vars : readVars target args entry with
    | error => rw [vars] at read; cases read
    | ok pairs =>
      cases cluster : readCluster entry with
      | error => rw [vars, cluster] at read; cases read
      | ok extents =>
        rw [vars, cluster] at read
        cases read
        refine ⟨pairs, extents, ?_, readCluster_names cluster, rfl, fun name listed => ?_⟩
        · obtain ⟨written, object, bound⟩ := readVars_entries vars
          rw [object, show pairs.map Prod.fst = _ from mapM_names bound]
          rfl
        · simp only [Binding.ofVars, List.append_assoc]
          exact lookup_isSome listed

theorem file_readers_expected : FileReadersExpected := by
  intro path bindingPath target args kernel symbol parsed
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Names -/

theorem entryKernelName_eq {listed : String} {chars : List Char} {source : String}
    (written : listed = String.ofList chars)
    (demangled : "_Z".toList.isPrefixOf chars = false)
    (kernel : declaredKernel chars = some source.toList) :
    entryKernelName listed = .ok source := by
  subst written
  simp only [entryKernelName, srcKernelName, String.toList_ofList, demangled, kernel,
    Bool.false_eq_true, ite_false, String.ofList_toList]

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
    | exact entryKernelName_eq (by string_chars) (by decide +kernel) (by decide +kernel)
    | exact entryKernelName_mangled (by string_chars) (by decide +kernel) (by decide +kernel)
    | simp

/-- An entry is named where the grammar names it. -/
theorem entry_name_exact : EntryNameExact := by
  intro listed source
  have start : "_Z".toList.isPrefixOf listed.toList = true ↔ "_Z".toList <+: listed.toList :=
    List.isPrefixOf_iff_prefix
  unfold entryKernelName KernelNamed
  by_cases mangled : "_Z".toList <+: listed.toList
  · rw [ite_eq_left (start.mpr mangled), ite_eq_left mangled, ← mangledKernel_iff, mangledKernelName?]
    cases mangledKernel? listed.toList <;> simp
  · rw [ite_eq_right (fun found => mangled (start.mp found)), ite_eq_right mangled,
      ← declaredKernel_iff, srcKernelName]
    cases declaredKernel listed.toList with
    | none => simp
    | some name =>
      simp only [Except.ok.injEq, Option.some.injEq]
      constructor
      · rintro rfl; exact String.toList_ofList.symm
      · rintro rfl; exact String.ofList_toList

theorem srcKernelName_iff (listed source : String) :
    srcKernelName listed = .ok source ↔ DemangledNames listed.toList source.toList := by
  rw [← declaredKernel_iff, srcKernelName]
  cases declaredKernel listed.toList with
  | none => simp
  | some name =>
    simp only [Except.ok.injEq, Option.some.injEq]
    constructor
    · rintro rfl; exact String.toList_ofList.symm
    · rintro rfl; exact String.ofList_toList

/-! ### Plain text in the grammar -/

theorem Plain.char {text : List Char} (plain : Plain text) {char : Char} (mem : char ∈ text) :
    char ∉ "<>()[]{}".toList ∧ char ≠ ',' ∧ char ≠ '(' ∧ char ≠ ' ' := by
  have other := plain char mem
  simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at other ⊢
  tauto

theorem Plain.closed {text : List Char} (plain : Plain text) {outside rest : List Char}
    (comma : outside ⊆ [',']) (after : Closed outside rest) : Closed outside (text ++ rest) := by
  induction text with
  | nil => exact after
  | cons char text ih =>
    have first := plain.char (char := char) (by simp)
    exact .char first.1 (fun mem => first.2.1 (by simpa using comma mem))
      (ih fun other mem => plain other (List.mem_cons_of_mem _ mem))

theorem Plain.qualified {text : List Char} (plain : Plain text) {before name list : List Char}
    (read : QualifiedName before name list) (given : text ≠ []) :
    QualifiedName (before ++ text) (name ++ text) [] := by
  induction text generalizing before name list with
  | nil => exact absurd rfl given
  | cons char text ih =>
    have first := QualifiedName.char read (plain char (by simp))
    cases text with
    | nil => simpa using first
    | cons next text =>
      simpa using ih (fun other mem => plain other (List.mem_cons_of_mem _ mem)) first (by simp)

theorem Plain.noBracket {text : List Char} (plain : Plain text) : '(' ∉ text :=
  fun mem => (plain.char mem).2.2.1 rfl

/-- Text without a round bracket has no anonymous namespace. -/
theorem kept_text {text rest : List Char} (plain : '(' ∉ text) (after : WithoutAnonymous rest rest) :
    WithoutAnonymous (text ++ rest) (text ++ rest) := by
  induction text with
  | nil => exact after
  | cons char text ih =>
    simp only [List.mem_cons, not_or] at plain
    refine .char (fun found => plain.1 ?_) (ih plain.2)
    simp only [String.reduceToList] at found
    exact (List.cons_prefix_cons.mp found).1

/-- Parameters without a space are no anonymous namespace. -/
theorem kept_parameters {text : List Char} (plain : Plain text) :
    WithoutAnonymous ('(' :: text) ('(' :: text) := by
  refine .char (fun found => ?_) ?_
  · have space : ' ' ∈ '(' :: text := found.subset (by decide)
    exact (plain.char ((List.mem_cons.mp space).resolve_left (by decide))).2.2.2 rfl
  · simpa using kept_text plain.noBracket .nil

theorem plain_text {text : String}
    (plain : text.toList.all fun char => !("<>()[]{}, ".toList.contains char)) : Plain text.toList := by
  intro char mem
  simpa using List.all_eq_true.mp plain char mem

/-- The template argument list of a wrapper, which ends in the class it launches. -/
theorem wrapper_list {name parameters : List Char} (named : Plain name) (given : Plain parameters)
    {outside : List Char} (comma : outside ⊆ [',']) :
    Closed outside (' ' :: (name ++ '<' :: (parameters ++ ['>']))) :=
  .char (by decide) (fun mem => absurd (comma mem) (by decide))
    (named.closed comma (.group (closing := '>') (by simp [brackets])
      (by simpa using given.closed (outside := []) (by simp) .nil) .nil))

theorem wrapper_launched {name parameters : List Char} (nonempty : name ≠ []) (named : Plain name)
    (given : Plain parameters) :
    Signature (' ' :: (name ++ '<' :: (parameters ++ ['>']))) name parameters ∧
      ¬IntegerArgument (' ' :: (name ++ '<' :: (parameters ++ ['>']))) := by
  constructor
  · have written := QualifiedName.list (named.qualified .nil nonempty)
      (by simpa using given.closed (outside := []) (by simp) .nil)
    exact .returnType .nil (.name (by simpa using written))
  · rintro ⟨spaces, digits, same, blank, -, number⟩
    have bracket : '<' ∈ spaces ++ digits := by rw [← same]; simp
    rcases List.mem_append.mp bracket with mem | mem
    · exact absurd (blank _ mem) (by decide)
    · exact absurd (number _ mem) (by decide)

theorem integer_two : IntegerArgument " 2".toList :=
  ⟨[' '], ['2'], rfl, by simp, by simp, by simp⟩

theorem integer_one : IntegerArgument "1".toList :=
  ⟨[], ['1'], rfl, by simp, by simp, by simp⟩

theorem wrapper_expected : WrapperExpected := by
  refine ⟨rfl, fun name parameters arguments nonempty named given passed => ?_⟩
  have nonempty : name.toList ≠ [] := by simpa using nonempty
  obtain ⟨launched, noInteger⟩ := wrapper_launched nonempty named given
  have closed {outside : List Char} (comma : outside ⊆ [',']) := wrapper_list named given comma
  have wrapper : QualifiedName "ck_tile::kentry".toList "ck_tile::kentry".toList [] := by
    simpa using Plain.qualified (plain_text (text := "ck_tile::kentry") (by decide)) .nil (by decide)
  have kept := kept_text named.noBracket <| kept_text (text := ['<']) (by decide) <|
    kept_text given.noBracket <| kept_text (text := ">>".toList) (by decide) (kept_parameters passed)
  constructor <;> rw [srcKernelName_iff]
  · have architecture : Plain "ck_tile::gfx950_t".toList := plain_text (by decide)
    have noArchitecture : ¬IntegerArgument "ck_tile::gfx950_t".toList := by
      rw [← isInteger_iff]; decide
    have size {outside : List Char} (comma : outside ⊆ [',']) : Closed outside " 2".toList :=
      .char (by decide) (fun mem => absurd (comma mem) (by decide))
        (.char (by decide) (fun mem => absurd (comma mem) (by decide)) .nil)
    let last := ' ' :: (name.toList ++ '<' :: (parameters.toList ++ ['>']))
    have separated : Separated ("ck_tile::gfx950_t".toList ++ ',' :: (" 2".toList ++ ',' :: last))
        ["ck_tile::gfx950_t".toList, " 2".toList, last] := by
      refine ⟨by simp, by simp [List.intercalate], ?_⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by simpa using architecture.closed (outside := [',']) (by simp) .nil, size (by simp),
        closed (by simp)⟩
    have list : Closed [] ("ck_tile::gfx950_t".toList ++ ',' :: (" 2".toList ++ ',' :: last)) :=
      architecture.closed (by simp) <| .char (by decide) (by simp) <| .char (by decide) (by simp) <|
        .char (by decide) (by simp) <| .char (by decide) (by simp) (closed (by simp))
    have returned : ∃ wordName wordList, QualifiedName
        ("std::enable_if".toList ++ '<' ::
          ("!(kattr_no_packed_fp32_ops_v<ck_tile::gfx950_t>), void".toList ++ ['>']) ++
            "::type".toList) wordName wordList := by
      have start : QualifiedName "std::enable_if".toList "std::enable_if".toList [] := by
        simpa using Plain.qualified (plain_text (text := "std::enable_if") (by decide)) .nil
          (by decide)
      have inner : Closed [] "!(kattr_no_packed_fp32_ops_v<ck_tile::gfx950_t>), void".toList := by
        have deep : Closed [] "ck_tile::gfx950_t".toList := by
          simpa using architecture.closed (outside := []) (by simp) .nil
        have middle : Closed [] ("kattr_no_packed_fp32_ops_v".toList ++
            '<' :: ("ck_tile::gfx950_t".toList ++ '>' :: [])) :=
          (plain_text (by decide)).closed (by simp) (.group (by simp [brackets]) deep .nil)
        have tail : Closed [] ", void".toList :=
          .char (by decide) (by simp) <| .char (by decide) (by simp) <| .char (by decide) (by simp) <|
            .char (by decide) (by simp) <| .char (by decide) (by simp) <|
              .char (by decide) (by simp) .nil
        exact .char (by decide) (by simp) (.group (opening := '(') (closing := ')')
          (by simp [brackets]) middle tail)
      exact ⟨_, _, Plain.qualified (plain_text (by decide)) (.list start inner) (by decide)⟩
    obtain ⟨_, _, returned⟩ := returned
    refine .wrapper (text := ("std::enable_if<!(kattr_no_packed_fp32_ops_v<ck_tile::gfx950_t>), void>::type " ++
      "ck_tile::kentry<ck_tile::gfx950_t, 2, " ++ name ++ "<" ++ parameters ++ ">>(" ++ arguments).toList)
      (list := "ck_tile::gfx950_t".toList ++ ',' :: (" 2".toList ++ ',' :: last)) ?_ ?_ separated
      (.architecture noArchitecture integer_two noInteger) launched nonempty
    · have whole := kept_text (text := "std::enable_if<!".toList) (by decide) <|
        WithoutAnonymous.char (char := '(') (fun found => by simp at found) <|
          kept_text (text := ("kattr_no_packed_fp32_ops_v<ck_tile::gfx950_t>), void>::type " ++
            "ck_tile::kentry<ck_tile::gfx950_t, 2, ").toList) (by decide) kept
      simpa using whole
    · have whole := Signature.returnType returned (.parameters (after := arguments.toList)
        (.list wrapper list))
      simpa [last] using whole
  · let last := ' ' :: (name.toList ++ '<' :: (parameters.toList ++ ['>']))
    have separated : Separated ("1".toList ++ ',' :: last) ["1".toList, last] := by
      refine ⟨by simp, by simp [List.intercalate], ?_⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.char (by decide) (by decide) .nil, closed (by simp)⟩
    have list : Closed [] ("1".toList ++ ',' :: last) :=
      .char (by decide) (by simp) (.char (by decide) (by simp) (closed (by simp)))
    have returned : QualifiedName "void".toList "void".toList [] := by
      simpa using Plain.qualified (plain_text (text := "void") (by decide)) .nil (by decide)
    refine .wrapper (text := ("void ck_tile::kentry<1, " ++ name ++ "<" ++ parameters ++ ">>(" ++
      arguments).toList) (list := "1".toList ++ ',' :: last) ?_ ?_ separated
      (.size integer_one noInteger) launched nonempty
    · simpa using kept_text (text := "void ck_tile::kentry<1, ".toList) (by decide) kept
    · have whole := Signature.returnType returned (.parameters (after := arguments.toList)
        (.list wrapper list))
      simpa [last] using whole

theorem kernel_name_expected : KernelNameExpected := by
  unfold KernelNameExpected
  decide +kernel

theorem src_file_expected : SrcFileExpected := by
  unfold SrcFileExpected
  decide +kernel

/-! ### Unknown encodings -/

/-- A builtin type or a qualifier is skipped alone. -/
theorem skipArguments_letter {char : Char} (letter : char.isLower ∨ char ∈ "PROKV".toList)
    (fuel : ℕ) (outer : List Place) (rest : List Char) :
    skipArguments (fuel + 1) (.list :: outer) (char :: rest) =
      skipArguments fuel (.list :: outer) rest := by
  obtain ⟨place, part⟩ : ∃ place, ArgumentPart [char] place := by
    by_cases qualifier : char ∈ "PROKVru".toList
    · exact ⟨_, .qualifier qualifier⟩
    · simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at qualifier letter
      exact ⟨_, .letter (by tauto) ⟨by tauto, by tauto⟩⟩
  obtain ⟨_, _, same, other⟩ := part_first part
  cases same
  rw [skipArguments_step _ _ other, (skipToken_iff (char :: rest) rest place).mpr ⟨[char], part, rfl⟩,
    Option.bind_some]

theorem skipArguments_unknown {char : Char} (unknown : char ∉ "ELNIJPROKVDST".toList)
    (noDigit : char.isDigit = false) (upper : char.isLower = false) (outer : List Place)
    (rest : List Char) : ∀ (before : List Char),
      (∀ c ∈ before, c.isLower ∨ c ∈ "PROKV".toList) → ∀ (fuel : Nat),
        skipArguments fuel (.list :: outer) (before ++ char :: rest) = none
  | [], _, 0 => rfl
  | [], _, fuel + 1 => by
    simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at unknown
    have lower : char ≠ 'r' ∧ char ≠ 'u' := by
      refine ⟨?_, ?_⟩ <;> rintro rfl <;> exact absurd upper (by decide)
    rw [List.nil_append, skipArguments_step _ _ (by simp [unknown]),
      skipToken_other (by simp [unknown])]
    simp [noDigit, upper, unknown, lower, identifier, leadingNumber]
  | _ :: _, _, 0 => rfl
  | c :: before, plain, fuel + 1 => by
    rw [List.cons_append, skipArguments_letter (plain c (by simp))]
    exact skipArguments_unknown unknown noDigit upper outer rest before
      (fun other mem => plain other (by simp [mem])) fuel

theorem skipArguments_unknownD {char : Char} (unknown : char ∉ "FBUp".toList) (outer : List Place)
    (rest : List Char) (fuel : Nat) :
    skipArguments fuel (.list :: outer) ('D' :: char :: rest) = none := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at unknown
    have unread : skipToken ('D' :: char :: rest) = none := by
      unfold skipToken
      split <;> rename_i same <;> cases same <;> first | rfl | simp at unknown
    rw [skipArguments_step _ _ (by decide), unread, Option.bind_none]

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
theorem skipArguments_open {bracket : Char} (opens : bracket = 'N' ∨ bracket = 'I')
    {outer : List Place} {rest : List Char}
    (unread : ∀ fuel, skipArguments fuel (.list :: .list :: outer) rest = none) :
    ∀ fuel, skipArguments fuel (.list :: outer) (bracket :: rest) = none
  | 0 => rfl
  | fuel + 1 => by rcases opens with rfl | rfl <;> exact unread fuel

theorem digit_other {digit : Char} (isDigit : digit.isDigit = true) :
    digit ∉ "ELNIJPROKVDST".toList := by
  intro mem
  simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact absurd isDigit (by decide)

theorem skipArguments_name {digit : Char} (isDigit : digit.isDigit = true) {name : String}
    {outer : List Place} {rest after : List Char}
    (read : identifier (digit :: rest) = some (name, after))
    (unread : ∀ fuel, skipArguments fuel (.list :: outer) after = none) :
    ∀ fuel, skipArguments fuel (.list :: outer) (digit :: rest) = none
  | 0 => rfl
  | fuel + 1 => by
    have other : digit ∉ "ELNIJ".toList := fun mem => digit_other isDigit (by
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      tauto)
    have letter := digit_letter isDigit
    rw [skipArguments_step _ _ other, skipToken_other letter.1, letter.2.1, letter.2.2, read]
    simpa using unread fuel

theorem nestedName_step {digit : Char} {name : String}
    {first : Option String} {names : List String} {arguments rest after : List Char} {fuel : ℕ}
    (read : identifier (digit :: rest) = some (name, after)) :
    nestedName (fuel + 1) first names arguments (digit :: rest) =
      nestedName fuel first (names ++ [name]) [] after := by
  obtain ⟨text, written, same⟩ := (identifier_iff _ _ _).mp read
  rw [same, nestedName_identifier _ _ _ _ written]

theorem nestedName_name {digit : Char} {name : String}
    {first : Option String} {rest after : List Char}
    (read : identifier (digit :: rest) = some (name, after))
    (unread : ∀ fuel names arguments, nestedName fuel first names arguments after = none) :
    ∀ fuel names arguments, nestedName fuel first names arguments (digit :: rest) = none
  | 0, _, _ => rfl
  | fuel + 1, names, arguments => by rw [nestedName_step read, unread]

theorem nestedName_arguments {first : Option String} {rest : List Char}
    (unread : ∀ fuel, skipArguments fuel [.list] rest = none) :
    ∀ fuel names arguments, nestedName fuel first names arguments ('I' :: rest) = none
  | 0, _, _ => rfl
  | fuel + 1, names, arguments => by simp [nestedName, unread]

/-- The integer `1` before a wrapper's kernel changes nothing of what follows it. -/
theorem skipArguments_first {outer : List Place} {rest : List Char}
    (unread : ∀ fuel, skipArguments fuel (.list :: outer) rest = none) :
    ∀ fuel, skipArguments fuel (.list :: outer) ('L' :: 'i' :: '1' :: 'E' :: rest) = none
  | 0 | 1 | 2 | 3 => rfl
  | fuel + 4 => unread fuel

/-- An entry whose name stops at an unknown encoding is an error. -/
theorem rejected_of_nestedName {chars : List Char}
    (unread : ∀ fuel names arguments, nestedName fuel none names arguments chars = none) :
    (entryKernelName (.ofList ('_' :: 'Z' :: 'N' :: chars))).toOption = none := by
  have mangled : "_Z".toList.isPrefixOf ('_' :: 'Z' :: 'N' :: chars) = true := by simp
  simp only [entryKernelName, mangledKernelName?, String.toList_ofList, mangled, mangledKernel?,
    mangledName, unread, ite_true]
  rfl

theorem unknown_encoding_rejects : UnknownEncodingRejects := by
  refine ⟨fun before char rest plain unknown noDigit upper => ?_, fun char rest unknown => ?_,
    fun char rest unknown noDigit => ?_⟩
  · have unread (outer : List Place) (fuel : Nat) :=
      skipArguments_unknown unknown noDigit upper outer rest before plain fuel
    have inner (outer : List Place) : ∀ fuel, skipArguments fuel (.list :: outer)
        ('N' :: '2' :: 'n' :: 's' :: '3' :: 'b' :: 'a' :: 'r' :: 'I' :: (before ++ char :: rest)) =
          none :=
      skipArguments_open (.inl rfl) <| skipArguments_name (digit := '2') (by decide) (identifier_written '2' 'n' ['s'] _) <|
        skipArguments_name (digit := '3') (by decide) (identifier_written '3' 'b' ['a', 'r'] _) <| skipArguments_open (.inr rfl) fun fuel =>
          unread _ fuel
    have two (rest : List Char) := identifier_written '2' 'n' ['s'] rest
    have three (rest : List Char) := identifier_written '3' 'f' ['o', 'o'] rest
    refine ⟨?_, ?_, ?_⟩ <;> simp only [String.reduceToList, List.cons_append, List.nil_append] <;>
      refine rejected_of_nestedName ?_
    · exact nestedName_name (two _) <| nestedName_name (three _) <|
        nestedName_arguments fun fuel => unread _ fuel
    · exact nestedName_name (two _) <| nestedName_name (three _) <|
        nestedName_arguments (inner [])
    · exact nestedName_name (identifier_written '7' 'c' ['k', '_', 't', 'i', 'l', 'e'] _) <|
        nestedName_name (identifier_written '6' 'k' ['e', 'n', 't', 'r', 'y'] _) <|
          nestedName_arguments (skipArguments_first (inner []))
  · simp only [String.reduceToList, List.cons_append, List.nil_append]
    exact rejected_of_nestedName <|
      nestedName_name (identifier_written '2' 'n' ['s'] _) <|
        nestedName_name (identifier_written '3' 'f' ['o', 'o'] _) <|
          nestedName_arguments fun fuel => skipArguments_unknownD unknown [] rest fuel
  · simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at unknown
    simp only [String.reduceToList, List.cons_append, List.nil_append]
    have stop : identifier (char :: rest) = none := by simp [identifier, leadingNumber, noDigit]
    refine rejected_of_nestedName <|
      nestedName_name (identifier_written '2' 'n' ['s'] _) fun fuel names arguments => ?_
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
  change (classes.map _).findSome? _ = _
  induction classes with
  | nil => rfl
  | cons entry classes ih =>
    have name : stringField? (Json.mkObj [("kernel", .str entry.1), ("class", .str entry.2)])
        "kernel" = some entry.1 := rfl
    have given : stringField? (Json.mkObj [("kernel", .str entry.1), ("class", .str entry.2)])
        "class" = some entry.2 := rfl
    simp only [List.map_cons, List.findSome?_cons, name, given, List.lookup]
    by_cases same : symbol = entry.1
    · subst same
      simp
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

/-! ### Exactly what is read -/

theorem getNat_iff (json : Json) (n : ℕ) : json.getNat? = .ok n ↔ json = .num n := by
  constructor
  · intro read
    unfold Json.getNat? at read
    split at read
    · cases read; rfl
    · cases read
  · rintro rfl; rfl

theorem getInt_iff (json : Json) (k : ℤ) : json.getInt? = .ok k ↔ json = .num k := by
  constructor
  · intro read
    unfold Json.getInt? at read
    split at read
    · cases read; rfl
    · cases read
  · rintro rfl; rfl

theorem getBool_iff (json : Json) (flag : Bool) : json.getBool? = .ok flag ↔ json = .bool flag := by
  constructor
  · intro read
    unfold Json.getBool? at read
    split at read
    · cases read; rfl
    · cases read
  · rintro rfl; rfl

theorem bind_ok {ε α β : Type} (first : Except ε α) (next : α → Except ε β) (value : β) :
    first.bind next = .ok value ↔ ∃ middle, first = .ok middle ∧ next middle = .ok value := by
  cases first <;> simp [Except.bind]

theorem map_ok {ε α β : Type} (first : Except ε α) (next : α → β) (value : β) :
    first.map next = .ok value ↔ ∃ middle, first = .ok middle ∧ next middle = value := by
  cases first <;> simp [Except.map]

theorem lacks_error {json : Json} {field message : String}
    (missing : json.getObjVal? field = .error message) : Lacks json field := by
  intro value found
  rw [missing] at found
  cases found

theorem read_format_iff (target : Target) (json : Json) (format : Spec.Numerics.FloatFormat) :
    readFormat target json = .ok format ↔
      ∃ name, json = .str name ∧ (name, format) ∈ formatNames ++ sharedNames target := by
  constructor
  · intro read
    unfold readFormat at read
    split at read <;> cases read <;> refine ⟨_, rfl, ?_⟩ <;> cases target <;>
      simp [formatNames, sharedNames, Target.fp8, Target.bf8, Spec.Numerics.FloatFormat.e4m3fn,
        Spec.Numerics.FloatFormat.e4m3fnuz, Spec.Numerics.FloatFormat.e5m2, e5m2fnuz]
  · rintro ⟨name, rfl, named⟩
    have read := read_type_expected target _ _ (.float named)
    rw [readType] at read
    change (readFormat target (.str name)).map SrcType.float = _ at read
    rw [map_ok] at read
    obtain ⟨_, read, same⟩ := read
    cases same
    exact read

theorem read_width_iff (json : Json) (width : Width) :
    readWidth json = .ok width ↔ json = .num width.bits := by
  constructor
  · intro read
    change json.getNat?.bind _ = _ at read
    rw [bind_ok] at read
    obtain ⟨bits, number, read⟩ := read
    rw [getNat_iff] at number
    subst number
    split at read <;> cases read <;> rfl
  · rintro rfl
    cases width <;> rfl

theorem readType_pointer {target : Target} {json pointee : Json}
    (member : json.getObjVal? "pointer" = .ok pointee) :
    readType target json = (readType target pointee).map .pointer := by
  rw [readType]
  split
  · rename_i found
    rw [member] at found
    cases found
    rfl
  · rename_i missing
    rw [member] at missing
    cases missing

theorem lacks_ok {json value : Json} {field : String} (member : json.getObjVal? field = .ok value) :
    ¬Lacks json field := fun missing => missing _ member

theorem lacks_iff (json : Json) (field : String) :
    Lacks json field ↔ ∃ message, json.getObjVal? field = .error message := by
  constructor
  · intro missing
    cases found : json.getObjVal? field with
    | error message => exact ⟨message, rfl⟩
    | ok value => exact absurd found (missing value)
  · rintro ⟨_, missing⟩
    exact lacks_error missing

theorem readType_bool (target : Target) : readType target (.str "bool") = .ok .bool := by
  rw [readType]; rfl

theorem readType_float {target : Target} {json format : Json} (first : Lacks json "pointer")
    (member : json.getObjVal? "float" = .ok format) :
    readType target json = (readFormat target format).map .float := by
  have object : json ≠ .str "bool" := by rintro rfl; cases member
  obtain ⟨_, missing⟩ := (lacks_iff ..).mp first
  rw [readType]
  split
  · simp_all
  · split <;> simp_all

theorem readType_int {target : Target} {json int : Json} (first : Lacks json "pointer")
    (second : Lacks json "float") (member : json.getObjVal? "int" = .ok int) :
    readType target json = (do
      return .int (← readWidth (← int.getObjVal? "width"))
        (← (← int.getObjVal? "signed").getBool?)) := by
  have object : json ≠ .str "bool" := by rintro rfl; cases member
  obtain ⟨_, missing⟩ := (lacks_iff ..).mp first
  obtain ⟨_, noFloat⟩ := (lacks_iff ..).mp second
  rw [readType]
  split
  · simp_all
  · split <;> simp_all

theorem readType_none {target : Target} {json : Json} (object : json ≠ .str "bool")
    (first : Lacks json "pointer") (second : Lacks json "float") (third : Lacks json "int") :
    ∃ message, readType target json = .error message := by
  obtain ⟨_, missing⟩ := (lacks_iff ..).mp first
  obtain ⟨_, noFloat⟩ := (lacks_iff ..).mp second
  obtain ⟨_, noInt⟩ := (lacks_iff ..).mp third
  rw [readType]
  split
  · simp_all
  · split <;> simp_all

theorem read_type_sound (target : Target) (json : Json) (type : SrcType)
    (read : readType target json = .ok type) : ReadsType target json type := by
  cases pointer : json.getObjVal? "pointer" with
  | ok pointee =>
    rw [readType_pointer pointer, map_ok] at read
    obtain ⟨inner, read, rfl⟩ := read
    exact .pointer pointer (read_type_sound target pointee inner read)
  | error =>
    have first := lacks_error pointer
    cases float : json.getObjVal? "float" with
    | ok format =>
      rw [readType_float first float, map_ok] at read
      obtain ⟨_, read, rfl⟩ := read
      obtain ⟨name, rfl, named⟩ := (read_format_iff ..).mp read
      exact .float first float named
    | error =>
      have second := lacks_error float
      cases member : json.getObjVal? "int" with
      | ok int =>
        rw [readType_int first second member] at read
        simp only [bind, pure, Except.pure, bind_ok] at read
        obtain ⟨bits, wide, width, read, sign, signed, flag, isSigned, same⟩ := read
        cases same
        rw [read_width_iff] at read
        rw [getBool_iff] at isSigned
        subst read isSigned
        exact .int _ _ first second member wide signed
      | error =>
        by_cases object : json = .str "bool"
        · subst object
          rw [readType_bool] at read
          cases read
          exact .bool
        · obtain ⟨_, failed⟩ := readType_none (target := target) object first second (lacks_error member)
          rw [failed] at read
          cases read
termination_by sizeOf json
decreasing_by exact sizeOf_member pointer

theorem read_type_exact : ReadTypeExact := by
  intro target json type
  refine ⟨read_type_sound target json type, fun reads => ?_⟩
  induction reads with
  | bool => exact readType_bool target
  | pointer member _ read => rw [readType_pointer member, read]; rfl
  | float first member named =>
    rw [readType_float first member, (read_format_iff target _ _).mpr ⟨_, rfl, named⟩]
    rfl
  | int width signed first second member bits sign =>
    rw [readType_int first second member]
    simp only [bits, sign, bind, Except.bind, (read_width_iff _ _).mpr rfl]
    rfl

/-! #### Fields of descriptors -/

theorem getStr_iff (json : Json) (text : String) : json.getStr? = .ok text ↔ json = .str text := by
  constructor
  · intro read
    unfold Json.getStr? at read
    split at read
    · cases read; rfl
    · cases read
  · rintro rfl; rfl

theorem toOption_some {ε α : Type} (read : Except ε α) (value : α) : read.toOption = some value ↔ read = .ok value := by
  cases read <;> simp [Except.toOption]

theorem natMember_iff (json : Json) (member : String) (number : ℕ) :
    natMember? json member = some number ↔ json.getObjVal? member = .ok (.num number) := by
  unfold natMember?
  cases json.getObjVal? member with
  | error => simp
  | ok value => simp only [toOption_some, getNat_iff, Except.ok.injEq]

theorem in_ptx_iff (type : SrcType) : type.inPtx = true ↔ PtxWritten type := by
  induction type with
  | float format =>
    refine ⟨fun known => .float (of_decide_eq_true known), fun written => ?_⟩
    cases written with
    | float known => exact decide_eq_true known
  | int width signed => exact iff_of_true rfl (.int width signed)
  | bool => exact iff_of_true rfl .bool
  | pointer target known =>
    refine ⟨fun inPtx => .pointer (known.mp inPtx), fun written => ?_⟩
    cases written with
    | pointer written => exact known.mpr written

theorem has_argument_iff (descriptor : DescriptorField) :
    descriptor.hasArgument = true ↔ HasArgument descriptor.field descriptor.type := by
  obtain ⟨name, byteOffset, field, offset, type, argument⟩ := descriptor
  constructor
  · intro holds
    cases field <;> cases type <;> simp only [DescriptorField.hasArgument, Bool.false_eq_true] at holds
    · exact .base ((in_ptx_iff _).mp holds)
    all_goals first
      | exact .stride _ (bne_iff_ne.mp (Bool.and_eq_true _ _ ▸ holds).1) ((in_ptx_iff _).mp (Bool.and_eq_true _ _ ▸ holds).2)
      | exact .dim _ ((in_ptx_iff _).mp holds)
  · intro holds
    cases holds with
    | base known => exact (in_ptx_iff _).mpr known
    | stride k some_ known => exact (Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr some_, (in_ptx_iff _).mpr known⟩
    | dim k known => exact (in_ptx_iff _).mpr known

theorem read_field_iff (json : Json) (field : Ptx.Field) : readField json = some field ↔ ReadsField json field := by
  constructor
  · intro read
    unfold readField at read
    split at read
    · cases read; exact .base rfl
    · rename_i k member
      obtain ⟨number, is, rfl⟩ := Option.map_eq_some_iff.mp read
      rw [toOption_some, getNat_iff] at is
      subst is
      exact .dim number member
    · rename_i missing
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, natMember_iff, Option.some.injEq] at read
      obtain ⟨k, stride, bytes, elementBytes, rfl⟩ := read
      exact .stride k bytes (fun value member => missing value member) stride elementBytes
  · intro reads
    unfold readField
    cases reads with
    | base is => subst is; rfl
    | dim k member =>
      rw [member]
      split
      · cases member
      · simp_all [toOption_some, getNat_iff]
      · simp_all
    | stride k elementBytes first member bytes =>
      split
      · cases member
      · exact absurd ‹_› (first _)
      · simp [(natMember_iff ..).mpr member, (natMember_iff ..).mpr bytes]

theorem read_argument_iff (target : Target) (json : Json) (field : Ptx.Field) (type held : SrcType) :
    readArgument target json field type = some held ↔ ArgumentType target json field type held := by
  have count (other : field ≠ .base) : (match json.getObjVal? "kernargType" with
      | .error _ => some type.counted
      | .ok given => match readType target given with
        | .ok (.int width signed) => some (.int width signed)
        | _ => none) = some held ↔ ArgumentType target json field type held := by
    constructor
    · intro read
      split at read
      · cases read
        cases type with
        | int width signed => exact .integer other (lacks_error ‹_›) width signed
        | _ => exact .other other (lacks_error ‹_›) (by simp)
      · split at read <;> cases read
        exact .given other ‹_› _ _ ((read_type_exact ..).mp ‹_›)
    · intro argument
      cases argument with
      | base => exact absurd rfl other
      | given _ member width signed reads => rw [member]; simp only [(read_type_exact ..).mpr reads]
      | integer _ own =>
        obtain ⟨_, missing⟩ := (lacks_iff ..).mp own
        rw [missing]; rfl
      | other _ own none_ =>
        obtain ⟨_, missing⟩ := (lacks_iff ..).mp own
        rw [missing]
        cases type with
        | int width signed => exact absurd rfl (none_ width signed)
        | _ => rfl
  cases field with
  | base =>
    unfold readArgument
    constructor
    · intro read
      cases member : json.getObjVal? "kernargType" with
      | error => rw [member] at read; cases read; exact .base _ (lacks_error member)
      | ok => rw [member] at read; cases read
    · intro argument
      cases argument with
      | base _ own =>
        obtain ⟨_, missing⟩ := (lacks_iff ..).mp own
        rw [missing]
      | given other => exact absurd rfl other
      | integer other => exact absurd rfl other
      | other other => exact absurd rfl other
  | stride k elementBytes =>
    rw [← count (by simp)]; unfold readArgument; cases json.getObjVal? "kernargType" <;> rfl
  | dim k =>
    rw [← count (by simp)]; unfold readArgument; cases json.getObjVal? "kernargType" <;> rfl

theorem read_descriptor_iff (target : Target) (json : Json) (descriptor : DescriptorField) :
    readDescriptor target json = some descriptor ↔ ReadsDescriptor target json descriptor := by
  unfold readDescriptor
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, toOption_some, natMember_iff, getStr_iff, read_field_iff,
    read_type_exact target, read_argument_iff, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨map, mapped, _, param, name, rfl, byteOffset, place, field, written, named, readsField, offset, argument,
      type, typed, kind, readsType, held, isHeld, holds, rfl⟩
    exact ⟨⟨map, mapped, param, place⟩, ⟨field, written, readsField⟩, argument, ⟨type, typed, readsType⟩,
      (has_argument_iff _).mp holds, isHeld⟩
  · rintro ⟨⟨map, mapped, param, place⟩, ⟨field, written, readsField⟩, argument, ⟨type, typed, readsType⟩, holds, isHeld⟩
    exact ⟨map, mapped, _, param, _, rfl, _, place, field, written, _, readsField, _, argument, type, typed, _, readsType,
      _, isHeld, (has_argument_iff _).mpr holds, rfl⟩

/-- Every type of a PTX binding file has a width. -/
theorem written_width {type : SrcType} (written : PtxWritten type) : ∃ width, type.width? = some width := by
  cases written with
  | float known =>
    simp only [ptxFormats, List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

theorem read_var_exact : ReadVarExact := by
  intro target json var
  constructor
  · intro read
    unfold readVar at read
    split at read
    · rename_i member
      simp only [bind, pure, Except.pure, bind_ok] at read
      obtain ⟨value, number, same⟩ := read
      cases same
      rw [getInt_iff] at number
      subst number
      exact .compileTime _ member
    · rename_i member first
      cases read
      exact .compileTimeReal _ _ first member
    · rename_i member first second
      cases read
      exact .compileTimeString _ first second member
    · rename_i first second third
      split at read <;> cases read
      exact .tensorMap first second third ((read_descriptor_iff ..).mp ‹_›)
    · rename_i member first second third fourth
      simp only [bind, pure, Except.pure, bind_ok] at read
      obtain ⟨offset, number, written, typed, type, read, same⟩ := read
      cases same
      rw [getNat_iff] at number
      subst number
      exact .kernarg _ first second third fourth member typed
        ((read_type_exact target written type).mp read)
    · cases read
  · intro reads
    unfold readVar
    cases reads with
    | compileTime value member => rw [member]; rfl
    | compileTimeReal mantissa exponent first member =>
      rw [member]
      split <;> simp_all [Lacks]
      subst_vars
      rfl
    | compileTimeString name first second member =>
      rw [member]
      split <;> simp_all [Lacks]
    | @tensorMap descriptor first second third read =>
      obtain ⟨map, member, _⟩ := read.map
      rw [member, (read_descriptor_iff ..).mpr read]
      split <;> simp_all [Lacks, DescriptorField.var]
    | @kernarg written type offset first second third fourth member typed read =>
      rw [member]
      have read := (read_type_exact target written type).mpr read
      split <;> simp_all [Lacks]
      subst_vars
      simp only [bind, Except.bind, (getNat_iff _ _).mpr rfl, read]
      rfl

theorem tensor_map_named : TensorMapNamed := by
  intro target args name map
  have none_ : readDescriptor target (.mkObj [("tensorMap", map)]) = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro descriptor read
    obtain ⟨_, member, _⟩ := ((read_descriptor_iff ..).mp read).field
    cases member
  have read : readVar target (.mkObj [("tensorMap", map)]) = .error "a field of a tensor map without an AMDGPU argument" := by
    change (match readDescriptor target (.mkObj [("tensorMap", map)]) with
      | some descriptor => .ok descriptor.var
      | none => .error "a field of a tensor map without an AMDGPU argument" : Except String SrcVar) = _
    rw [none_]
  unfold readEntry
  rw [read]
  simp [toString, String.append_assoc]

theorem fits_iff (args : List Launch.Arg) (var : SrcVar) : var.fits args = true ↔ LiesIn args var := by
  cases var with
  | kernarg offset type =>
    rw [fits_expected.1, LiesIn, ← width_expected.1]
    cases type.width? <;> simp
  | _ => exact iff_of_true rfl trivial

theorem read_entry_exact : ReadEntryExact := by
  intro target args name json read
  have value : read = match readVar target json with
      | .error message => .error (name ++ ": " ++ message)
      | .ok var => if var.fits args then .ok (name, var)
        else .error (name ++ ": outside the kernel arguments of the code object") := by
    change readEntry target args (name, json) = _
    unfold readEntry
    cases readVar target json with
    | error message => simp [toString]
    | ok var => simp [toString]
  refine ⟨fun bound => ?_, fun message failed => ?_, fun reason failed => ?_,
    fun var reads outside => ?_⟩
  · rw [value]
    obtain ⟨boundName, var⟩ := bound
    simp only [← read_var_exact target json var, ← fits_iff]
    cases found : readVar target json with
    | error => simp
    | ok other =>
      simp only [Except.ok.injEq]
      split <;> simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_iff]
      · constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, by assumption⟩
        · rintro ⟨rfl, rfl, -⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨-, rfl, fits⟩; contradiction
  · rw [value] at failed
    split at failed
    · cases failed; exact ⟨_, rfl⟩
    · split at failed <;> cases failed
      exact ⟨"outside the kernel arguments of the code object", by simp [String.append_assoc]⟩
  · rw [value, failed]
  · rw [value, (read_var_exact target json var).mpr reads]
    exact ite_eq_right (by rwa [fits_iff])

theorem find_first {α : Type} (keep : α → Bool) (list : List α) (one : α) :
    list.find? keep = some one ↔ ∃ before after, list = before ++ one :: after ∧ keep one = true ∧
      ∀ other ∈ before, ¬keep other = true := by
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨kept, before, after, rfl, others⟩
    exact ⟨before, after, rfl, kept, fun other mem => by simpa using others other mem⟩
  · rintro ⟨before, after, rfl, kept, others⟩
    exact ⟨kept, before, after, rfl, fun other mem => by simpa using others other mem⟩

theorem kernelEntry_single {json : Json}
    (other : ∀ entries, json.getObjVal? "kernels" ≠ .ok (.arr entries)) (kernel : Option String) :
    kernelEntry json kernel = match kernel, textAt json "kernel" with
      | some name, some own => if own = name then .ok json
        else .error s!"a file of kernel {own} and none of {name}"
      | _, _ => .ok json := by
  unfold kernelEntry
  simp only [show stringField? json "kernel" = textAt json "kernel" from rfl]
  cases found : json.getObjVal? "kernels" with
  | error => cases kernel <;> cases textAt json "kernel" <;> rfl
  | ok value =>
    cases value with
    | arr entries => exact absurd found (other entries)
    | _ => cases kernel <;> cases textAt json "kernel" <;> rfl

theorem kernel_entry_iff (json : Json) (kernel : Option String) (entry : Json) :
    kernelEntry json kernel = .ok entry ↔ EntryOf json kernel entry := by
  have named (entry : Json) (name : String) : (stringField? entry "kernel" == some name) = true ↔
      textAt entry "kernel" = some name := by
    rw [beq_iff_eq]; rfl
  have single (other : ∀ entries, json.getObjVal? "kernels" ≠ .ok (.arr entries)) :
      kernelEntry json kernel = .ok entry ↔ EntryOf json kernel entry := by
    have only : EntryOf json kernel entry ↔ entry = json ∧
        ∀ given own, kernel = some given → textAt json "kernel" = some own → own = given := by
      constructor
      · intro given
        cases given with
        | file _ agrees => exact ⟨rfl, agrees⟩
        | listed several => exact absurd several (other _)
      · rintro ⟨rfl, agrees⟩; exact .file other agrees
    rw [only, kernelEntry_single other]
    cases kernel with
    | none => exact ⟨fun same => by cases same; exact ⟨rfl, fun _ _ none => by cases none⟩, by
        rintro ⟨rfl, -⟩; rfl⟩
    | some name =>
      cases textAt json "kernel" with
      | none => exact ⟨fun same => by cases same; exact ⟨rfl, fun _ _ _ none => by cases none⟩, by
          rintro ⟨rfl, -⟩; rfl⟩
      | some own =>
        by_cases agrees : own = name
        · simp only [agrees, ite_true, Except.ok.injEq]
          exact ⟨fun same => ⟨same.symm, by rintro _ _ ⟨⟩ ⟨⟩; rfl⟩, fun same => same.1.symm⟩
        · simp only [agrees, ite_false, reduceCtorEq, false_iff]
          exact fun same => agrees (same.2 _ _ rfl rfl)
  cases several : json.getObjVal? "kernels" with
  | error => exact single (by simp [several])
  | ok value =>
    cases value with
    | arr entries =>
      cases kernel with
      | none =>
        refine iff_of_false (by simp [kernelEntry, several]) fun given => ?_
        cases given with
        | file other => exact other _ several
      | some name =>
        trans entries.toList.find? (fun entry => stringField? entry "kernel" == some name) = some entry
        · unfold kernelEntry
          rw [several]
          simp only
          cases entries.toList.find? fun entry => stringField? entry "kernel" == some name <;> simp
        · rw [find_first]
          constructor
          · rintro ⟨before, after, place, kept, others⟩
            exact .listed several place ((named _ _).mp kept) fun other mem same =>
              others other mem ((named _ _).mpr same)
          · intro given
            cases given with
            | file other => exact absurd several (other _)
            | listed other place kept first =>
              rw [several] at other
              cases other
              exact ⟨_, _, place, (named _ _).mpr kept, fun other mem same =>
                first other mem ((named _ _).mp same)⟩
    | _ => exact single (by simp [several])

theorem mapM_ok_iff {α β ε : Type} (read : α → Except ε β) : ∀ (list : List α) (values : List β),
    list.mapM read = .ok values ↔ List.Forall₂ (fun source value => read source = .ok value) list values
  | [], values => by
    cases values <;> simp [List.mapM_nil, pure, Except.pure]
  | source :: rest, values => by
    rw [List.mapM_cons]
    simp only [bind, pure, Except.pure, bind_ok, mapM_ok_iff read rest]
    constructor
    · rintro ⟨value, first, later, others, same⟩
      cases same
      exact .cons first others
    · intro all
      cases all with
      | cons first others => exact ⟨_, first, _, others, rfl⟩

theorem mapM_error {α β ε : Type} (read : α → Except ε β) : ∀ (list : List α) (message : ε),
    list.mapM read = .error message → ∃ source ∈ list, read source = .error message
  | [], message, failed => by cases failed
  | source :: rest, message, failed => by
    rw [List.mapM_cons] at failed
    cases first : read source with
    | error other =>
      rw [first] at failed
      cases failed
      exact ⟨source, by simp, first⟩
    | ok value =>
      cases later : rest.mapM read with
      | error other =>
        rw [first, later] at failed
        cases failed
        obtain ⟨bad, listed, reason⟩ := mapM_error read rest _ later
        exact ⟨bad, List.mem_cons_of_mem _ listed, reason⟩
      | ok values => rw [first, later] at failed; cases failed

theorem descriptor_iff (target : Target) (json : Json) (descriptor : DescriptorField) :
    descriptorOf target json = some descriptor ↔ IsDescriptor target json descriptor := by
  unfold descriptorOf IsDescriptor
  constructor
  · intro is
    split at is
    · rename_i offset type read
      have reads := (read_descriptor_iff ..).mp is
      refine ⟨reads, ?_⟩
      cases (read_var_exact target json _).mp read with
      | tensorMap first second third other =>
        have same := (read_descriptor_iff ..).mpr other
        rw [is] at same
        cases same
        exact .tensorMap first second third other
      | kernarg _ _ _ _ fourth =>
        obtain ⟨map, member, _⟩ := reads.map
        exact absurd member (fourth map)
    · cases is
  · rintro ⟨reads, read⟩
    rw [(read_var_exact ..).mpr read]
    exact (read_descriptor_iff ..).mpr reads

theorem covers_iff (offset : ℕ) (type : SrcType) (address : ℕ) :
    Covers (.kernarg offset type) address ↔
      ∃ width, type.width? = some width ∧ offset ≤ address ∧ address < offset + width.bytes := by
  rw [Covers, ← width_expected.1]
  cases type.width? <;> simp

theorem overlaps_iff (first second : SrcVar) :
    first.overlaps second = true ↔ ∃ address, Covers first address ∧ Covers second address := by
  cases first with
  | kernarg offset type =>
    cases second with
    | kernarg other kind =>
      simp only [covers_iff, SrcVar.overlaps]
      cases type.width? with
      | none => simp
      | some width =>
        cases kind.width? with
        | none => simp
        | some wide =>
          have some_ (width : Width) : 0 < width.bytes := by cases width <;> decide
          simp only [decide_eq_true_eq, Option.some.injEq, exists_eq_left']
          constructor
          · rintro ⟨before, after⟩
            have := some_ width
            have := some_ wide
            exact ⟨max offset other, by omega, by omega⟩
          · rintro ⟨address, first, second⟩; omega
    | _ => simp [SrcVar.overlaps, Covers]
  | _ => simp [SrcVar.overlaps, Covers]

theorem agrees_iff (one other : DescriptorField) : one.agrees other = true ↔ Together one other := by
  simp only [DescriptorField.agrees, decide_eq_true_eq, overlaps_iff]
  constructor
  · rintro ⟨own, shared⟩
    exact ⟨fun same => (own same).1, fun same => (own same).2, fun address first second => shared ⟨address, first, second⟩⟩
  · rintro ⟨base, typed, shared⟩
    exact ⟨fun same => ⟨base same, typed same⟩, fun ⟨address, first, second⟩ => shared address first second⟩

/-- The arguments of the entries fit together. -/
theorem no_clash_iff (target : Target) (written : List (String × Json)) :
    (written.find? fun entry => written.any fun other => clashes target entry.2 other.2) = none ↔ OneArgument target written := by
  simp only [List.find?_eq_none, List.any_eq_true, not_exists, not_and, OneArgument]
  refine forall₂_congr fun first _ => forall₂_congr fun second _ => ?_
  simp only [← descriptor_iff, ← read_var_exact target, ← agrees_iff]
  unfold clashes
  cases descriptorOf target first.2 with
  | none => simp
  | some one =>
    simp only [Option.some.injEq, forall_eq']
    cases isOther : descriptorOf target second.2 with
    | some other =>
      have map := ((descriptor_iff ..).mp isOther).1.map
      have held (lacks : Lacks second.2 "tensorMap") : False := by
        obtain ⟨map, member, _⟩ := map
        exact lacks map member
      simp only [Bool.not_eq_true', Bool.not_eq_false, Option.some.injEq, forall_eq']
      exact ⟨fun agrees => ⟨agrees, fun _ _ lacks => (held lacks).elim⟩, fun both => both.1⟩
    | none =>
      simp only [reduceCtorEq, false_implies, implies_true, true_and]
      cases read : readVar target second.2 with
      | error => simp
      | ok var =>
        simp only [overlaps_iff, not_exists, not_and, Except.ok.injEq]
        constructor
        · rintro apart offset type _ rfl; exact apart
        · intro apart address first second
          cases var with
          | kernarg offset type =>
            refine apart offset type ?_ rfl address first second
            cases (read_var_exact ..).mp read with
            | tensorMap noTime noReal noName reads =>
              rw [(descriptor_iff ..).mpr ⟨reads, .tensorMap noTime noReal noName reads⟩] at isOther
              cases isOther
            | kernarg _ _ _ _ lacks => exact lacks
          | _ => exact second

theorem read_vars_iff {target : Target} {args : List Launch.Arg} {entry : Json} {written : Std.TreeMap.Raw String Json}
    (object : entry.getObjVal? "vars" = .ok (.obj written)) (vars : List (String × SrcVar)) :
    readVars target args entry = .ok vars ↔
      written.toList.mapM (readEntry target args) = .ok vars ∧ OneArgument target written.toList := by
  rw [← no_clash_iff]
  unfold readVars
  rw [object]
  simp only [bind, Except.bind]
  cases written.toList.mapM (readEntry target args) with
  | error => simp
  | ok =>
    simp only
    split
    · rename_i found
      simp [found]
    · rename_i found
      simp only [found, and_true]

theorem read_cluster_iff (json : Json) (cluster : List (String × SrcVar)) :
    readCluster json = .ok cluster ↔ ClusterOf json cluster := by
  constructor
  · intro read
    unfold readCluster at read
    split at read
    · cases read; exact .none (lacks_error ‹_›)
    · rename_i extents member
      split at read <;> cases read
      rename_i x y z alongX alongY alongZ
      rw [natMember_iff] at alongX alongY alongZ
      exact .given member ⟨alongX, alongY, alongZ⟩ ⟨x.succ_pos, y.succ_pos, z.succ_pos⟩
  · intro given
    unfold readCluster
    cases given with
    | none lacks =>
      obtain ⟨_, missing⟩ := (lacks_iff ..).mp lacks
      rw [missing]
    | @given extents x y z member along positive =>
      obtain ⟨alongX, alongY, alongZ⟩ := along
      rw [← natMember_iff] at alongX alongY alongZ
      obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.1.ne'
      obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.2.1.ne'
      obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.2.2.ne'
      simp only [member, alongX, alongY, alongZ]

theorem binding_file_exact : BindingFileExact := by
  intro target args json kernel
  refine ⟨fun binding => ?_, fun names => ?_, fun entry written message given object failed => ?_⟩
  · unfold Binding.ofJson
    simp only [bind, pure, Except.pure, bind_ok, kernel_entry_iff, read_cluster_iff]
    constructor
    · rintro ⟨entry, given, vars, read, cluster, extents, same⟩
      cases same
      obtain ⟨written, object, _⟩ := readVars_entries read
      rw [read_vars_iff object, mapM_ok_iff] at read
      refine ⟨entry, written, vars, given, object, read.1.imp fun source bound found => ?_, read.2, cluster, extents,
        funext (bound_names_expected _)⟩
      exact ((read_entry_exact target args source.1 source.2).1 bound).mp found
    · rintro ⟨entry, written, vars, given, object, read, one, cluster, extents, rfl⟩
      refine ⟨entry, given, vars, ?_, cluster, extents, congrArg _ (funext (bound_names_expected _))⟩
      rw [read_vars_iff object, mapM_ok_iff]
      exact ⟨read.imp fun source bound found => ((read_entry_exact target args source.1 source.2).1 bound).mpr found, one⟩
  · unfold Binding.namesOfFile
    simp only [bind, pure, Except.pure, bind_ok, kernel_entry_iff]
    constructor
    · rintro ⟨entry, given, read⟩
      split at read
      · cases read; exact ⟨entry, _, given, ‹_›, rfl⟩
      · cases read
    · rintro ⟨entry, written, given, object, rfl⟩
      exact ⟨entry, given, by rw [object]⟩
  · unfold Binding.ofJson at failed
    rw [(kernel_entry_iff ..).mpr given] at failed
    change (readVars target args entry).bind _ = _ at failed
    cases vars : readVars target args entry with
    | ok bound =>
      rw [vars] at failed
      change (readCluster entry).bind _ = _ at failed
      unfold readCluster at failed
      split at failed
      · cases failed
      · split at failed <;> cases failed
        exact ⟨"clusterDim", by simp, "not three positive numbers of workgroups", rfl⟩
    | error other =>
      rw [vars] at failed
      cases failed
      unfold readVars at vars
      rw [object] at vars
      simp only [bind, Except.bind] at vars
      have listed (source : String × Json) (member : source ∈ written.toList) :
          source.1 ∈ "clusterDim" :: written.toList.map Prod.fst :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem member)
      cases read : written.toList.mapM (readEntry target args) with
      | error reason =>
        rw [read] at vars
        cases vars
        obtain ⟨source, member, reason⟩ := mapM_error _ _ _ read
        exact ⟨source.1, listed source member, (read_entry_exact target args source.1 source.2).2.1 _ reason⟩
      | ok =>
        rw [read] at vars
        simp only at vars
        split at vars <;> cases vars
        rename_i source found
        exact ⟨source.1, listed source (List.mem_of_find?_eq_some found), "a field of a tensor map with two arguments or with bytes of another variable",
          by simp [toString, String.append_assoc]⟩

theorem textAt_eq (json : Json) (field : String) : stringField? json field = textAt json field := rfl

theorem kernelClass_eq (binding : Json) (symbol : String) :
    kernelClass? binding symbol = classGiven binding symbol := by
  unfold kernelClass? classGiven listAt
  split <;> simp_all [textAt_eq]

theorem mapM_toOption {α β : Type} (read : α → Except String β) (given : α → Option β)
    (same : ∀ source, (read source).toOption = given source) :
    ∀ list : List α, (list.mapM read).toOption = list.mapM given
  | [] => rfl
  | source :: rest => by
    rw [List.mapM_cons, List.mapM_cons, ← same, ← mapM_toOption read given same rest]
    cases read source with
    | error => rfl
    | ok => cases rest.mapM read <;> rfl

theorem listed_kernel_eq (file : Option String) (entry : Json) :
    (readKernelName file entry).toOption =
      (listedKernel entry).map fun kernel => (kernel.1, { srcName := kernel.2, file }) := by
  unfold readKernelName listedKernel textAt
  cases entry.getObjVal? "name" with
  | error => rfl
  | ok name =>
    cases entry.getObjVal? "demangled" with
    | error => cases name <;> rfl
    | ok demangled =>
      cases name <;> cases demangled <;> try rfl
      rename_i symbol listed
      change ((entryKernelName listed).bind _).toOption = ((entryKernelName listed).toOption.map _).map _
      cases entryKernelName listed <;> rfl

theorem mapM_map_option {α β γ : Type} (read : α → Option β) (next : β → γ) :
    ∀ list : List α, list.mapM (fun source => (read source).map next) =
      (list.mapM read).map (List.map next)
  | [] => rfl
  | source :: rest => by
    rw [List.mapM_cons, List.mapM_cons, mapM_map_option read next rest]
    cases read source with
    | none => rfl
    | some => cases rest.mapM read <;> rfl

theorem lookup_map_second {β γ : Type} (next : β → γ) (key : String) : ∀ pairs : List (String × β),
    (pairs.map fun pair => (pair.1, next pair.2)).lookup key = (pairs.lookup key).map next
  | [] => rfl
  | pair :: rest => by
    simp only [List.map_cons, List.lookup]
    split
    · rfl
    · exact lookup_map_second next key rest

theorem name_binding_exact : NameBindingExact := by
  intro json binding symbol file
  have strings (entries : List Json) : (entries.mapM Json.getStr?).toOption =
      entries.mapM listedSymbol :=
    mapM_toOption _ _ (fun entry => by cases entry <;> rfl) entries
  unfold namedIn NameBinding.ofJson
  simp only [textAt_eq, kernelClass_eq]
  change Option.map _ (Except.toOption (match json.getObjVal? "kernels", textAt json "class",
    textAt json "kernel" with | _, _, _ => _)) = _
  cases list : json.getObjVal? "kernels" with
  | error =>
    have none : listAt json "kernels" = none := by simp [listAt, list]
    rw [none]
    cases textAt json "class" <;> cases textAt json "kernel" <;> rfl
  | ok value =>
    cases value with
    | arr entries =>
      have some : listAt json "kernels" = some entries.toList := by simp [listAt, list]
      rw [some]
      cases textAt json "class" with
      | some className =>
        change Option.map _ (((entries.toList.mapM Json.getStr?).bind _).toOption) =
          Option.map _ (entries.toList.mapM listedSymbol)
        rw [← strings]
        cases entries.toList.mapM Json.getStr? with
        | error => rfl
        | ok symbols =>
          simp only [Except.bind, Except.toOption, pure, Except.pure, Option.map_some,
            Option.some.injEq, List.contains_iff_mem]
          split <;> rfl
      | none =>
        change Option.map _ (((entries.toList.mapM (readKernelName file)).bind _).toOption) =
          Option.map _ (entries.toList.mapM listedKernel)
        have read := mapM_toOption _ _ (listed_kernel_eq file) entries.toList
        rw [mapM_map_option listedKernel
          (fun kernel : String × String => (kernel.1, ({ srcName := kernel.2, file } : SrcKernel)))] at read
        cases found : entries.toList.mapM (readKernelName file) with
        | error =>
          rw [found] at read
          cases kernels : entries.toList.mapM listedKernel with
          | none => rfl
          | some => rw [kernels] at read; cases read
        | ok pairs =>
          rw [found] at read
          cases kernels : entries.toList.mapM listedKernel with
          | none => rw [kernels] at read; cases read
          | some kernels' =>
            rw [kernels] at read
            obtain rfl := Option.some.inj read
            simp only [Except.bind, Except.toOption, pure, Except.pure, Option.map_some,
              lookup_map_second (fun source => ({ srcName := source, file } : SrcKernel)),
              Option.map_map]
            rfl
    | _ =>
      have none : listAt json "kernels" = none := by simp [listAt, list]
      rw [none]
      cases textAt json "class" <;> cases textAt json "kernel" <;> rfl

theorem nestedName_substitution {char : Char} (other : char ≠ '_') (rest : List Char)
    (first : Option String) :
    ∀ fuel names arguments, nestedName fuel first names arguments ('S' :: char :: rest) = none
  | 0, _, _ => rfl
  | fuel + 1, names, arguments => by
    have stop : identifier ('S' :: char :: rest) = none := by
      simp [identifier, leadingNumber, show 'S'.isDigit = false by decide]
    simp only [nestedName]
    split <;> simp_all

/-- What a wrapper's symbol names, for any template arguments. -/
theorem wrapper_name {arguments : List Char} (inside : Inside .list arguments) (after : List Char) :
    mangledName none ("N7ck_tile6kentryI".toList ++ (arguments ++ 'E' :: after)) =
      some (["ck_tile", "kentry"], arguments, after) := by
  have first : SourceName "7ck_tile".toList "ck_tile" :=
    ⟨['7'], rfl, ⟨by simp, by decide⟩, by decide, ⟨'c', "k_tile".toList, rfl, by decide⟩⟩
  have second : SourceName "6kentry".toList "kentry" :=
    ⟨['6'], rfl, ⟨by simp, by decide⟩, by decide, ⟨'k', "entry".toList, rfl, by decide⟩⟩
  refine (mangledName_iff ..).mpr ⟨_, .nested (.list (.name (.name .nil first) second) ?_ inside) ?_, ?_⟩ <;>
    simp

/-- A wrapper whose launched class has no name launches nothing. -/
theorem wrapper_rejects {arguments launched : List Char} (inside : Inside .list arguments)
    (integer : afterInteger arguments = some launched) (noClass : ∀ rest, arguments ≠ 'N' :: rest)
    (unnamed : mangledName (some "ck_tile") launched = none) (after : List Char) :
    (entryKernelName (.ofList ("_ZN7ck_tile6kentryI".toList ++ (arguments ++ 'E' :: after)))).toOption =
      none := by
  have mangled : "_Z".toList.isPrefixOf ("_ZN7ck_tile6kentryI".toList ++ (arguments ++ 'E' :: after)) =
      true := by simp
  have joined : joinNames ["ck_tile", "kentry"] = some "ck_tile::kentry" := by decide +kernel
  have architecture : afterArchitecture (some "ck_tile") arguments = some arguments := by
    unfold afterArchitecture
    split
    · exact absurd rfl (noClass _)
    · rfl
  have name := wrapper_name inside after
  have unread : mangledKernel? ("_ZN7ck_tile6kentryI".toList ++ (arguments ++ 'E' :: after)) = none := by
    simp only [String.reduceToList, List.cons_append, List.nil_append] at name ⊢
    simp only [mangledKernel?, name, Option.bind_eq_bind, Option.bind_some, joined,
      (mangledWraps_iff _).mpr rfl, ite_true, launchedNames, List.head?_cons, architecture, integer,
      unnamed, Option.bind_none]
    cases argumentsRead after <;> rfl
  simp only [entryKernelName, mangledKernelName?, String.toList_ofList, mangled, unread, ite_true]
  rfl

theorem substitution_rejects : SubstitutionRejects := by
  refine ⟨fun char rest other => ⟨?_, ?_⟩, fun number given digits => ?_⟩
  · simp only [String.reduceToList, List.cons_append, List.nil_append]
    exact rejected_of_nestedName (nestedName_substitution other rest none)
  · simp only [String.reduceToList, List.cons_append, List.nil_append]
    exact rejected_of_nestedName <|
      nestedName_name (identifier_written '2' 'n' ['s'] _)
        (nestedName_substitution other rest none)
  · obtain ⟨char, rest, rfl⟩ := List.exists_cons_of_ne_nil given
    have noMark : char ≠ '_' := by
      rintro rfl
      exact absurd (digits '_' (by simp)) (by decide)
    have name : SourceName "3bar".toList "bar" :=
      ⟨['3'], rfl, ⟨by simp, by decide⟩, by decide, ⟨'b', "ar".toList, rfl, by decide⟩⟩
    have class_ : Inside .list ('S' :: (char :: rest ++ ['_']) ++ ("3bar".toList ++ ['E'])) :=
      .part (.substitution digits) (.part (.name name) .close)
    have size : Inside .type ['i', '1', 'E'] :=
      .type (text := ['i']) (.letter (by decide) (by decide)) <|
        .character (.inr rfl) (.inl (by decide)) (.closeLiteral (.inr rfl))
    have inside := Inside.literal size (.bracket (opening := 'N') (by decide) class_ .close)
    have rejected := wrapper_rejects inside
      (launched := 'N' :: ('S' :: (char :: rest ++ ['_']) ++ ("3bar".toList ++ ['E']) ++ ['E'])) rfl
      (by simp) (nestedName_substitution noMark _ _ _ _ _) "vv".toList
    simpa using rejected

/-! ### Launched symbols -/

theorem bindingName_eq (json : Json) (symbol : String) :
    bindingName json symbol = nameInBinding json symbol := by
  simp only [bindingName, nameInBinding, listAt, textAt_eq]
  cases json.getObjVal? "kernels" with
  | error => cases textAt json "kernel" <;> rfl
  | ok value => cases value <;> cases textAt json "kernel" <;> rfl

theorem launch_binding_exact : LaunchBindingExact := by
  intro target args json bindingJson symbol kernel binding
  unfold Binding.ofLaunch namedIn
  rw [bindingName_eq]
  cases NameBinding.ofJson json bindingJson with
  | error => simp [bind, Except.bind, Except.toOption]
  | ok names =>
    simp only [bind, Except.bind, Except.toOption, Option.map_some, Option.some.injEq]
    cases names symbol with
    | none => simp
    | some found =>
      obtain ⟨foundName, foundFile⟩ := found
      obtain ⟨srcName, file⟩ := kernel
      cases Binding.ofJson target args bindingJson (some (nameInBinding json symbol)) with
      | error => simp
      | ok => simp [pure, Except.pure, and_assoc]

theorem triton_launch_expected : TritonLaunchExpected := by
  refine ⟨fun target args name path symbol method vars => ?_, fun target => ?_⟩
  · intro file binding ofMethod
    have named (json : Json) : Binding.ofLaunch target args file json symbol =
        (Binding.ofJson target args json (some name)).map fun binding =>
          ({ srcName := (stringField? json "qualname").getD name, file := srcFile path }, binding) := by
      change (Binding.ofJson target args json (some name)).bind _ = _
      cases Binding.ofJson target args json (some name) <;> rfl
    have own := single_file_expected target args name vars
    refine ⟨?_, ?_, fun other => ?_, fun other different => ?_⟩
    · rw [named, ← own.1]; rfl
    · rw [named]
      have same : Binding.ofJson target args ofMethod (some name) =
          Binding.ofJson target args binding := by
        unfold Binding.ofJson
        have read : kernelEntry ofMethod (some name) = .ok ofMethod := ite_eq_left rfl
        rw [read]
        rfl
      rw [same]
      rfl
    · exact (own.2.2.2 symbol other).1
    · rw [named]
      have missing := ((single_file_expected target args other vars).2.2.2 name different.symm).1
      cases read : Binding.ofJson target args (.mkObj [("kernel", .str other), ("vars", vars)])
          (some name) with
      | error => rfl
      | ok => rw [read] at missing; cases missing
  · cases target <;> decide +kernel

theorem listed_launch_expected : ListedLaunchExpected := by
  intro target
  cases target <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end AMDGPU.Lowering.Contract
