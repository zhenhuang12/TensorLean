import AMDGPU.Lowering.Contract.BindingSpec
import Mathlib.Tactic.SplitIfs

/-! The readers of kernel names against the grammar of `BindingSpec`: each reads a text exactly where
the grammar has it, and leaves what follows. -/

namespace AMDGPU.Lowering.Contract

/-! ### Brackets -/

theorem awaited_plain {char : Char} (plain : char ∉ "<>()[]{}".toList) (awaited : List Char) :
    awaitedAfter awaited char = some awaited := by
  simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at plain
  have none : closingBracket? char = none := by unfold closingBracket?; split <;> simp_all
  simp [awaitedAfter, none, plain]

theorem awaited_open {opening closing : Char} (pair : (opening, closing) ∈ brackets)
    (awaited : List Char) : awaitedAfter awaited opening = some (closing :: awaited) := by
  simp only [brackets, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at pair
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem awaited_close {opening closing : Char} (pair : (opening, closing) ∈ brackets)
    (awaited : List Char) : awaitedAfter (closing :: awaited) closing = some awaited := by
  simp only [brackets, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at pair
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem awaited_cases {awaited after : List Char} {char : Char}
    (read : awaitedAfter awaited char = some after) :
    (char ∉ "<>()[]{}".toList ∧ after = awaited) ∨
      (∃ closing, (char, closing) ∈ brackets ∧ after = closing :: awaited) ∨
      awaited = char :: after := by
  unfold awaitedAfter at read
  cases opens : closingBracket? char with
  | some closing =>
    rw [opens] at read
    refine .inr (.inl ⟨closing, ?_, (Option.some.inj read).symm⟩)
    unfold closingBracket? at opens
    split at opens <;> cases opens <;> simp [brackets]
  | none =>
    rw [opens] at read
    simp only at read
    split_ifs at read with closes
    · right; right
      split at read
      · split_ifs at read with same
        cases read
        rw [same]
      · cases read
    · refine .inl ⟨?_, (Option.some.inj read).symm⟩
      have other : char ≠ '<' ∧ char ≠ '(' ∧ char ≠ '[' ∧ char ≠ '{' := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> cases opens
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false]
      tauto

/-! ### Demangled names -/

theorem declaredName_step (closing : Char) (outer name arguments : List Char) (char : Char)
    (rest : List Char) : declaredName (closing :: outer) name arguments (char :: rest) =
      match awaitedAfter (closing :: outer) char with
      | none => none
      | some [] => declaredName [] name arguments rest
      | some (next :: others) => declaredName (next :: others) name (char :: arguments) rest := by
  rw [declaredName]
  rfl

theorem declaredName_closed {outside text : List Char} (closed : Closed outside text) :
    ∀ closing outer name arguments rest, declaredName (closing :: outer) name arguments (text ++ rest) =
      declaredName (closing :: outer) name (text.reverse ++ arguments) rest := by
  induction closed with
  | nil => intros; rfl
  | char plain _ _ ih =>
    intro closing outer name arguments rest
    rw [List.cons_append, declaredName_step, awaited_plain plain]
    simp only [ih]
    simp
  | @group _ opening closes inner tail pair _ _ inside after =>
    intro closing outer name arguments rest
    rw [List.cons_append, declaredName_step, awaited_open pair]
    simp only [List.append_assoc, inside, List.cons_append]
    rw [declaredName_step, awaited_close pair]
    simp only [after]
    simp

theorem declaredName_char {char : Char} (plain : char ∉ "<>()[]{}, ".toList)
    (name arguments rest : List Char) :
    declaredName [] name arguments (char :: rest) = declaredName [] (char :: name) [] rest := by
  have bracket : char ∉ "<>()[]{}".toList := by
    simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at plain ⊢
    tauto
  simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at plain
  rw [declaredName]
  simp [awaited_plain bracket, plain]

theorem declaredName_list {inner : List Char} (closed : Closed [] inner)
    (name arguments rest : List Char) :
    declaredName [] name arguments ('<' :: (inner ++ '>' :: rest)) =
      declaredName [] name inner.reverse rest := by
  rw [declaredName, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
    declaredName_closed closed, declaredName_step,
    awaited_close (opening := '<') (by simp [brackets])]
  simp

theorem declaredName_qualified {text name list : List Char} (written : QualifiedName text name list) :
    ∀ rest, declaredName [] [] [] (text ++ rest) = declaredName [] name.reverse list.reverse rest := by
  induction written with
  | nil => intro; rfl
  | char _ plain ih =>
    intro rest
    rw [List.append_assoc, ih, List.singleton_append, declaredName_char plain]
    simp
  | list _ inside ih =>
    intro rest
    rw [List.append_assoc, ih]
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    exact declaredName_list inside _ _ rest

theorem declaredName_signature {text name list : List Char} (written : Signature text name list) :
    declaredName [] [] [] text = some (name, list) := by
  induction written with
  | @name text name list written =>
    have read := declaredName_qualified written []
    rw [List.append_nil] at read
    rw [read]
    simp [declaredName]
  | parameters written =>
    rw [declaredName_qualified written, declaredName]
    simp
  | returnType written _ ih =>
    rw [declaredName_qualified written, declaredName, ite_eq_right (by decide), ite_eq_left rfl, ih]

/-- A text read up to the innermost awaited bracket. -/
theorem declaredName_split : ∀ (size : ℕ) (chars : List Char), chars.length ≤ size →
    ∀ closing outer name arguments result,
      declaredName (closing :: outer) name arguments chars = some result →
      ∃ inner rest, Closed [] inner ∧ chars = inner ++ closing :: rest ∧
        declaredName outer name
          (if outer = [] then inner.reverse ++ arguments
            else closing :: (inner.reverse ++ arguments)) rest = some result
  | _, [], _, closing, outer, name, arguments, result, read => by
    simp [declaredName] at read
  | 0, _ :: _, small, _, _, _, _, _, _ => by simp at small
  | size + 1, char :: chars, small, closing, outer, name, arguments, result, read => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at small
    rw [declaredName_step] at read
    cases after : awaitedAfter (closing :: outer) char with
    | none => rw [after] at read; cases read
    | some awaited =>
      rw [after] at read
      rcases awaited_cases after with ⟨plain, rfl⟩ | ⟨closes, pair, rfl⟩ | same
      · obtain ⟨inner, rest, closed, rfl, remaining⟩ :=
          declaredName_split size chars small _ _ _ _ _ read
        refine ⟨char :: inner, rest, .char plain (by simp) closed, rfl, ?_⟩
        simpa using remaining
      · obtain ⟨inner, tail, closed, rfl, remaining⟩ :=
          declaredName_split size chars small _ _ _ _ _ read
        rw [ite_eq_right (by simp)] at remaining
        have shorter : tail.length ≤ size := by simp at small; omega
        obtain ⟨later, rest, closedLater, rfl, last⟩ :=
          declaredName_split size tail shorter _ _ _ _ _ remaining
        refine ⟨char :: (inner ++ closes :: later), rest, .group pair closed closedLater, by simp, ?_⟩
        simpa using last
      · cases same
        refine ⟨[], chars, .nil, rfl, ?_⟩
        cases outer with
        | nil => simpa using read
        | cons => simpa using read

theorem signature_of_declaredName : ∀ (size : ℕ) (chars : List Char), chars.length ≤ size →
    ∀ text name list result, QualifiedName text name list →
      declaredName [] name.reverse list.reverse chars = some result →
      Signature (text ++ chars) result.1 result.2
  | _, [], _, text, name, list, result, written, read => by
    simp only [declaredName, List.reverse_reverse, Option.some.injEq] at read
    subst read
    simpa using Signature.name written
  | 0, _ :: _, small, _, _, _, _, _, _ => by simp at small
  | size + 1, char :: chars, small, text, name, list, result, written, read => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at small
    rw [declaredName] at read
    split_ifs at read with parameters space opens other
    · cases read
      subst parameters
      simpa using Signature.parameters written
    · subst space
      have later := signature_of_declaredName size chars small [] [] [] result .nil read
      exact .returnType written later
    · subst opens
      obtain ⟨inner, rest, closed, rfl, remaining⟩ :=
        declaredName_split size chars small _ _ _ _ _ read
      rw [ite_eq_left rfl, List.append_nil] at remaining
      have later := signature_of_declaredName size rest (by simp at small; omega) _ _ _ result
        (.list written closed) remaining
      simpa using later
    · simp only [not_or, not_not] at other
      have plain : char ∉ "<>()[]{}, ".toList := by
        rcases awaited_cases other.2 with ⟨plain, -⟩ | ⟨_, _, same⟩ | same
        · simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at plain ⊢
          tauto
        · cases same
        · cases same
      have later := signature_of_declaredName size chars small (text ++ [char]) (name ++ [char]) []
        result (.char written plain) (by simpa using read)
      simpa using later

theorem declaredName_iff (text name list : List Char) :
    declaredName [] [] [] text = some (name, list) ↔ Signature text name list :=
  ⟨fun read => signature_of_declaredName _ text le_rfl [] [] [] (name, list) .nil read,
    declaredName_signature⟩

/-! ### Template arguments -/

theorem mem_takeWhile {read : Char → Bool} {char : Char} : ∀ {text : List Char},
    char ∈ text.takeWhile read → read char = true
  | [], mem => by simp at mem
  | first :: rest, mem => by
    rw [List.takeWhile_cons] at mem
    split_ifs at mem with holds
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact holds
      · exact mem_takeWhile mem
    · simp at mem

theorem closed_qualified {text name list : List Char} (written : QualifiedName text name list) :
    Closed [] list := by
  cases written with
  | nil | char => exact .nil
  | list _ inside => exact inside

theorem closed_signature {text name list : List Char} (written : Signature text name list) :
    Closed [] list := by
  induction written with
  | name written | parameters written => exact closed_qualified written
  | returnType _ _ ih => exact ih

theorem templateArguments_closed {outside text : List Char} (closed : Closed outside text) :
    ∀ awaited argument rest, (awaited ≠ [] ∨ ',' ∈ outside) →
      templateArguments awaited argument (text ++ rest) =
        templateArguments awaited (text.reverse ++ argument) rest := by
  induction closed with
  | nil => intros; rfl
  | @char outside char tail plain allowed _ ih =>
    intro awaited argument rest inside
    have other : ¬(awaited = [] ∧ char = ',') := by
      rintro ⟨rfl, rfl⟩
      exact inside.elim (· rfl) allowed
    rw [List.cons_append, templateArguments, ite_eq_right other, awaited_plain plain,
      Option.getD_some, ih _ _ _ inside]
    simp
  | @group outside opening closing inner tail pair _ _ within after =>
    intro awaited argument rest inside
    have other : ¬(awaited = [] ∧ opening = ',') := by
      rintro ⟨-, rfl⟩
      simp [brackets] at pair
    rw [List.cons_append, templateArguments, ite_eq_right other, awaited_open pair, Option.getD_some,
      List.append_assoc, within _ _ _ (.inl (by simp)), List.cons_append, templateArguments,
      ite_eq_right (by simp), awaited_close pair, Option.getD_some, after _ _ _ inside]
    simp

theorem templateArguments_separated : ∀ {arguments : List (List Char)}, arguments ≠ [] →
    (∀ argument ∈ arguments, Closed [','] argument) →
      templateArguments [] [] ([','].intercalate arguments) = arguments
  | [], given, _ => absurd rfl given
  | [argument], _, closed => by
    have read := templateArguments_closed (closed argument (by simp)) [] [] [] (.inr (by simp))
    simpa [List.intercalate, templateArguments] using read
  | argument :: next :: rest, _, closed => by
    have later := templateArguments_separated (arguments := next :: rest) (by simp)
      fun other mem => closed other (List.mem_cons_of_mem _ mem)
    have text : [','].intercalate (argument :: next :: rest) =
        argument ++ ',' :: [','].intercalate (next :: rest) := by
      simp [List.intercalate]
    rw [text, templateArguments_closed (closed argument (by simp)) _ _ _ (.inr (by simp)),
      templateArguments, ite_eq_left ⟨rfl, rfl⟩, later]
    simp

theorem separated_cons {list : List Char} {arguments : List (List Char)}
    {prefix_ : List Char} (closes : ∀ argument, Closed [','] argument → Closed [','] (prefix_ ++ argument))
    (separated : Separated list arguments) :
    ∃ arguments, Separated (prefix_ ++ list) arguments := by
  obtain ⟨given, rfl, closed⟩ := separated
  cases arguments with
  | nil => exact absurd rfl given
  | cons argument rest =>
    refine ⟨(prefix_ ++ argument) :: rest, by simp, ?_, ?_⟩
    · cases rest <;> simp [List.intercalate]
    · intro other mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact closes _ (closed argument (by simp))
      · exact closed other (List.mem_cons_of_mem _ mem)

theorem exists_separated {outside list : List Char} (closed : Closed outside list) :
    ∃ arguments, Separated list arguments := by
  induction closed with
  | nil => exact ⟨[[]], by simp, by simp [List.intercalate], by simpa using Closed.nil⟩
  | @char _ char rest plain _ _ ih =>
    obtain ⟨arguments, separated⟩ := ih
    by_cases comma : char = ','
    · subst comma
      obtain ⟨given, rfl, closed⟩ := separated
      cases arguments with
      | nil => exact absurd rfl given
      | cons argument others =>
        refine ⟨[] :: argument :: others, by simp, by simp [List.intercalate], ?_⟩
        intro other mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact .nil
        · exact closed other mem
    · exact separated_cons (prefix_ := [char])
        (fun _ closed => .char plain (by simpa using comma) closed) separated
  | @group _ opening closing inner rest pair inside _ _ ih =>
    obtain ⟨arguments, separated⟩ := ih
    have joined := separated_cons (prefix_ := opening :: (inner ++ [closing]))
      (fun argument closed => by
        simpa using Closed.group (outside := [',']) pair inside closed) separated
    simpa using joined

theorem separated_iff {list : List Char} (closed : Closed [] list) (arguments : List (List Char)) :
    templateArguments [] [] list = arguments ↔ Separated list arguments := by
  constructor
  · rintro rfl
    obtain ⟨arguments, separated⟩ := exists_separated closed
    have read := templateArguments_separated separated.1 separated.2.2
    rw [← separated.2.1] at read
    rwa [read]
  · rintro ⟨given, rfl, each⟩
    exact templateArguments_separated given each

theorem isInteger_iff (argument : List Char) :
    isInteger argument = true ↔ IntegerArgument argument := by
  simp only [isInteger, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
  constructor
  · intro digits
    refine ⟨argument.takeWhile (· = ' '), argument.dropWhile (· = ' '),
      List.takeWhile_append_dropWhile.symm, fun space mem => ?_, digits⟩
    simpa using mem_takeWhile mem
  · rintro ⟨spaces, digits, rfl, blank, given, digit⟩
    have dropped : (spaces ++ digits).dropWhile (· = ' ') = digits := by
      rw [List.dropWhile_append_of_pos (by simpa using blank)]
      cases digits with
      | nil => rfl
      | cons first rest =>
        have : first ≠ ' ' := by rintro rfl; exact absurd (digit ' ' (by simp)) (by decide)
        simp [this]
    rw [dropped]
    exact ⟨given, digit⟩

theorem launchedClass_iff (arguments : List (List Char)) (kernel : List Char) :
    launchedClass arguments = some kernel ↔ Launches arguments kernel := by
  have other (argument : List Char) : isInteger argument = false ↔ ¬IntegerArgument argument := by
    rw [← isInteger_iff, Bool.not_eq_true]
  constructor
  · intro read
    unfold launchedClass at read
    match arguments with
    | [] => cases read
    | first :: rest =>
      cases integer : isInteger first
      · simp only [integer, Bool.false_eq_true, ite_false] at read
        match rest with
        | [] | [_] => cases read
        | size :: launched :: rest =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at read
          split_ifs at read with both
          cases read
          exact .architecture ((other _).mp integer) ((isInteger_iff _).mp both.1)
            ((other _).mp both.2)
      · simp only [integer, ite_true] at read
        match rest with
        | [] => cases read
        | launched :: rest =>
          simp only [integer, Bool.true_and, Bool.not_eq_true'] at read
          split_ifs at read with class_
          cases read
          exact .size ((isInteger_iff _).mp integer) ((other _).mp class_)
  · intro launches
    cases launches with
    | size integer launched =>
      simp [launchedClass, (isInteger_iff _).mpr integer, (other _).mpr launched]
    | architecture class_ integer launched =>
      simp [launchedClass, (isInteger_iff _).mpr integer, (other _).mpr launched, (other _).mpr class_]

theorem properName_iff (name source : List Char) :
    properName name = some source ↔ name = source ∧ source ≠ [] := by
  unfold properName
  cases name with
  | nil => simp only [List.isEmpty_nil, ite_true, reduceCtorEq, false_iff]; rintro ⟨rfl, given⟩; exact given rfl
  | cons => simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, Option.some.injEq]
            exact ⟨fun same => ⟨same, by rw [← same]; simp⟩, (·.1)⟩

/-! ### Anonymous namespaces -/

theorem anonymous_eq : anonymousNamespace = "(anonymous namespace)::".toList := by decide

theorem dropAnonymous_skip : ∀ (skipped rest : List Char),
    dropAnonymous skipped.length (skipped ++ rest) = dropAnonymous 0 rest
  | [], _ => rfl
  | _ :: skipped, rest => by
    rw [List.length_cons, List.cons_append, dropAnonymous]
    exact dropAnonymous_skip skipped rest

theorem dropAnonymous_found (rest : List Char) :
    dropAnonymous 0 ("(anonymous namespace)::".toList ++ rest) = dropAnonymous 0 rest := by
  rw [← anonymous_eq]
  have found : anonymousNamespace.isPrefixOf (anonymousNamespace ++ rest) = true := by simp
  have split : anonymousNamespace = '(' :: anonymousNamespace.tail := by decide
  rw [split] at found ⊢
  rw [List.cons_append] at found ⊢
  rw [dropAnonymous]
  simp only [← split] at found ⊢
  rw [ite_eq_left found]
  exact dropAnonymous_skip anonymousNamespace.tail rest

theorem dropAnonymous_kept {char : Char} {rest : List Char}
    (other : ¬"(anonymous namespace)::".toList <+: char :: rest) :
    dropAnonymous 0 (char :: rest) = char :: dropAnonymous 0 rest := by
  rw [dropAnonymous]
  exact ite_eq_right (by rwa [anonymous_eq, List.isPrefixOf_iff_prefix])

theorem withoutAnonymous : ∀ (size : ℕ) (text : List Char), text.length ≤ size →
    WithoutAnonymous text (dropAnonymous 0 text)
  | _, [], _ => .nil
  | 0, _ :: _, small => by simp at small
  | size + 1, char :: rest, small => by
    by_cases found : "(anonymous namespace)::".toList <+: char :: rest
    · obtain ⟨after, same⟩ := found
      rw [← same, dropAnonymous_found]
      refine .anonymous (withoutAnonymous size after ?_)
      have length := congrArg List.length same
      simp at length small
      omega
    · rw [dropAnonymous_kept found]
      exact .char found (withoutAnonymous size rest (by simpa using small))

theorem dropAnonymous_iff (text clean : List Char) :
    dropAnonymous 0 text = clean ↔ WithoutAnonymous text clean := by
  constructor
  · rintro rfl; exact withoutAnonymous _ text le_rfl
  · intro read
    induction read with
    | nil => rfl
    | anonymous _ ih => rw [dropAnonymous_found, ih]
    | char other _ ih => rw [dropAnonymous_kept other, ih]

theorem wraps_iff (name : List Char) :
    kernelWrappers.contains (String.ofList name) = true ↔ name = "ck_tile::kentry".toList := by
  simp only [kernelWrappers, List.contains_iff_mem, List.mem_singleton]
  constructor
  · intro same; rw [← same, String.toList_ofList]
  · rintro rfl; exact String.ofList_toList

theorem declaredKernel_iff (listed source : List Char) :
    declaredKernel listed = some source ↔ DemangledNames listed source := by
  constructor
  · intro read
    unfold declaredKernel at read
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨⟨name, list⟩, written, read⟩ := read
    have clean := (dropAnonymous_iff listed _).mp rfl
    rw [declaredName_iff] at written
    simp only at read
    split_ifs at read with wraps
    · rw [wraps_iff] at wraps
      subst wraps
      simp only [Option.bind_eq_some_iff] at read
      obtain ⟨launched, launches, ⟨name, launchedList⟩, named, read⟩ := read
      rw [launchedClass_iff] at launches
      rw [declaredName_iff] at named
      obtain ⟨rfl, isName⟩ := (properName_iff _ _).mp read
      exact .wrapper clean written ((separated_iff (closed_signature written) _).mp rfl) launches
        named isName
    · obtain ⟨rfl, isName⟩ := (properName_iff _ _).mp read
      exact .function clean written (fun same => wraps ((wraps_iff _).mpr same)) isName
  · intro named
    unfold declaredKernel
    cases named with
    | function clean written own isName =>
      rw [(dropAnonymous_iff _ _).mpr clean, declaredName_signature written]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_right (by rwa [wraps_iff]), (properName_iff _ _).mpr ⟨rfl, isName⟩]
    | wrapper clean written separated launches named isName =>
      rw [(dropAnonymous_iff _ _).mpr clean, declaredName_signature written]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_left ((wraps_iff _).mpr rfl),
        (separated_iff (closed_signature written) _).mpr separated,
        (launchedClass_iff _ _).mpr launches]
      simp only [Option.bind_some, declaredName_signature named]
      exact (properName_iff _ _).mpr ⟨rfl, isName⟩

/-! ### Numbers and identifiers -/

theorem foldl_decimal : ∀ (digits : List Char) (value : ℕ),
    digits.foldl (fun value digit => 10 * value + (digit.toNat - '0'.toNat)) value =
      value * 10 ^ digits.length + decimal digits
  | [], value => by simp [decimal]
  | digit :: rest, value => by
    rw [List.foldl_cons, foldl_decimal rest, decimal, List.length_cons, pow_succ, add_mul]
    ring

/-- A text that does not begin with a digit. -/
def NoDigit (text : List Char) : Prop := ∀ char rest, text = char :: rest → char.isDigit = false

theorem number_split {digits rest : List Char} (number : ∀ digit ∈ digits, digit.isDigit = true)
    (other : NoDigit rest) : (digits ++ rest).takeWhile Char.isDigit = digits ∧
      (digits ++ rest).dropWhile Char.isDigit = rest := by
  rw [List.takeWhile_append_of_pos number, List.dropWhile_append_of_pos number]
  cases rest with
  | nil => simp
  | cons char rest => simp [other char rest rfl]

theorem noDigit_dropWhile (text : List Char) : NoDigit (text.dropWhile Char.isDigit) := by
  intro char rest same
  have head := List.head?_dropWhile_not (p := Char.isDigit) (l := text)
  rw [same] at head
  simpa using head

theorem identifier_iff (chars rest : List Char) (name : String) :
    identifier chars = some (name, rest) ↔
      ∃ text, SourceName text name ∧ chars = text ++ rest := by
  constructor
  · intro read
    simp only [identifier, leadingNumber, foldl_decimal, Nat.zero_mul, Nat.zero_add] at read
    set digits := chars.takeWhile Char.isDigit with digitsDef
    set after := chars.dropWhile Char.isDigit with afterDef
    have whole : digits ++ after = chars := List.takeWhile_append_dropWhile
    split_ifs at read with none
    simp only [not_or, not_lt] at none
    simp only [Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    have given : digits ≠ [] := by
      intro empty; rw [empty] at none; exact none.1 rfl
    refine ⟨digits ++ after.take (decimal digits), ⟨digits, by simp, ⟨given, fun digit mem => ?_⟩, ?_, ?_⟩,
      by rw [List.append_assoc, List.take_append_drop]; exact whole.symm⟩
    · exact mem_takeWhile mem
    · simp [String.length_ofList, List.length_take, none.2]
    · rw [String.toList_ofList]
      cases same : after with
      | nil => rw [same] at none; simp at none
      | cons first tail =>
        obtain ⟨length, size⟩ := Nat.exists_eq_succ_of_ne_zero none.1
        exact ⟨first, tail.take length, by rw [size]; rfl, noDigit_dropWhile chars first tail same⟩
  · rintro ⟨text, ⟨digits, rfl, number, size, isName⟩, rfl⟩
    obtain ⟨first, tail, same, noDigit⟩ := isName
    have other : NoDigit (name.toList ++ rest) := by
      intro char rest equal
      rw [same] at equal
      cases equal
      exact noDigit
    have split := number_split number.2 other
    have length : name.length = name.toList.length := String.length_toList.symm
    simp only [identifier, leadingNumber, foldl_decimal, List.append_assoc, split, Nat.zero_mul,
      Nat.zero_add, size]
    have positive : name.length ≠ 0 := by rw [length, same]; simp
    rw [ite_eq_right (by simp [length] at positive ⊢; exact positive)]
    simp [length]

theorem number_mark_iff {marks : List Char} (other : ∀ mark ∈ marks, mark.isDigit = false)
    (chars rest : List Char) : (afterNumber chars).bind (afterMark marks) = some rest ↔
      ∃ digits mark, Number digits ∧ mark ∈ marks ∧ chars = digits ++ mark :: rest := by
  constructor
  · intro read
    cases chars with
    | nil => cases read
    | cons first chars =>
      cases digit : first.isDigit
      · simp [afterNumber, digit] at read
      · simp only [afterNumber, digit, ite_true, Option.bind_some] at read
        cases after : chars.dropWhile Char.isDigit with
        | nil => rw [after] at read; cases read
        | cons mark tail =>
          rw [after, afterMark] at read
          split_ifs at read with listed
          cases read
          refine ⟨first :: chars.takeWhile Char.isDigit, mark, ⟨by simp, ?_⟩, by simpa using listed, ?_⟩
          · intro other mem
            rcases List.mem_cons.mp mem with rfl | mem
            · exact digit
            · exact mem_takeWhile mem
          · rw [List.cons_append, ← after, List.takeWhile_append_dropWhile]
  · rintro ⟨digits, mark, ⟨given, number⟩, listed, rfl⟩
    cases digits with
    | nil => exact absurd rfl given
    | cons first digits =>
      have noDigit : NoDigit (mark :: rest) := by
        intro char tail same; cases same; exact other _ listed
      have split := number_split (fun digit mem => number digit (List.mem_cons_of_mem _ mem)) noDigit
      simp [afterNumber, number first (by simp), split.2, afterMark, listed]

theorem run_mark_iff (read : Char → Bool) (stop : read '_' = false) (chars rest : List Char) :
    afterMark ['_'] (chars.dropWhile read) = some rest ↔
      ∃ place, (∀ char ∈ place, read char = true) ∧ chars = place ++ '_' :: rest := by
  constructor
  · intro found
    cases after : chars.dropWhile read with
    | nil => rw [after] at found; cases found
    | cons mark tail =>
      rw [after, afterMark] at found
      split_ifs at found with listed
      cases found
      obtain rfl : mark = '_' := by simpa using listed
      exact ⟨chars.takeWhile read, fun char mem => mem_takeWhile mem, by
        rw [← after, List.takeWhile_append_dropWhile]⟩
  · rintro ⟨place, all, rfl⟩
    rw [List.dropWhile_append_of_pos all]
    simp [stop, afterMark]

/-! ### Template arguments of a symbol -/

theorem lower_noDigit {char : Char} (lower : char.isLower = true) : char.isDigit = false := by
  simp only [Char.isLower, Char.isDigit, Bool.and_eq_true, decide_eq_true_eq,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt32.le_iff_toNat_le] at lower ⊢
  right
  have := lower.1
  simp at this ⊢
  omega

/-- A part begins with no letter that opens or closes a bracket. -/
theorem part_first {text : List Char} {place : Place} (part : ArgumentPart text place) :
    ∃ char rest, text = char :: rest ∧ char ∉ "ELNIJ".toList := by
  have digit {char : Char} (read : char.isDigit = true) : char ∉ "ELNIJ".toList := by
    intro mem
    simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> exact absurd read (by decide)
  cases part with
  | @qualifier char read =>
    refine ⟨char, [], rfl, fun mem => ?_⟩
    simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at mem read
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> exact absurd read (by decide)
  | @letter char read =>
    refine ⟨char, [], rfl, fun mem => ?_⟩
    simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> exact absurd read (by decide)
  | name written =>
    obtain ⟨digits, rfl, ⟨given, number⟩, -⟩ := written
    obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil given
    exact ⟨first, _, rfl, digit (number first (by simp))⟩
  | pack | std | float | integer | substitution | parameter => exact ⟨_, _, rfl, by decide⟩

theorem skipToken_other {char : Char} (other : char ≠ 'D' ∧ char ≠ 'S' ∧ char ≠ 'T')
    (rest : List Char) : skipToken (char :: rest) =
      if ['P', 'R', 'O', 'K', 'V', 'r', 'u'].contains char then some (.type, rest)
      else if char.isLower then some (.value, rest)
      else (identifier (char :: rest)).map fun (_, rest) => (.named, rest) := by
  unfold skipToken
  split <;> rename_i same <;> cases same <;> first | rfl | simp at other

theorem skipToken_substitution {char : Char} (other : char ≠ 't')
    (rest : List Char) : skipToken ('S' :: char :: rest) =
      (afterMark ['_'] ((char :: rest).dropWhile fun char => char.isDigit || char.isUpper)).map
        (.named, ·) := by
  unfold skipToken
  split <;> rename_i same <;> cases same <;> first | rfl | exact absurd rfl other | simp_all

/-- Digits are the first letter of no other encoding. -/
theorem digit_letter {char : Char} (digit : char.isDigit = true) :
    (char ≠ 'D' ∧ char ≠ 'S' ∧ char ≠ 'T') ∧
      ['P', 'R', 'O', 'K', 'V', 'r', 'u'].contains char = false ∧ char.isLower = false := by
  have other : char ≠ 'D' ∧ char ≠ 'S' ∧ char ≠ 'T' ∧ char ≠ 'P' ∧ char ≠ 'R' ∧ char ≠ 'O' ∧
      char ≠ 'K' ∧ char ≠ 'V' ∧ char ≠ 'r' ∧ char ≠ 'u' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd digit (by decide)
  have noLower : char.isLower = false := by
    rw [Bool.eq_false_iff]
    intro lower
    rw [lower_noDigit lower] at digit
    cases digit
  simp [other, noLower]

theorem skipToken_iff (chars after : List Char) (place : Place) :
    skipToken chars = some (place, after) ↔
      ∃ text, ArgumentPart text place ∧ chars = text ++ after := by
  have markF : ∀ mark ∈ ['b', '_', 'x'], mark.isDigit = false := by decide
  have markB : ∀ mark ∈ ['_'], mark.isDigit = false := by decide
  constructor
  · intro read
    unfold skipToken at read
    split at read
    · cases read; exact ⟨_, .pack, rfl⟩
    · cases read; exact ⟨_, .std, rfl⟩
    · obtain ⟨_, read, same⟩ := Option.map_eq_some_iff.mp read
      cases same
      obtain ⟨digits, mark, size, kind, rfl⟩ := (number_mark_iff markF _ _).mp read
      exact ⟨_, .float size kind, by simp⟩
    · obtain ⟨_, read, same⟩ := Option.map_eq_some_iff.mp read
      cases same
      obtain ⟨digits, mark, size, kind, rfl⟩ := (number_mark_iff markB _ _).mp read
      obtain rfl := List.mem_singleton.mp kind
      exact ⟨_, .integer (kind := 'B') (by decide) size, by simp⟩
    · obtain ⟨_, read, same⟩ := Option.map_eq_some_iff.mp read
      cases same
      obtain ⟨digits, mark, size, kind, rfl⟩ := (number_mark_iff markB _ _).mp read
      obtain rfl := List.mem_singleton.mp kind
      exact ⟨_, .integer (kind := 'U') (by decide) size, by simp⟩
    · obtain ⟨_, read, same⟩ := Option.map_eq_some_iff.mp read
      cases same
      obtain ⟨place, all, rfl⟩ := (run_mark_iff _ (by decide) _ _).mp read
      exact ⟨_, .substitution (place := place) (by simpa using all), by simp⟩
    · obtain ⟨_, read, same⟩ := Option.map_eq_some_iff.mp read
      cases same
      obtain ⟨place, all, rfl⟩ := (run_mark_iff _ (by decide) _ _).mp read
      exact ⟨_, .parameter (place := place) all, by simp⟩
    · rename_i char rest _ _ _ _ _ _ _
      split_ifs at read with qualifier letter
      · cases read
        exact ⟨[char], .qualifier (by simpa using qualifier), rfl⟩
      · cases read
        refine ⟨[char], .letter letter ⟨?_, ?_⟩, rfl⟩ <;> rintro rfl <;> exact qualifier (by decide)
      · simp only [Option.map_eq_some_iff] at read
        obtain ⟨⟨name, after⟩, read, same⟩ := read
        cases same
        obtain ⟨text, written, same⟩ := (identifier_iff _ _ _).mp read
        exact ⟨text, .name written, same⟩
    · cases read
  · rintro ⟨text, part, rfl⟩
    cases part with
    | @qualifier char read =>
      have other : char ≠ 'D' ∧ char ≠ 'S' ∧ char ≠ 'T' := by
        simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at read
        refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd read (by decide)
      have read : ['P', 'R', 'O', 'K', 'V', 'r', 'u'].contains char = true := by simpa using read
      rw [List.singleton_append, skipToken_other other, ite_eq_left read]
    | @letter char read own =>
      have other : ∀ upper ∈ ['D', 'S', 'T', 'P', 'R', 'O', 'K', 'V'], char ≠ upper := by
        rintro upper mem rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd read (by decide)
      rw [List.singleton_append, skipToken_other ⟨other _ (by simp), other _ (by simp), other _ (by simp)⟩,
        ite_eq_right, ite_eq_left read]
      simp [own, other 'P' (by simp), other 'R' (by simp), other 'O' (by simp), other 'K' (by simp),
        other 'V' (by simp)]
    | @name text name written =>
      have read := (identifier_iff (text ++ after) after name).mpr ⟨text, written, rfl⟩
      obtain ⟨digits, rfl, ⟨given, number⟩, -⟩ := written
      obtain ⟨char, rest, rfl⟩ := List.exists_cons_of_ne_nil given
      have letter := digit_letter (number char (by simp))
      simp only [List.cons_append] at read ⊢
      rw [skipToken_other letter.1, letter.2.1, letter.2.2, read]
      rfl
    | pack | std => rfl
    | float size kind =>
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      exact Option.map_eq_some_iff.mpr
        ⟨_, (number_mark_iff markF _ _).mpr ⟨_, _, size, by simpa using kind, rfl⟩, rfl⟩
    | integer sign size =>
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at sign
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      rcases sign with rfl | rfl <;>
        exact Option.map_eq_some_iff.mpr
          ⟨_, (number_mark_iff markB _ _).mpr ⟨_, _, size, by simp, rfl⟩, rfl⟩
    | @substitution place read =>
      have run := (run_mark_iff (fun char => char.isDigit || char.isUpper) (by decide)
        (place ++ '_' :: after) after).mpr ⟨place, by simpa using read, rfl⟩
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      cases place with
      | nil => exact Option.map_eq_some_iff.mpr ⟨_, run, rfl⟩
      | cons char rest =>
        have other : char ≠ 't' := by
          rintro rfl; exact absurd (read 't' (by simp)) (by decide)
        rw [List.cons_append, skipToken_substitution other]
        exact Option.map_eq_some_iff.mpr ⟨_, run, rfl⟩
    | @parameter place read =>
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      exact Option.map_eq_some_iff.mpr
        ⟨_, (run_mark_iff Char.isDigit (by decide) _ after).mpr ⟨place, read, rfl⟩, rfl⟩

theorem skipArguments_step (fuel : ℕ) (outer : List Place) {char : Char}
    {rest : List Char} (other : char ∉ "ELNIJ".toList) :
    skipArguments (fuel + 1) (.list :: outer) (char :: rest) =
      (skipToken (char :: rest)).bind fun (_, rest) => skipArguments fuel (.list :: outer) rest := by
  simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
  simp only [skipArguments]
  split <;> simp_all

theorem skipArguments_type (fuel : ℕ) (outer : List Place) {char : Char}
    {rest : List Char} (other : char ≠ 'N') :
    skipArguments (fuel + 1) (.type :: outer) (char :: rest) =
      (skipToken (char :: rest)).bind fun (place, rest) => skipArguments fuel (place :: outer) rest := by
  simp only [skipArguments]
  split <;> simp_all

theorem skipArguments_bracket (fuel : ℕ) (outer : List Place) {char : Char}
    (rest : List Char) (opens : char ∈ "NIJ".toList) :
    skipArguments (fuel + 1) (.list :: outer) (char :: rest) =
      skipArguments fuel (.list :: .list :: outer) rest := by
  simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at opens
  rcases opens with rfl | rfl | rfl <;> rfl

theorem skipArguments_character (fuel : ℕ) {place : Place} (behind : place = .named ∨ place = .value)
    (outer : List Place) {char : Char} (rest : List Char)
    (read : char.isDigit = true ∨ char.isLower = true) :
    skipArguments (fuel + 1) (place :: outer) (char :: rest) = skipArguments fuel (.value :: outer) rest := by
  have other : char ≠ 'E' ∧ char ≠ 'I' := by
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> exact absurd read (by decide)
  have letter : (char.isDigit || char.isLower) = true := by simpa using read
  rcases behind with rfl | rfl <;>
  · simp only [skipArguments]
    split
    · simp_all
    · simp_all
    · rename_i same
      cases same
      rw [ite_eq_left letter]
    · simp_all

/-- What a bracket holds is skipped in no more steps than it has characters. -/
theorem skipArguments_inside {place : Place} {text : List Char} (inside : Inside place text) :
    ∃ steps ≤ text.length, ∀ fuel outer rest,
      skipArguments (fuel + steps) (place :: outer) (text ++ rest) = skipArguments fuel outer rest := by
  have join {opening : Char} {text rest : List Char} {before inner behind : Place}
      (opens : ∀ fuel outer after, skipArguments (fuel + 1) (before :: outer) (opening :: after) =
        skipArguments fuel (inner :: behind :: outer) after)
      (first : ∃ steps ≤ text.length, ∀ fuel outer rest,
        skipArguments (fuel + steps) (inner :: outer) (text ++ rest) = skipArguments fuel outer rest)
      (second : ∃ steps ≤ rest.length, ∀ fuel outer after,
        skipArguments (fuel + steps) (behind :: outer) (rest ++ after) = skipArguments fuel outer after) :
      ∃ steps ≤ (opening :: (text ++ rest)).length, ∀ fuel outer after,
        skipArguments (fuel + steps) (before :: outer) (opening :: (text ++ rest) ++ after) =
          skipArguments fuel outer after := by
    obtain ⟨one, sizeOne, first⟩ := first
    obtain ⟨two, sizeTwo, second⟩ := second
    refine ⟨two + one + 1, by simp; omega, fun fuel outer after => ?_⟩
    rw [← Nat.add_assoc, ← Nat.add_assoc, List.cons_append, List.append_assoc, opens, first, second]
  induction inside with
  | close => exact ⟨1, le_rfl, fun _ _ _ => rfl⟩
  | closeLiteral behind => rcases behind with rfl | rfl <;> exact ⟨1, le_rfl, fun _ _ _ => rfl⟩
  | literal _ _ first second | nested _ _ first second | arguments _ _ first second =>
    exact join (fun _ _ _ => rfl) first second
  | bracket opens _ _ first second => exact join (fun _ _ _ => skipArguments_bracket _ _ _ opens) first second
  | @part text place rest read _ ih =>
    obtain ⟨steps, size, ih⟩ := ih
    obtain ⟨char, tail, rfl, other⟩ := part_first read
    refine ⟨steps + 1, by simp; omega, fun fuel outer after => ?_⟩
    rw [← Nat.add_assoc, List.append_assoc, List.cons_append, skipArguments_step _ _ other,
      ← List.cons_append, (skipToken_iff _ (rest ++ after) place).mpr ⟨_, read, rfl⟩,
      Option.bind_some]
    exact ih _ _ _
  | @type text place rest read _ ih =>
    obtain ⟨steps, size, ih⟩ := ih
    obtain ⟨char, tail, rfl, other⟩ := part_first read
    refine ⟨steps + 1, by simp; omega, fun fuel outer after => ?_⟩
    rw [← Nat.add_assoc, List.append_assoc, List.cons_append,
      skipArguments_type _ _ (by rintro rfl; exact other (by decide)),
      ← List.cons_append, (skipToken_iff _ (rest ++ after) place).mpr ⟨_, read, rfl⟩,
      Option.bind_some]
    exact ih _ _ _
  | character behind read _ ih =>
    obtain ⟨steps, size, ih⟩ := ih
    refine ⟨steps + 1, by simp; omega, fun fuel outer after => ?_⟩
    rw [← Nat.add_assoc, List.cons_append, skipArguments_character _ behind _ _ read, ih]

theorem inside_of_skipArguments : ∀ (limit fuel : ℕ), fuel ≤ limit → ∀ place outer chars after,
    skipArguments fuel (place :: outer) chars = some after →
      ∃ text rest, ∃ less < fuel, Inside place text ∧ chars = text ++ rest ∧
        skipArguments less outer rest = some after
  | _, 0, _, _, _, _, _, read => by simp [skipArguments] at read
  | 0, _ + 1, small, _, _, _, _, _ => by omega
  | limit + 1, fuel + 1, small, place, outer, chars, after, read => by
    have small : fuel ≤ limit := by omega
    have split {opening : Char} {inner behind : Place} {chars : List Char}
        (joined : ∀ {text rest}, Inside inner text → Inside behind rest →
          Inside place (opening :: (text ++ rest)))
        (read : skipArguments fuel (inner :: behind :: outer) chars = some after) :
        ∃ text rest, ∃ less < fuel + 1, Inside place text ∧ opening :: chars = text ++ rest ∧
          skipArguments less outer rest = some after := by
      obtain ⟨text, tail, one, lessOne, inside, rfl, next⟩ :=
        inside_of_skipArguments limit fuel small _ _ _ _ read
      obtain ⟨later, rest, two, lessTwo, insideLater, rfl, last⟩ :=
        inside_of_skipArguments limit one (by omega) _ _ _ _ next
      exact ⟨opening :: (text ++ later), rest, two, by omega, joined inside insideLater, by simp, last⟩
    have value (behind : place = .named ∨ place = .value) {char : Char} {chars : List Char}
        (letter : char.isDigit = true ∨ char.isLower = true)
        (read : skipArguments (fuel + 1) (place :: outer) (char :: chars) = some after) :
        ∃ text rest, ∃ less < fuel + 1, Inside place text ∧ char :: chars = text ++ rest ∧
          skipArguments less outer rest = some after := by
      rw [skipArguments_character _ behind _ _ letter] at read
      obtain ⟨later, rest, less, lessThan, inside, rfl, last⟩ :=
        inside_of_skipArguments limit fuel small _ _ _ _ read
      exact ⟨char :: later, rest, less, by omega, .character behind letter inside, rfl, last⟩
    cases chars with
    | nil => cases place <;> simp [skipArguments, skipToken] at read
    | cons char chars =>
      cases place with
      | list =>
        by_cases closes : char = 'E'
        · subst closes
          exact ⟨['E'], chars, fuel, by omega, .close, rfl, read⟩
        by_cases opensLiteral : char = 'L'
        · subst opensLiteral
          exact split .literal read
        by_cases opens : char ∈ "NIJ".toList
        · rw [skipArguments_bracket _ _ _ opens] at read
          exact split (.bracket opens) read
        · have other : char ∉ "ELNIJ".toList := by
            simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false, not_or] at opens ⊢
            tauto
          rw [skipArguments_step _ _ other, Option.bind_eq_some_iff] at read
          obtain ⟨⟨place, middle⟩, token, next⟩ := read
          obtain ⟨text, part, same⟩ := (skipToken_iff _ _ _).mp token
          obtain ⟨later, rest, less, lessThan, inside, rfl, last⟩ :=
            inside_of_skipArguments limit fuel small _ _ _ _ next
          exact ⟨text ++ later, rest, less, by omega, .part part inside, by simp [same], last⟩
      | type =>
        by_cases opens : char = 'N'
        · subst opens
          exact split .nested read
        · rw [skipArguments_type _ _ opens, Option.bind_eq_some_iff] at read
          obtain ⟨⟨place, middle⟩, token, next⟩ := read
          obtain ⟨text, part, same⟩ := (skipToken_iff _ _ _).mp token
          obtain ⟨later, rest, less, lessThan, inside, rfl, last⟩ :=
            inside_of_skipArguments limit fuel small _ _ _ _ next
          exact ⟨text ++ later, rest, less, by omega, .type part inside, by simp [same], last⟩
      | named =>
        by_cases closes : char = 'E'
        · subst closes
          exact ⟨['E'], chars, fuel, by omega, .closeLiteral (.inl rfl), rfl, read⟩
        by_cases opens : char = 'I'
        · subst opens
          exact split .arguments read
        · by_cases letter : char.isDigit = true ∨ char.isLower = true
          · exact value (.inl rfl) letter read
          · simp only [skipArguments] at read
            split at read <;> simp_all
      | value =>
        by_cases closes : char = 'E'
        · subst closes
          exact ⟨['E'], chars, fuel, by omega, .closeLiteral (.inr rfl), rfl, read⟩
        · by_cases letter : char.isDigit = true ∨ char.isLower = true
          · exact value (.inr rfl) letter read
          · simp only [skipArguments] at read
            split at read <;> simp_all

theorem skipArguments_iff (chars after : List Char) :
    skipArguments chars.length [.list] chars = some after ↔
      ∃ text, Inside .list text ∧ chars = text ++ after := by
  constructor
  · intro read
    obtain ⟨text, rest, less, -, inside, rfl, read⟩ :=
      inside_of_skipArguments _ _ le_rfl _ _ _ _ read
    have same : rest = after := by cases less <;> simpa [skipArguments] using read
    exact ⟨text, inside, by rw [same]⟩
  · rintro ⟨text, inside, rfl⟩
    obtain ⟨steps, size, read⟩ := skipArguments_inside inside
    obtain ⟨more, length⟩ := Nat.exists_eq_add_of_le (show steps ≤ (text ++ after).length by
      simp; omega)
    rw [length, Nat.add_comm, read]
    cases more <;> rfl

/-! ### Names of a symbol -/

theorem sourceName_first {text : List Char} {name : String} (written : SourceName text name) :
    ∃ char rest, text = char :: rest ∧ char.isDigit = true := by
  obtain ⟨digits, rfl, ⟨given, number⟩, -⟩ := written
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil given
  exact ⟨first, _, rfl, number first (by simp)⟩

theorem nestedName_identifier (fuel : ℕ) (first : Option String) (names : List String)
    (arguments : List Char) {text : List Char} {name : String} (written : SourceName text name)
    (rest : List Char) : nestedName (fuel + 1) first names arguments (text ++ rest) =
      nestedName fuel first (names ++ [name]) [] rest := by
  have read := (identifier_iff (text ++ rest) rest name).mpr ⟨text, written, rfl⟩
  obtain ⟨char, tail, rfl, digit⟩ := sourceName_first written
  have other : char ≠ 'E' ∧ char ≠ 'S' ∧ char ≠ 'I' := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd digit (by decide)
  simp only [List.cons_append] at read ⊢
  simp only [nestedName]
  split <;> simp_all

theorem nestedName_list (fuel : ℕ) (first : Option String) {names : List String}
    (given : names ≠ []) (arguments : List Char) {inner : List Char} (inside : Inside .list inner)
    (rest : List Char) : nestedName (fuel + 1) first names arguments ('I' :: (inner ++ rest)) =
      nestedName fuel first names inner rest := by
  have read := (skipArguments_iff (inner ++ rest) rest).mpr ⟨inner, inside, rfl⟩
  simp only [nestedName, read, List.isEmpty_iff, given, ite_false, Option.bind_some]
  simp

theorem nestedName_parts {first : Option String} {text : List Char} {names : List String}
    {list : List Char} (parts : NestedParts first text names list) :
    ∃ steps ≤ text.length, ∀ fuel rest, nestedName (fuel + steps) first [] [] (text ++ rest) =
      nestedName fuel first names list rest := by
  induction parts with
  | nil => exact ⟨0, le_rfl, fun _ _ => rfl⟩
  | name _ read ih =>
    obtain ⟨steps, size, ih⟩ := ih
    obtain ⟨char, tail, same, -⟩ := sourceName_first read
    refine ⟨steps + 1, by simp [same]; omega, fun fuel rest => ?_⟩
    rw [show fuel + (steps + 1) = fuel + 1 + steps by omega, List.append_assoc, ih,
      nestedName_identifier _ _ _ _ read]
  | substitution _ is ih =>
    obtain ⟨steps, size, ih⟩ := ih
    refine ⟨steps + 1, by simp; omega, fun fuel rest => ?_⟩
    rw [show fuel + (steps + 1) = fuel + 1 + steps by omega, List.append_assoc, ih]
    subst is
    rfl
  | list _ given inside ih =>
    obtain ⟨steps, size, ih⟩ := ih
    refine ⟨steps + 1, by simp; omega, fun fuel rest => ?_⟩
    rw [show fuel + (steps + 1) = fuel + 1 + steps by omega, List.append_assoc, ih, List.cons_append,
      nestedName_list _ _ given _ inside]

theorem parts_of_nestedName : ∀ (fuel : ℕ) (first : Option String) (text : List Char)
    (names : List String) (list chars : List Char) (result : List String × List Char × List Char),
    NestedParts first text names list → nestedName fuel first names list chars = some result →
      ∃ more, NestedParts first (text ++ more) result.1 result.2.1 ∧ result.1 ≠ [] ∧
        chars = more ++ 'E' :: result.2.2
  | 0, _, _, _, _, _, _, _, read => by simp [nestedName] at read
  | fuel + 1, first, text, names, list, chars, result, parts, read => by
    simp only [nestedName] at read
    split at read
    · split_ifs at read with none
      cases read
      exact ⟨[], by simpa using parts, by simpa using none, rfl⟩
    · obtain ⟨name, is, read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨more, parts, given, rfl⟩ :=
        parts_of_nestedName fuel first _ _ _ _ result (.substitution parts is) read
      exact ⟨'S' :: '_' :: more, by simpa using parts, given, rfl⟩
    · split_ifs at read with none
      obtain ⟨after, skipped, read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨inner, inside, rfl⟩ := (skipArguments_iff _ _).mp skipped
      have cut : (inner ++ after).take ((inner ++ after).length - after.length) = inner := by simp
      rw [cut] at read
      obtain ⟨more, parts, given, rfl⟩ := parts_of_nestedName fuel first _ _ _ _ result
        (.list parts (by simpa using none) inside) read
      exact ⟨'I' :: (inner ++ more), by simpa using parts, given, by simp⟩
    · obtain ⟨⟨name, rest⟩, read, next⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨written, source, rfl⟩ := (identifier_iff _ _ _).mp read
      obtain ⟨more, parts, given, rfl⟩ :=
        parts_of_nestedName fuel first _ _ _ _ result (.name parts source) next
      exact ⟨written ++ more, by simpa using parts, given, by simp⟩

theorem mangledName_iff (first : Option String) (chars : List Char) (names : List String)
    (list after : List Char) : mangledName first chars = some (names, list, after) ↔
      ∃ text, MangledName first text names list ∧ chars = text ++ after := by
  constructor
  · intro read
    unfold mangledName at read
    split at read
    · obtain ⟨more, parts, given, rfl⟩ := parts_of_nestedName _ _ [] [] [] _ _ .nil read
      exact ⟨_, .nested (by simpa using parts) given, by simp⟩
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at read
      obtain ⟨⟨name, rest⟩, read, rfl, rfl, rfl⟩ := read
      obtain ⟨text, written, rfl⟩ := (identifier_iff _ _ _).mp read
      exact ⟨text, .plain written, rfl⟩
  · rintro ⟨text, written, rfl⟩
    cases written with
    | @nested text _ _ parts given =>
      obtain ⟨steps, size, read⟩ := nestedName_parts parts
      simp only [List.cons_append, List.append_assoc, List.nil_append, mangledName]
      obtain ⟨more, length⟩ := Nat.exists_eq_add_of_le (show steps ≤ (text ++ 'E' :: after).length by
        simp; omega)
      rw [show (text ++ 'E' :: after).length + 1 = more + 1 + steps by omega, read, nestedName]
      simp [given]
    | plain written =>
      have read := (identifier_iff (text ++ after) after _).mpr ⟨text, written, rfl⟩
      obtain ⟨char, tail, rfl, digit⟩ := sourceName_first written
      have other : char ≠ 'N' := by rintro rfl; exact absurd digit (by decide)
      simp only [List.cons_append] at read ⊢
      unfold mangledName
      split <;> simp_all

theorem joinNames_iff (names : List String) (source : String) :
    joinNames names = some source ↔ Qualified names source := by
  have same : names.filter (fun name => name != "_GLOBAL__N_1") =
      names.filter (fun name => decide (name ≠ "_GLOBAL__N_1")) :=
    List.filter_congr fun name _ => by simp [bne, beq_eq_decide]
  unfold joinNames Qualified
  rw [same]
  cases names.filter fun name => decide (name ≠ "_GLOBAL__N_1") with
  | nil => simp
  | cons => simp [eq_comm]

theorem afterInteger_iff (chars after : List Char) : afterInteger chars = some after ↔
    ∃ digits, Number digits ∧ chars = 'L' :: 'i' :: (digits ++ 'E' :: after) := by
  constructor
  · intro read
    unfold afterInteger at read
    split at read
    · obtain ⟨digits, mark, number, listed, rfl⟩ :=
        (number_mark_iff (marks := ['E']) (by decide) _ _).mp read
      obtain rfl := List.mem_singleton.mp listed
      exact ⟨digits, number, rfl⟩
    · cases read
  · rintro ⟨digits, number, rfl⟩
    exact (number_mark_iff (marks := ['E']) (by decide) _ _).mpr ⟨digits, 'E', number, by simp, rfl⟩

theorem launchedNames_iff (first : Option String) (list : List Char) (names : List String) :
    launchedNames first list = some names ↔
      ∃ architecture digits kernel launchedList rest,
        list = architecture ++ 'L' :: 'i' :: (digits ++ 'E' :: (kernel ++ rest)) ∧
        (architecture = [] ∨ ∃ inner classNames classList, architecture = 'N' :: inner ∧
          MangledName first architecture classNames classList) ∧
        Number digits ∧ MangledName first kernel names launchedList := by
  constructor
  · intro read
    unfold launchedNames at read
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at read
    obtain ⟨integer, before, afterSize, size, ⟨found, launchedList, rest⟩, kernel, rfl⟩ := read
    obtain ⟨digits, number, rfl⟩ := (afterInteger_iff _ _).mp size
    obtain ⟨text, written, rfl⟩ := (mangledName_iff _ _ _ _ _).mp kernel
    unfold afterArchitecture at before
    split at before
    · simp only [Option.map_eq_some_iff] at before
      obtain ⟨⟨classNames, classList, _⟩, class_, rfl⟩ := before
      obtain ⟨architecture, class_, same⟩ := (mangledName_iff _ _ _ _ _).mp class_
      refine ⟨architecture, digits, text, launchedList, rest, same, .inr ?_, number, written⟩
      cases class_ with
      | nested parts given => exact ⟨_, _, _, rfl, .nested parts given⟩
      | plain read =>
        obtain ⟨char, tail, rfl, digit⟩ := sourceName_first read
        cases same
        exact absurd digit (by decide)
    · cases before
      exact ⟨[], digits, text, launchedList, rest, rfl, .inl rfl, number, written⟩
  · rintro ⟨architecture, digits, kernel, launchedList, rest, rfl, class_, number, written⟩
    have size := (afterInteger_iff _ (kernel ++ rest)).mpr ⟨digits, number, rfl⟩
    have launched := (mangledName_iff first (kernel ++ rest) _ _ rest).mpr ⟨kernel, written, rfl⟩
    unfold launchedNames
    rcases class_ with rfl | ⟨inner, classNames, classList, rfl, class_⟩
    · simp [afterArchitecture, size, launched]
    · have read := (mangledName_iff first _ classNames classList
        ('L' :: 'i' :: (digits ++ 'E' :: (kernel ++ rest)))).mpr ⟨_, class_, rfl⟩
      simp only [List.cons_append] at read ⊢
      simp [afterArchitecture, read, size, launched]

theorem mangledWraps_iff (source : String) :
    kernelWrappers.contains source = true ↔ source = "ck_tile::kentry" := by
  simp [kernelWrappers]

theorem argumentsRead_iff (after : List Char) : argumentsRead after = true ↔ ArgumentsRead after := by
  unfold argumentsRead
  split
  · rename_i rest
    rw [Option.isSome_iff_exists]
    constructor
    · rintro ⟨later, read⟩ _ same
      cases same
      obtain ⟨inner, inside, same⟩ := (skipArguments_iff _ _).mp read
      exact ⟨inner, later, inside, same⟩
    · intro read
      obtain ⟨inner, later, inside, same⟩ := read _ rfl
      exact ⟨later, (skipArguments_iff _ _).mpr ⟨inner, inside, same⟩⟩
  · rename_i other
    exact iff_of_true rfl fun rest same => absurd same (other rest)

theorem mangledKernel_iff (symbol : List Char) (source : String) :
    mangledKernel? symbol = some source ↔ MangledNames symbol source := by
  constructor
  · intro read
    unfold mangledKernel? at read
    split at read
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some'] at read
      obtain ⟨⟨names, list, after⟩, found, _, whole, name, named, read⟩ := read
      replace whole := (argumentsRead_iff _).mp whole
      obtain ⟨text, written, rfl⟩ := (mangledName_iff _ _ _ _ _).mp found
      rw [joinNames_iff] at named
      split_ifs at read with wraps
      · rw [mangledWraps_iff] at wraps
        subst wraps
        simp only [Option.bind_eq_some_iff] at read
        obtain ⟨launched, launches, read⟩ := read
        obtain ⟨_, _, _, _, _, same, class_, size, kernel⟩ := (launchedNames_iff _ _ _).mp launches
        exact .wrapper written named same class_ size kernel ((joinNames_iff _ _).mp read) whole
      · cases read
        exact .function written named (fun same => wraps ((mangledWraps_iff _).mpr same)) whole
    · cases read
  · intro named
    cases named with
    | @function text names list after _ written named own whole =>
      have read := (mangledName_iff none (text ++ after) _ _ after).mpr ⟨_, written, rfl⟩
      simp only [mangledKernel?, read, Option.bind_eq_bind, Option.bind_some, guard,
        (argumentsRead_iff _).mpr whole, ite_true, Option.pure_def,
        (joinNames_iff _ _).mpr named]
      rw [ite_eq_right (by rwa [mangledWraps_iff])]
    | @wrapper text names list after _ _ _ launched _ _ _ written wraps same class_ size launches named whole =>
      have read := (mangledName_iff none (text ++ after) _ _ after).mpr ⟨_, written, rfl⟩
      have launched := (launchedNames_iff names.head? list launched).mpr
        ⟨_, _, _, _, _, same, class_, size, launches⟩
      simp only [mangledKernel?, read, Option.bind_eq_bind, Option.bind_some, guard,
        (argumentsRead_iff _).mpr whole, ite_true, Option.pure_def,
        (joinNames_iff _ _).mpr wraps]
      rw [ite_eq_left ((mangledWraps_iff _).mpr rfl), launched]
      exact (joinNames_iff _ _).mpr named

end AMDGPU.Lowering.Contract
